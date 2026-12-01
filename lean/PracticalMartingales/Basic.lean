import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Practical Martingales: Basic Definitions

Finite probability spaces, finite-horizon filtrations `(F_t)_{t=0}^n`, adapted processes,
stopping times, conditional expectations, and discrete martingales / supermartingales.

We model a finite filtration on a `Fintype Ω` via a refining sequence of equivalence relations
`rel : Fin (n + 1) → Ω → Ω → Prop`. This yields an elementary, completely self-contained
definition of atoms and conditional expectation `E[f | F_t]` with zero measure-theoretic
overhead, while faithfully capturing every finite probability space and scenario tree.
-/

namespace PracticalMartingales

open scoped BigOperators
open Classical

/-- A finite probability space on a finite sample space `Ω`. -/
structure FiniteProbSpace (Ω : Type*) [Fintype Ω] where
  prob : Ω → ℝ
  prob_nonneg : ∀ ω, 0 ≤ prob ω
  prob_sum : ∑ ω : Ω, prob ω = 1

namespace FiniteProbSpace

variable {Ω : Type*} [Fintype Ω] (P : FiniteProbSpace Ω)

/-- Expectation of a real-valued random variable `f : Ω → ℝ`. -/
def expect (f : Ω → ℝ) : ℝ := ∑ ω : Ω, P.prob ω * f ω

@[simp]
lemma expect_zero : P.expect (fun _ => 0) = 0 := by
  simp [expect]

lemma expect_const (c : ℝ) : P.expect (fun _ => c) = c := by
  unfold expect
  dsimp only
  rw [← Finset.sum_mul, P.prob_sum, one_mul]

lemma expect_add (f g : Ω → ℝ) :
    P.expect (fun ω => f ω + g ω) = P.expect f + P.expect g := by
  unfold expect
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma expect_sub (f g : Ω → ℝ) :
    P.expect (fun ω => f ω - g ω) = P.expect f - P.expect g := by
  unfold expect
  simp_rw [mul_sub, Finset.sum_sub_distrib]

lemma expect_neg (f : Ω → ℝ) :
    P.expect (fun ω => -f ω) = -P.expect f := by
  unfold expect
  simp_rw [mul_neg, Finset.sum_neg_distrib]

lemma expect_const_mul (c : ℝ) (f : Ω → ℝ) :
    P.expect (fun ω => c * f ω) = c * P.expect f := by
  unfold expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

lemma expect_mul_const (f : Ω → ℝ) (c : ℝ) :
    P.expect (fun ω => f ω * c) = P.expect f * c := by
  unfold expect
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

lemma expect_sum {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) :
    P.expect (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, P.expect (f i) := by
  unfold expect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma expect_nonneg {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ P.expect f := by
  unfold expect
  exact Finset.sum_nonneg fun ω _ => mul_nonneg (P.prob_nonneg ω) (hf ω)

lemma expect_mono {f g : Ω → ℝ} (hfg : ∀ ω, f ω ≤ g ω) : P.expect f ≤ P.expect g := by
  unfold expect
  exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hfg ω) (P.prob_nonneg ω)

lemma expect_congr_ae {f g : Ω → ℝ} (h : ∀ ω, P.prob ω ≠ 0 → f ω = g ω) :
    P.expect f = P.expect g := by
  unfold expect
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hp : P.prob ω = 0
  · simp [hp]
  · rw [h ω hp]

lemma expect_mono_ae {f g : Ω → ℝ} (h : ∀ ω, P.prob ω ≠ 0 → f ω ≤ g ω) :
    P.expect f ≤ P.expect g := by
  unfold expect
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hp : P.prob ω = 0
  · simp [hp]
  · exact mul_le_mul_of_nonneg_left (h ω hp) (P.prob_nonneg ω)

lemma abs_expect_le_expect_abs (f : Ω → ℝ) :
    |P.expect f| ≤ P.expect (fun ω => |f ω|) := by
  unfold expect
  calc
    |∑ ω : Ω, P.prob ω * f ω|
        ≤ ∑ ω : Ω, |P.prob ω * f ω| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ω : Ω, P.prob ω * |f ω| := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [abs_mul, abs_of_nonneg (P.prob_nonneg ω)]

end FiniteProbSpace

/-- Real-valued indicator function `1_A` of a predicate `A : Ω → Prop`. -/
noncomputable def ind {Ω : Type*} (A : Ω → Prop) (ω : Ω) : ℝ :=
  if A ω then 1 else 0

lemma ind_of_pos {Ω : Type*} {A : Ω → Prop} {ω : Ω} (h : A ω) : ind A ω = 1 := by
  simp [ind, h]

lemma ind_of_neg {Ω : Type*} {A : Ω → Prop} {ω : Ω} (h : ¬ A ω) : ind A ω = 0 := by
  simp [ind, h]

lemma ind_nonneg {Ω : Type*} (A : Ω → Prop) (ω : Ω) : 0 ≤ ind A ω := by
  unfold ind
  split_ifs <;> norm_num

lemma ind_le_one {Ω : Type*} (A : Ω → Prop) (ω : Ω) : ind A ω ≤ 1 := by
  unfold ind
  split_ifs <;> norm_num

lemma ind_compl {Ω : Type*} (A : Ω → Prop) (ω : Ω) :
    ind (fun ω' => ¬ A ω') ω = 1 - ind A ω := by
  by_cases h : A ω <;> simp [ind, h]

lemma ind_and {Ω : Type*} (A B : Ω → Prop) (ω : Ω) :
    ind (fun ω' => A ω' ∧ B ω') ω = ind A ω * ind B ω := by
  unfold ind
  by_cases hA : A ω <;> by_cases hB : B ω <;> simp [hA, hB]

lemma ind_congr {Ω : Type*} {A B : Ω → Prop} (h : ∀ ω, A ω ↔ B ω) :
    ind A = ind B := by
  funext ω
  unfold ind
  by_cases hA : A ω
  · simp [hA, (h ω).mp hA]
  · simp [hA, mt (h ω).mpr hA]

/-- A discrete finite-horizon filtration `(F_t)_{t=0}^n` on `Ω`, given by a refining family
of equivalence relations (whose equivalence classes are the atoms of `F_t`). -/
structure FiniteFiltration (Ω : Type*) (n : ℕ) where
  rel : Fin (n + 1) → Ω → Ω → Prop
  refl : ∀ t ω, rel t ω ω
  symm : ∀ t {ω₁ ω₂}, rel t ω₁ ω₂ → rel t ω₂ ω₁
  trans : ∀ t {ω₁ ω₂ ω₃}, rel t ω₁ ω₂ → rel t ω₂ ω₃ → rel t ω₁ ω₃
  refines : ∀ {t₁ t₂ : Fin (n + 1)}, t₁ ≤ t₂ → ∀ {ω₁ ω₂}, rel t₂ ω₁ ω₂ → rel t₁ ω₁ ω₂

namespace FiniteFiltration

variable {Ω : Type*} {n : ℕ} (F : FiniteFiltration Ω n)

/-- A function `f : Ω → α` is `F_t`-measurable iff it is constant on atoms of `F_t`. -/
def IsMeasurable (t : Fin (n + 1)) {α : Type*} (f : Ω → α) : Prop :=
  ∀ ω₁ ω₂, F.rel t ω₁ ω₂ → f ω₁ = f ω₂

/-- An event `A : Ω → Prop` is `F_t`-measurable iff it is a union of atoms of `F_t`. -/
def IsMeasurableEvent (t : Fin (n + 1)) (A : Ω → Prop) : Prop :=
  ∀ ω₁ ω₂, F.rel t ω₁ ω₂ → (A ω₁ ↔ A ω₂)

lemma isMeasurable_mono {t₁ t₂ : Fin (n + 1)} (h : t₁ ≤ t₂) {α : Type*} {f : Ω → α}
    (hf : F.IsMeasurable t₁ f) : F.IsMeasurable t₂ f :=
  fun _ _ hrel => hf _ _ (F.refines h hrel)

lemma isMeasurableEvent_mono {t₁ t₂ : Fin (n + 1)} (h : t₁ ≤ t₂) {A : Ω → Prop}
    (hA : F.IsMeasurableEvent t₁ A) : F.IsMeasurableEvent t₂ A :=
  fun _ _ hrel => hA _ _ (F.refines h hrel)

lemma isMeasurable_const (t : Fin (n + 1)) {α : Type*} (c : α) :
    F.IsMeasurable t (fun _ => c) :=
  fun _ _ _ => rfl

lemma isMeasurableEvent_const (t : Fin (n + 1)) (p : Prop) :
    F.IsMeasurableEvent t (fun _ => p) :=
  fun _ _ _ => Iff.rfl

lemma isMeasurableEvent_compl {t : Fin (n + 1)} {A : Ω → Prop}
    (hA : F.IsMeasurableEvent t A) : F.IsMeasurableEvent t (fun ω => ¬ A ω) :=
  fun ω₁ ω₂ hrel => not_congr (hA ω₁ ω₂ hrel)

lemma isMeasurableEvent_and {t : Fin (n + 1)} {A B : Ω → Prop}
    (hA : F.IsMeasurableEvent t A) (hB : F.IsMeasurableEvent t B) :
    F.IsMeasurableEvent t (fun ω => A ω ∧ B ω) :=
  fun ω₁ ω₂ hrel => and_congr (hA ω₁ ω₂ hrel) (hB ω₁ ω₂ hrel)

lemma isMeasurableEvent_or {t : Fin (n + 1)} {A B : Ω → Prop}
    (hA : F.IsMeasurableEvent t A) (hB : F.IsMeasurableEvent t B) :
    F.IsMeasurableEvent t (fun ω => A ω ∨ B ω) :=
  fun ω₁ ω₂ hrel => or_congr (hA ω₁ ω₂ hrel) (hB ω₁ ω₂ hrel)

lemma isMeasurableEvent_ind {t : Fin (n + 1)} {A : Ω → Prop}
    (hA : F.IsMeasurableEvent t A) : F.IsMeasurable t (ind A) := by
  intro ω₁ ω₂ hrel
  unfold ind
  by_cases h1 : A ω₁
  · simp [h1, (hA ω₁ ω₂ hrel).mp h1]
  · simp [h1, mt (hA ω₁ ω₂ hrel).mpr h1]

lemma isMeasurable_add {t : Fin (n + 1)} {f g : Ω → ℝ}
    (hf : F.IsMeasurable t f) (hg : F.IsMeasurable t g) :
    F.IsMeasurable t (fun ω => f ω + g ω) :=
  fun ω₁ ω₂ hrel => by dsimp only; rw [hf ω₁ ω₂ hrel, hg ω₁ ω₂ hrel]

lemma isMeasurable_sub {t : Fin (n + 1)} {f g : Ω → ℝ}
    (hf : F.IsMeasurable t f) (hg : F.IsMeasurable t g) :
    F.IsMeasurable t (fun ω => f ω - g ω) :=
  fun ω₁ ω₂ hrel => by dsimp only; rw [hf ω₁ ω₂ hrel, hg ω₁ ω₂ hrel]

lemma isMeasurable_mul {t : Fin (n + 1)} {f g : Ω → ℝ}
    (hf : F.IsMeasurable t f) (hg : F.IsMeasurable t g) :
    F.IsMeasurable t (fun ω => f ω * g ω) :=
  fun ω₁ ω₂ hrel => by dsimp only; rw [hf ω₁ ω₂ hrel, hg ω₁ ω₂ hrel]

lemma isMeasurable_max {t : Fin (n + 1)} {f g : Ω → ℝ}
    (hf : F.IsMeasurable t f) (hg : F.IsMeasurable t g) :
    F.IsMeasurable t (fun ω => max (f ω) (g ω)) :=
  fun ω₁ ω₂ hrel => by dsimp only; rw [hf ω₁ ω₂ hrel, hg ω₁ ω₂ hrel]

lemma isMeasurable_abs {t : Fin (n + 1)} {f : Ω → ℝ}
    (hf : F.IsMeasurable t f) :
    F.IsMeasurable t (fun ω => |f ω|) :=
  fun ω₁ ω₂ hrel => by dsimp only; rw [hf ω₁ ω₂ hrel]

lemma isMeasurableEvent_eq {t : Fin (n + 1)} {α : Type*} {f g : Ω → α}
    (hf : F.IsMeasurable t f) (hg : F.IsMeasurable t g) :
    F.IsMeasurableEvent t (fun ω => f ω = g ω) :=
  fun ω₁ ω₂ hrel => by dsimp only; rw [hf ω₁ ω₂ hrel, hg ω₁ ω₂ hrel]

lemma isMeasurableEvent_le {t : Fin (n + 1)} {f g : Ω → ℝ}
    (hf : F.IsMeasurable t f) (hg : F.IsMeasurable t g) :
    F.IsMeasurableEvent t (fun ω => f ω ≤ g ω) :=
  fun ω₁ ω₂ hrel => by dsimp only; rw [hf ω₁ ω₂ hrel, hg ω₁ ω₂ hrel]

lemma isMeasurableEvent_lt {t : Fin (n + 1)} {f g : Ω → ℝ}
    (hf : F.IsMeasurable t f) (hg : F.IsMeasurable t g) :
    F.IsMeasurableEvent t (fun ω => f ω < g ω) :=
  fun ω₁ ω₂ hrel => by dsimp only; rw [hf ω₁ ω₂ hrel, hg ω₁ ω₂ hrel]

/-- The natural filtration generated by a process `X : Fin (n + 1) → Ω → ℝ`. -/
def natural (X : Fin (n + 1) → Ω → ℝ) : FiniteFiltration Ω n where
  rel t ω₁ ω₂ := ∀ s : Fin (n + 1), s ≤ t → X s ω₁ = X s ω₂
  refl _ _ _ _ := rfl
  symm _ _ _ h s hs := (h s hs).symm
  trans _ _ _ _ h₁ h₂ s hs := (h₁ s hs).trans (h₂ s hs)
  refines hle _ _ h s hs := h s (le_trans hs hle)

/-- A process `X` is adapted to `F` iff `X t` is `F_t`-measurable for every `t`. -/
def IsAdapted (X : Fin (n + 1) → Ω → ℝ) : Prop :=
  ∀ t : Fin (n + 1), F.IsMeasurable t (X t)

lemma isAdapted_natural (X : Fin (n + 1) → Ω → ℝ) :
    (FiniteFiltration.natural X).IsAdapted X :=
  fun t _ _ hrel => hrel t le_rfl

/-- The atom (equivalence class) of `ω` in `F_t`. -/
noncomputable def atom [Fintype Ω] (t : Fin (n + 1)) (ω : Ω) : Finset Ω :=
  Finset.univ.filter (fun ω' => F.rel t ω ω')

lemma mem_atom [Fintype Ω] {t : Fin (n + 1)} {ω ω' : Ω} :
    ω' ∈ F.atom t ω ↔ F.rel t ω ω' := by
  simp [atom]

lemma self_mem_atom [Fintype Ω] (t : Fin (n + 1)) (ω : Ω) :
    ω ∈ F.atom t ω := by
  rw [mem_atom]
  exact F.refl t ω

lemma atom_eq_of_rel [Fintype Ω] {t : Fin (n + 1)} {ω₁ ω₂ : Ω}
    (h : F.rel t ω₁ ω₂) : F.atom t ω₁ = F.atom t ω₂ := by
  ext ω'
  simp only [mem_atom]
  exact ⟨fun h1 => F.trans t (F.symm t h) h1, fun h2 => F.trans t h h2⟩

end FiniteFiltration

/-- A discrete stopping time `τ : Ω → Fin (n + 1)` adapted to `F`:
for every `t`, `{τ ≤ t}` is `F_t`-measurable. -/
structure StoppingTime {Ω : Type*} {n : ℕ} (F : FiniteFiltration Ω n) where
  val : Ω → Fin (n + 1)
  measurable_le : ∀ t : Fin (n + 1), F.IsMeasurableEvent t (fun ω => val ω ≤ t)

namespace StoppingTime

variable {Ω : Type*} {n : ℕ} {F : FiniteFiltration Ω n}

/-- The constant stopping time `τ ≡ t`. -/
def const (F : FiniteFiltration Ω n) (t : Fin (n + 1)) : StoppingTime F where
  val := fun _ => t
  measurable_le := fun s => F.isMeasurableEvent_const s (t ≤ s)

lemma measurable_gt (τ : StoppingTime F) (t : Fin (n + 1)) :
    F.IsMeasurableEvent t (fun ω => t < τ.val ω) := by
  intro ω₁ ω₂ hrel
  have h := τ.measurable_le t ω₁ ω₂ hrel
  dsimp only at h ⊢
  constructor <;> intro hlt
  · exact lt_of_not_ge (mt h.mpr (not_le_of_gt hlt))
  · exact lt_of_not_ge (mt h.mp (not_le_of_gt hlt))

lemma measurable_eq (τ : StoppingTime F) (t : Fin (n + 1)) :
    F.IsMeasurableEvent t (fun ω => τ.val ω = t) := by
  intro ω₁ ω₂ hrel
  dsimp only
  by_cases ht : t.val = 0
  · have ht0 : t = 0 := Fin.ext ht
    subst ht0
    have h := τ.measurable_le 0 ω₁ ω₂ hrel
    simpa only [Fin.le_zero_iff] using h
  · let tprev : Fin (n + 1) := ⟨t.val - 1, by omega⟩
    have hprev_le : tprev ≤ t := by
      show t.val - 1 ≤ t.val
      omega
    have hle := τ.measurable_le t ω₁ ω₂ hrel
    have hprev := τ.measurable_le tprev ω₁ ω₂ (F.refines hprev_le hrel)
    dsimp only at hle hprev
    have hiff : ∀ ω, τ.val ω = t ↔ (τ.val ω ≤ t ∧ ¬ τ.val ω ≤ tprev) := by
      intro ω
      constructor
      · intro heq
        refine ⟨le_of_eq heq, ?_⟩
        intro hbad
        have hbad' : (τ.val ω).val ≤ tprev.val := hbad
        have : t.val ≤ t.val - 1 := by simpa [heq, tprev] using hbad'
        omega
      · rintro ⟨h1, h2⟩
        apply Fin.ext
        have h1' : (τ.val ω).val ≤ t.val := h1
        have h2' : ¬ (τ.val ω).val ≤ t.val - 1 := h2
        omega
    rw [hiff ω₁, hiff ω₂]
    exact and_congr hle (not_congr hprev)

/-- The stopped value `X_τ(ω) = X(τ(ω), ω)`. -/
def stoppedValue (X : Fin (n + 1) → Ω → ℝ) (τ : StoppingTime F) (ω : Ω) : ℝ :=
  X (τ.val ω) ω

end StoppingTime

section ConditionalExpectation

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- Total probability mass of the `F_t`-atom containing `ω`. -/
noncomputable def atomProb (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (t : Fin (n + 1)) (ω : Ω) : ℝ :=
  ∑ ω' ∈ F.atom t ω, P.prob ω'

lemma atomProb_nonneg (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (t : Fin (n + 1)) (ω : Ω) : 0 ≤ atomProb P F t ω :=
  Finset.sum_nonneg fun ω' _ => P.prob_nonneg ω'

lemma atomProb_eq_of_rel (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {t : Fin (n + 1)} {ω₁ ω₂ : Ω} (h : F.rel t ω₁ ω₂) :
    atomProb P F t ω₁ = atomProb P F t ω₂ := by
  unfold atomProb
  rw [F.atom_eq_of_rel h]

lemma prob_eq_zero_of_atomProb_eq_zero (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {t : Fin (n + 1)} {ω : Ω} (h : atomProb P F t ω = 0) : P.prob ω = 0 := by
  have hsum : ∑ ω' ∈ F.atom t ω, P.prob ω' = 0 := h
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun ω' _ => P.prob_nonneg ω')).mp hsum
  exact hzero ω (F.self_mem_atom t ω)

/-- Conditional expectation `E[f | F_t]` on a finite probability space.
On zero-probability atoms, `x / 0 = 0` by Lean's division convention. -/
noncomputable def condExp (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (t : Fin (n + 1)) (f : Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ ω' ∈ F.atom t ω, P.prob ω' * f ω') / atomProb P F t ω

lemma condExp_measurable (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (t : Fin (n + 1)) (f : Ω → ℝ) :
    F.IsMeasurable t (condExp P F t f) := by
  intro ω₁ ω₂ hrel
  unfold condExp
  rw [F.atom_eq_of_rel hrel, atomProb_eq_of_rel P F hrel]

/-- Fundamental defining property of conditional expectation:
for every `F_t`-measurable `g`, `E[g * E[f | F_t]] = E[g * f]`. -/
theorem expect_mul_condExp (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {t : Fin (n + 1)} {g : Ω → ℝ} (hg : F.IsMeasurable t g) (f : Ω → ℝ) :
    P.expect (fun ω => g ω * condExp P F t f ω) = P.expect (fun ω => g ω * f ω) := by
  unfold FiniteProbSpace.expect condExp
  have h1 : ∀ ω : Ω,
      P.prob ω * (g ω * ((∑ ω' ∈ F.atom t ω, P.prob ω' * f ω') / atomProb P F t ω)) =
      ∑ ω' : Ω, if F.rel t ω ω' then
        P.prob ω * g ω * (P.prob ω' * f ω') / atomProb P F t ω else 0 := by
    intro ω
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun ω' => F.rel t ω ω') = F.atom t ω := rfl
    rw [hfilt, ← Finset.sum_div, ← Finset.mul_sum]
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  have hswap : ∀ ω : Ω,
      (if F.rel t ω ω' then P.prob ω * g ω * (P.prob ω' * f ω') / atomProb P F t ω else 0) =
      (if F.rel t ω' ω then P.prob ω * (g ω' * (P.prob ω' * f ω') / atomProb P F t ω') else 0) := by
    intro ω
    by_cases hrel : F.rel t ω ω'
    · have hrel' : F.rel t ω' ω := F.symm t hrel
      simp only [hrel, hrel', ↓reduceIte]
      rw [hg ω ω' hrel, atomProb_eq_of_rel P F hrel]
      ring
    · have hrel' : ¬ F.rel t ω' ω := fun h => hrel (F.symm t h)
      simp only [hrel, hrel', ↓reduceIte]
  simp_rw [hswap]
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun ω => F.rel t ω' ω) = F.atom t ω' := rfl
  rw [hfilt, ← Finset.sum_mul]
  change atomProb P F t ω' * (g ω' * (P.prob ω' * f ω') / atomProb P F t ω') =
    P.prob ω' * (g ω' * f ω')
  by_cases ha : atomProb P F t ω' = 0
  · have hp : P.prob ω' = 0 := prob_eq_zero_of_atomProb_eq_zero P F ha
    simp [ha, hp]
  · field_simp [ha]

theorem expect_condExp (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (t : Fin (n + 1)) (f : Ω → ℝ) :
    P.expect (condExp P F t f) = P.expect f := by
  have h := expect_mul_condExp P F (F.isMeasurable_const t (1 : ℝ)) f
  simpa using h

lemma condExp_add (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (t : Fin (n + 1)) (f g : Ω → ℝ) (ω : Ω) :
    condExp P F t (fun ω' => f ω' + g ω') ω = condExp P F t f ω + condExp P F t g ω := by
  unfold condExp
  simp_rw [mul_add, Finset.sum_add_distrib, add_div]

lemma condExp_sub (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (t : Fin (n + 1)) (f g : Ω → ℝ) (ω : Ω) :
    condExp P F t (fun ω' => f ω' - g ω') ω = condExp P F t f ω - condExp P F t g ω := by
  unfold condExp
  simp_rw [mul_sub, Finset.sum_sub_distrib, sub_div]

lemma condExp_neg (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (t : Fin (n + 1)) (f : Ω → ℝ) (ω : Ω) :
    condExp P F t (fun ω' => -f ω') ω = -condExp P F t f ω := by
  unfold condExp
  simp_rw [mul_neg, Finset.sum_neg_distrib, neg_div]

lemma condExp_mono (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (t : Fin (n + 1)) {f g : Ω → ℝ} (hfg : ∀ ω, f ω ≤ g ω) (ω : Ω) :
    condExp P F t f ω ≤ condExp P F t g ω := by
  unfold condExp
  refine div_le_div_of_nonneg_right ?_ (atomProb_nonneg P F t ω)
  exact Finset.sum_le_sum fun ω' _ => mul_le_mul_of_nonneg_left (hfg ω') (P.prob_nonneg ω')

lemma condExp_of_measurable (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {t : Fin (n + 1)} {f : Ω → ℝ} (hf : F.IsMeasurable t f) {ω : Ω}
    (ha : atomProb P F t ω ≠ 0) :
    condExp P F t f ω = f ω := by
  unfold condExp
  have hsum : ∑ ω' ∈ F.atom t ω, P.prob ω' * f ω' = atomProb P F t ω * f ω := by
    unfold atomProb
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω' hω' => ?_
    rw [F.mem_atom] at hω'
    rw [hf ω ω' hω']
  rw [hsum, mul_div_cancel_left₀ _ ha]

lemma condExp_of_measurable_ae (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {t : Fin (n + 1)} {f : Ω → ℝ} (hf : F.IsMeasurable t f) {ω : Ω}
    (hp : P.prob ω ≠ 0) :
    condExp P F t f ω = f ω := by
  apply condExp_of_measurable P F hf
  intro ha
  exact hp (prob_eq_zero_of_atomProb_eq_zero P F ha)

lemma abs_condExp_le_condExp_abs (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (t : Fin (n + 1)) (f : Ω → ℝ) (ω : Ω) :
    |condExp P F t f ω| ≤ condExp P F t (fun ω' => |f ω'|) ω := by
  unfold condExp
  rw [abs_div, abs_of_nonneg (atomProb_nonneg P F t ω)]
  refine div_le_div_of_nonneg_right ?_ (atomProb_nonneg P F t ω)
  calc
    |∑ ω' ∈ F.atom t ω, P.prob ω' * f ω'|
        ≤ ∑ ω' ∈ F.atom t ω, |P.prob ω' * f ω'| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ω' ∈ F.atom t ω, P.prob ω' * |f ω'| := by
        refine Finset.sum_congr rfl fun ω' _ => ?_
        rw [abs_mul, abs_of_nonneg (P.prob_nonneg ω')]

/-- `X` is a discrete martingale with respect to `(P, F)` iff it is adapted and
every `F_t`-measurable event has zero expected increment. -/
def IsMartingale (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) : Prop :=
  F.IsAdapted X ∧
    ∀ (t : Fin n) (A : Ω → Prop), F.IsMeasurableEvent t.castSucc A →
      P.expect (fun ω => ind A ω * (X t.succ ω - X t.castSucc ω)) = 0

/-- `X` is a discrete supermartingale with respect to `(P, F)` iff it is adapted and
every `F_t`-measurable event has nonpositive expected increment. -/
def IsSupermartingale (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) : Prop :=
  F.IsAdapted X ∧
    ∀ (t : Fin n) (A : Ω → Prop), F.IsMeasurableEvent t.castSucc A →
      P.expect (fun ω => ind A ω * (X t.succ ω - X t.castSucc ω)) ≤ 0

/-- `X` is a discrete submartingale with respect to `(P, F)` iff it is adapted and
every `F_t`-measurable event has nonnegative expected increment. -/
def IsSubmartingale (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) : Prop :=
  F.IsAdapted X ∧
    ∀ (t : Fin n) (A : Ω → Prop), F.IsMeasurableEvent t.castSucc A →
      0 ≤ P.expect (fun ω => ind A ω * (X t.succ ω - X t.castSucc ω))

lemma expect_atom_ind_mul (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (t : Fin (n + 1)) (ω₀ : Ω) (f : Ω → ℝ) :
    P.expect (fun ω => ind (fun ω' => F.rel t ω₀ ω') ω * f ω) =
      ∑ ω ∈ F.atom t ω₀, P.prob ω * f ω := by
  unfold FiniteProbSpace.expect ind
  have h : ∀ ω : Ω, P.prob ω * ((if F.rel t ω₀ ω then (1 : ℝ) else 0) * f ω) =
      if F.rel t ω₀ ω then P.prob ω * f ω else 0 := by
    intro ω
    split_ifs <;> ring
  simp_rw [h]
  rw [← Finset.sum_filter]
  rfl

omit [Fintype Ω] in
lemma isMeasurableEvent_rel (F : FiniteFiltration Ω n) (t : Fin (n + 1)) (ω₀ : Ω) :
    F.IsMeasurableEvent t (fun ω => F.rel t ω₀ ω) := by
  intro ω₁ ω₂ hrel
  exact ⟨fun h1 => F.trans t h1 hrel, fun h2 => F.trans t h2 (F.symm t hrel)⟩

/-- Characterization of martingales via conditional expectation: `E[X_{t+1} | F_t] = X_t` a.s. -/
theorem isMartingale_iff_condExp (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) :
    IsMartingale P F X ↔
      F.IsAdapted X ∧
        ∀ (t : Fin n) (ω : Ω), P.prob ω ≠ 0 →
          condExp P F t.castSucc (X t.succ) ω = X t.castSucc ω := by
  constructor
  · rintro ⟨hadapt, hmart⟩
    refine ⟨hadapt, fun t ω hp => ?_⟩
    have ha : atomProb P F t.castSucc ω ≠ 0 := by
      intro h0
      exact hp (prob_eq_zero_of_atomProb_eq_zero P F h0)
    have hzero := hmart t (fun ω' => F.rel t.castSucc ω ω') (isMeasurableEvent_rel F t.castSucc ω)
    rw [expect_atom_ind_mul] at hzero
    have hsub : ∑ ω' ∈ F.atom t.castSucc ω, P.prob ω' * (X t.succ ω' - X t.castSucc ω') =
        (∑ ω' ∈ F.atom t.castSucc ω, P.prob ω' * X t.succ ω') -
        atomProb P F t.castSucc ω * X t.castSucc ω := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      unfold atomProb
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω' hω' => ?_
      rw [F.mem_atom] at hω'
      rw [hadapt t.castSucc ω ω' hω']
    rw [hsub] at hzero
    have heq : ∑ ω' ∈ F.atom t.castSucc ω, P.prob ω' * X t.succ ω' =
        atomProb P F t.castSucc ω * X t.castSucc ω := by linarith
    unfold condExp
    rw [heq, mul_div_cancel_left₀ _ ha]
  · rintro ⟨hadapt, hcond⟩
    refine ⟨hadapt, fun t A hA => ?_⟩
    have hg := F.isMeasurableEvent_ind hA
    have h1 := expect_mul_condExp P F hg (fun ω => X t.succ ω - X t.castSucc ω)
    rw [← h1]
    have hzero : ∀ ω, P.prob ω ≠ 0 →
        ind A ω * condExp P F t.castSucc (fun ω' => X t.succ ω' - X t.castSucc ω') ω = 0 := by
      intro ω hp
      rw [condExp_sub, condExp_of_measurable_ae P F (hadapt t.castSucc) hp, hcond t ω hp]
      ring
    rw [P.expect_congr_ae hzero, P.expect_zero]

/-- Characterization of supermartingales via conditional expectation: `E[X_{t+1} | F_t] ≤ X_t` a.s. -/
theorem isSupermartingale_iff_condExp (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) :
    IsSupermartingale P F X ↔
      F.IsAdapted X ∧
        ∀ (t : Fin n) (ω : Ω), P.prob ω ≠ 0 →
          condExp P F t.castSucc (X t.succ) ω ≤ X t.castSucc ω := by
  constructor
  · rintro ⟨hadapt, hsup⟩
    refine ⟨hadapt, fun t ω hp => ?_⟩
    have ha_pos : 0 < atomProb P F t.castSucc ω := by
      apply lt_of_le_of_ne (atomProb_nonneg P F t.castSucc ω)
      intro h0
      exact hp (prob_eq_zero_of_atomProb_eq_zero P F h0.symm)
    have hle := hsup t (fun ω' => F.rel t.castSucc ω ω') (isMeasurableEvent_rel F t.castSucc ω)
    rw [expect_atom_ind_mul] at hle
    have hsub : ∑ ω' ∈ F.atom t.castSucc ω, P.prob ω' * (X t.succ ω' - X t.castSucc ω') =
        (∑ ω' ∈ F.atom t.castSucc ω, P.prob ω' * X t.succ ω') -
        atomProb P F t.castSucc ω * X t.castSucc ω := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      unfold atomProb
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω' hω' => ?_
      rw [F.mem_atom] at hω'
      rw [hadapt t.castSucc ω ω' hω']
    rw [hsub] at hle
    unfold condExp
    rw [div_le_iff₀ ha_pos]
    linarith
  · rintro ⟨hadapt, hcond⟩
    refine ⟨hadapt, fun t A hA => ?_⟩
    have hg := F.isMeasurableEvent_ind hA
    have h1 := expect_mul_condExp P F hg (fun ω => X t.succ ω - X t.castSucc ω)
    rw [← h1]
    have hle : ∀ ω, P.prob ω ≠ 0 →
        ind A ω * condExp P F t.castSucc (fun ω' => X t.succ ω' - X t.castSucc ω') ω ≤ 0 := by
      intro ω hp
      rw [condExp_sub, condExp_of_measurable_ae P F (hadapt t.castSucc) hp]
      have hdiff : condExp P F t.castSucc (X t.succ) ω - X t.castSucc ω ≤ 0 := by
        linarith [hcond t ω hp]
      exact mul_nonpos_of_nonneg_of_nonpos (ind_nonneg A ω) hdiff
    calc
      P.expect (fun ω => ind A ω * condExp P F t.castSucc (fun ω' => X t.succ ω' - X t.castSucc ω') ω)
          ≤ P.expect (fun _ => 0) := P.expect_mono_ae hle
      _ = 0 := P.expect_zero

end ConditionalExpectation

end PracticalMartingales
