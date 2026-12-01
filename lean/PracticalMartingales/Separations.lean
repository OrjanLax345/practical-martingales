import PracticalMartingales.NoSmallChecklist
import PracticalMartingales.PositiveTheory

/-!
# Concrete Separation Theorems & Exact Zero-Error Markov Collapse

This file machine-checks the core separation theorems from `notes/separation_theory.md`
(all with exact rational arithmetic in `ℝ`, ZERO `sorry`, ZERO `native_decide`):

1. **General Stopping-Time Classes** (in the natural filtration `FiniteFiltration.natural X`):
   - `spaceTimeHittingTime X A` (`S_Mark`: `inf { t : X_t ∈ A_t } ∧ n`)
   - `spatialHittingTime X B` (`S_hom`: `inf { t : X_t ∈ B } ∧ n`)
   - `intervalExitTime X I` (`S_int`: `inf { t : X_t ∉ I } ∧ n` for any convex/order-convex `I : Set ℝ`,
     simultaneously covering open, closed, half-open, rays, singletons, `∅`, and `ℝ`!)
   - `oneStepMarkovProbe X t A` (`S_{1-probe}`: `t + 1_{X_t ∈ A}`)

2. **Proposition S1a (`sep_S1a_horizon2_hom_vs_markov`)**:
   2-path horizon-2 process `(0, 0, 1)` / `(0, -1, -1)` fools EVERY spatial hitting time `S_hom`
   (exact 0), yet deterministic `τ ≡ 1` achieves `|E[X_1] - E[X_0]| = 1/2`.

3. **Theorem S1c (`sep_S1c_intervals_lt_markov`)**:
   2-path horizon-3 process `(0, 1, δ, 1)` / `(0, -1, -δ, -1)` (`0 < δ < 1`, canonical `δ = 1/2`):
   - `E[X_t] = 0` for all `t`,
   - `E[X_{τ_I}] = 0` for **EVERY** interval `I : Set ℝ` (`IsInterval I`),
   - yet the single-point Markov hitting time `τ_{-δ}` achieves `E[X_{τ_{-δ}}] - E[X_0] = (1 - δ) / 2`
     (`= 1/4` at `δ = 1/2`).

4. **Theorem S2a (`sep_S2a_markov_hitting_trap`)**:
   4-path horizon-3 process `(0, 1/2, 1, 1), (0, 1/2, 0, 1), (0, -1/2, 0, -1), (0, -1/2, -1, -1)`:
   - Exact `(S_{1-probe}, 0)-MPP` (`E[X_t] = 0` and `E[X_{τ_{t, A}}] = 0` for ALL `t, A`),
   - yet the one-sided lower threshold hitting time `τ_{-1/2}^≤` achieves `E[X_τ] - E[X_0] = 1/4`.

5. **Theorem S2b (`sep_S2b_hom_and_1probe_lt_markov_and_2mem`)**:
   14-path skew-symmetric `D_3` process on `G = {-1/2, 1/6, 1/3}`:
   - Bounded in `[-1, 1]`,
   - Exact `0` on ALL `S_det`, ALL `S_{1-probe}`, and ALL `S_hom` (`∀ B : Set ℝ, E[X_{τ_B}] = 0`),
   - yet a space-time hitting time `τ_A ∈ S_Mark` achieves `E[X_{τ_A}] - E[X_0] = 1/36`,
   - and a 2-step memory stopping time achieves `E[X_T] - E[X_0] = 1/12`.

6. **Theorem S2c (`sep_S2c_markov_exact_collapse`)**:
   On ANY finite probability space and ANY process `X`,
   `IsMartingale P (FiniteFiltration.natural X) X ↔ ∀ A, E[X_{spaceTimeHittingTime X A}] = E[X_0]`.

7. **Theorem 4 (Part 2 & Part 3)**:
   - `sep_thm4_trivial_F0_tight`: Deterministic `X_0 = 0, X_t = (-1)^(t-1)` attains `D_1(X) = 2n - 1`
     with `|E[X_τ] - E[X_0]| ≤ 1` for all `τ`.
   - `sep_thm4_one_sided_unbounded`: Deterministic `(0, -1, 0)` has `E[X_τ] ≤ 0 = E[X_0]` for all `τ`
     yet `totalPredictableDrift = 2` (positive drift `1`).
-/

namespace PracticalMartingales

open scoped BigOperators
open Classical

section StoppingTimeClasses

variable {Ω : Type*} {n : ℕ}

/-- A subset `I ⊆ ℝ` is an interval iff it is order-convex: `x, z ∈ I` and `x ≤ y ≤ z` implies `y ∈ I`.
This covers ALL open, closed, half-open intervals, rays, singletons, `∅`, and `ℝ` simultaneously. -/
def IsInterval (I : Set ℝ) : Prop :=
  ∀ ⦃x y z : ℝ⦄, x ∈ I → z ∈ I → x ≤ y → y ≤ z → y ∈ I

private lemma hitSet_nonempty (X : Fin (n + 1) → Ω → ℝ) (A : Fin (n + 1) → Set ℝ) (ω : Ω) :
    (Finset.univ.filter (fun t : Fin (n + 1) => X t ω ∈ A t ∨ t = Fin.last n)).Nonempty :=
  ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩⟩

/-- **Time-inhomogeneous space-time hitting time** `τ_A = inf { t : X_t ∈ A_t } ∧ n` (`S_Mark`),
valid in the natural filtration `FiniteFiltration.natural X`. -/
noncomputable def spaceTimeHittingTime (X : Fin (n + 1) → Ω → ℝ) (A : Fin (n + 1) → Set ℝ) :
    StoppingTime (FiniteFiltration.natural X) where
  val := fun ω =>
    (Finset.univ.filter (fun t : Fin (n + 1) => X t ω ∈ A t ∨ t = Fin.last n)).min'
      (hitSet_nonempty X A ω)
  measurable_le := by
    intro t ω₁ ω₂ hrel
    have hchar : ∀ ω,
        ((Finset.univ.filter (fun s : Fin (n + 1) => X s ω ∈ A s ∨ s = Fin.last n)).min'
          (hitSet_nonempty X A ω) ≤ t) ↔
        ∃ s : Fin (n + 1), s ≤ t ∧ (X s ω ∈ A s ∨ s = Fin.last n) := by
      intro ω
      constructor
      · intro hle
        refine ⟨_, hle, ?_⟩
        exact (Finset.mem_filter.mp (Finset.min'_mem _ (hitSet_nonempty X A ω))).2
      · rintro ⟨s, hsle, hs⟩
        have hmem : s ∈ Finset.univ.filter (fun u : Fin (n + 1) => X u ω ∈ A u ∨ u = Fin.last n) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩
        exact le_trans (Finset.min'_le _ s hmem) hsle
    dsimp only
    rw [hchar ω₁, hchar ω₂]
    refine exists_congr fun s => and_congr_right fun hst => ?_
    rw [hrel s hst]

lemma spaceTimeHittingTime_val_le_iff (X : Fin (n + 1) → Ω → ℝ) (A : Fin (n + 1) → Set ℝ)
    (ω : Ω) (t : Fin (n + 1)) :
    (spaceTimeHittingTime X A).val ω ≤ t ↔
      ∃ s : Fin (n + 1), s ≤ t ∧ (X s ω ∈ A s ∨ s = Fin.last n) := by
  unfold spaceTimeHittingTime
  dsimp only
  constructor
  · intro hle
    exact ⟨_, hle, (Finset.mem_filter.mp (Finset.min'_mem _ (hitSet_nonempty X A ω))).2⟩
  · rintro ⟨s, hsle, hs⟩
    exact le_trans (Finset.min'_le _ s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)) hsle

lemma spaceTimeHittingTime_val_eq (X : Fin (n + 1) → Ω → ℝ) (A : Fin (n + 1) → Set ℝ)
    (ω : Ω) (t : Fin (n + 1))
    (hhit : X t ω ∈ A t ∨ t = Fin.last n)
    (hprev : ∀ s : Fin (n + 1), s < t → ¬ (X s ω ∈ A s ∨ s = Fin.last n)) :
    (spaceTimeHittingTime X A).val ω = t := by
  apply le_antisymm
  · exact (spaceTimeHittingTime_val_le_iff X A ω t).mpr ⟨t, le_rfl, hhit⟩
  · by_contra hlt
    have hlt' : (spaceTimeHittingTime X A).val ω < t := lt_of_not_ge hlt
    have hmem := (Finset.mem_filter.mp (Finset.min'_mem _ (hitSet_nonempty X A ω))).2
    exact hprev _ hlt' hmem

/-- **Time-homogeneous spatial hitting time** `τ_B = inf { t : X_t ∈ B } ∧ n` (`S_hom`). -/
noncomputable def spatialHittingTime (X : Fin (n + 1) → Ω → ℝ) (B : Set ℝ) :
    StoppingTime (FiniteFiltration.natural X) :=
  spaceTimeHittingTime X (fun _ => B)

/-- **Interval exit time** `τ_I = inf { t : X_t ∉ I } ∧ n` (`S_int`). -/
noncomputable def intervalExitTime (X : Fin (n + 1) → Ω → ℝ) (I : Set ℝ) :
    StoppingTime (FiniteFiltration.natural X) :=
  spatialHittingTime X Iᶜ

/-- **One-step Markov probe** `τ_{t, A} = t + 1_{X_t ∈ A}` (`S_{1-probe}`). -/
noncomputable def oneStepMarkovProbe (X : Fin (n + 1) → Ω → ℝ) (t : Fin n) (A : Set ℝ) :
    StoppingTime (FiniteFiltration.natural X) :=
  oneStepProbe (FiniteFiltration.natural X) t (fun ω => X t.castSucc ω ∈ A)
    (fun ω₁ ω₂ hrel => by dsimp only; rw [hrel t.castSucc le_rfl])

end StoppingTimeClasses

section TheoremS1

/-- **Proposition S1a**: 2-path horizon-2 process `(0, 0, 1)` / `(0, -1, -1)`. -/
def procS1a : Fin 3 → Bool → ℝ
  | 0, _ => 0
  | 1, true => 0
  | 1, false => -1
  | 2, true => 1
  | 2, false => -1

theorem sep_S1a_horizon2_hom_vs_markov :
    (∀ t b, |procS1a t b| ≤ 1) ∧
    (∀ B : Set ℝ,
      uniformCoin.expect (StoppingTime.stoppedValue procS1a (spatialHittingTime procS1a B)) =
        uniformCoin.expect (procS1a 0)) ∧
    |uniformCoin.expect (StoppingTime.stoppedValue procS1a
        (StoppingTime.const (FiniteFiltration.natural procS1a) 1)) -
      uniformCoin.expect (procS1a 0)| = 1 / 2 := by
  have h0 : uniformCoin.expect (procS1a 0) = 0 := by
    unfold FiniteProbSpace.expect uniformCoin procS1a
    rw [Fintype.sum_bool]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro t b
    fin_cases t <;> cases b <;> simp [procS1a]
  · intro B
    rw [h0]
    unfold FiniteProbSpace.expect StoppingTime.stoppedValue uniformCoin
    rw [Fintype.sum_bool]
    by_cases h0B : (0 : ℝ) ∈ B
    · have ht : (spatialHittingTime procS1a B).val true = 0 :=
        spaceTimeHittingTime_val_eq procS1a _ true 0 (Or.inl h0B) (fun s hs => absurd hs (Fin.not_lt_zero s))
      have hf : (spatialHittingTime procS1a B).val false = 0 :=
        spaceTimeHittingTime_val_eq procS1a _ false 0 (Or.inl h0B) (fun s hs => absurd hs (Fin.not_lt_zero s))
      rw [ht, hf]; simp [procS1a]
    · have ht : (spatialHittingTime procS1a B).val true = 2 := by
        apply spaceTimeHittingTime_val_eq procS1a _ true 2 (Or.inr rfl)
        intro s hs
        fin_cases s
        · simp [procS1a, h0B]
        · simp [procS1a, h0B]
        · exact absurd hs (lt_irrefl _)
      have hval_f : procS1a ((spatialHittingTime procS1a B).val false) false = -1 := by
        have hne0 : (spatialHittingTime procS1a B).val false ≠ 0 := by
          intro h
          have hle := (spaceTimeHittingTime_val_le_iff procS1a _ false 0).mp (le_of_eq h)
          rcases hle with ⟨s, hsle, hhit⟩
          have hs0 : s = 0 := Fin.le_zero_iff.mp hsle
          subst hs0
          rcases hhit with h1 | h2
          · exact h0B h1
          · exact absurd h2 (by decide)
        generalize (spatialHittingTime procS1a B).val false = k at hne0 ⊢
        fin_cases k
        · exact absurd rfl hne0
        · simp [procS1a]
        · simp [procS1a]
      rw [ht, hval_f]
      simp [procS1a]
  · rw [h0, sub_zero]
    unfold FiniteProbSpace.expect StoppingTime.stoppedValue StoppingTime.const uniformCoin
    rw [Fintype.sum_bool]
    simp [procS1a]

/-- **Theorem S1c**: 2-path horizon-3 time-homogeneous Markov chain `(0, 1, δ, 1)` / `(0, -1, -δ, -1)`. -/
def procS1c (δ : ℝ) : Fin 4 → Bool → ℝ
  | 0, _ => 0
  | 1, true => 1
  | 1, false => -1
  | 2, true => δ
  | 2, false => -δ
  | 3, true => 1
  | 3, false => -1

theorem sep_S1c_intervals_lt_markov {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∀ t b, |procS1c δ t b| ≤ 1) ∧
    (∀ t : Fin 4, uniformCoin.expect (procS1c δ t) = 0) ∧
    (∀ I : Set ℝ, IsInterval I →
      uniformCoin.expect (StoppingTime.stoppedValue (procS1c δ) (intervalExitTime (procS1c δ) I)) = 0) ∧
    uniformCoin.expect (StoppingTime.stoppedValue (procS1c δ) (spatialHittingTime (procS1c δ) {-δ})) -
      uniformCoin.expect (procS1c δ 0) = (1 - δ) / 2 := by
  have hdet : ∀ t : Fin 4, uniformCoin.expect (procS1c δ t) = 0 := by
    intro t
    unfold FiniteProbSpace.expect uniformCoin
    rw [Fintype.sum_bool]
    fin_cases t <;> simp [procS1c]
  refine ⟨?_, hdet, ?_, ?_⟩
  · intro t b
    fin_cases t <;> cases b <;> simp [procS1c] <;> rw [abs_le] <;> constructor <;> linarith
  · intro I hI
    unfold FiniteProbSpace.expect StoppingTime.stoppedValue uniformCoin
    rw [Fintype.sum_bool]
    by_cases h0I : (0 : ℝ) ∈ I
    · -- `0 ∈ I`: on Path `+`, stopped value is `+1`; on Path `-`, stopped value is `-1`.
      have hpos : procS1c δ ((intervalExitTime (procS1c δ) I).val true) true = 1 := by
        by_cases h1I : (1 : ℝ) ∈ I
        · have hδI : δ ∈ I := hI h0I h1I (le_of_lt hδ0) (le_of_lt hδ1)
          have hval : (intervalExitTime (procS1c δ) I).val true = 3 := by
            apply spaceTimeHittingTime_val_eq (procS1c δ) _ true 3 (Or.inr rfl)
            intro s hs
            fin_cases s
            · simp [procS1c, h0I]
            · simp [procS1c, h1I]
            · simp [procS1c, hδI]
            · exact absurd hs (lt_irrefl _)
          rw [hval]; simp [procS1c]
        · have hval : (intervalExitTime (procS1c δ) I).val true = 1 := by
            apply spaceTimeHittingTime_val_eq (procS1c δ) _ true 1 (Or.inl h1I)
            intro s hs
            fin_cases s
            · simp [procS1c, h0I]
            · exact absurd hs (lt_irrefl _)
            · exact absurd hs (by decide)
            · exact absurd hs (by decide)
          rw [hval]; simp [procS1c]
      have hneg : procS1c δ ((intervalExitTime (procS1c δ) I).val false) false = -1 := by
        by_cases hm1I : (-1 : ℝ) ∈ I
        · have hmδI : -δ ∈ I := hI hm1I h0I (by linarith) (by linarith)
          have hval : (intervalExitTime (procS1c δ) I).val false = 3 := by
            apply spaceTimeHittingTime_val_eq (procS1c δ) _ false 3 (Or.inr rfl)
            intro s hs
            fin_cases s
            · simp [procS1c, h0I]
            · simp [procS1c, hm1I]
            · simp [procS1c, hmδI]
            · exact absurd hs (lt_irrefl _)
          rw [hval]; simp [procS1c]
        · have hval : (intervalExitTime (procS1c δ) I).val false = 1 := by
            apply spaceTimeHittingTime_val_eq (procS1c δ) _ false 1 (Or.inl hm1I)
            intro s hs
            fin_cases s
            · simp [procS1c, h0I]
            · exact absurd hs (lt_irrefl _)
            · exact absurd hs (by decide)
            · exact absurd hs (by decide)
          rw [hval]; simp [procS1c]
      rw [hpos, hneg]; ring
    · -- `0 ∉ I`: stops immediately at `t = 0` on both paths.
      have ht : (intervalExitTime (procS1c δ) I).val true = 0 :=
        spaceTimeHittingTime_val_eq (procS1c δ) _ true 0 (Or.inl h0I) (fun s hs => absurd hs (Fin.not_lt_zero s))
      have hf : (intervalExitTime (procS1c δ) I).val false = 0 :=
        spaceTimeHittingTime_val_eq (procS1c δ) _ false 0 (Or.inl h0I) (fun s hs => absurd hs (Fin.not_lt_zero s))
      rw [ht, hf]; simp [procS1c]
  · rw [hdet 0, sub_zero]
    unfold FiniteProbSpace.expect StoppingTime.stoppedValue uniformCoin
    rw [Fintype.sum_bool]
    have ht : (spatialHittingTime (procS1c δ) {-δ}).val true = 3 := by
      apply spaceTimeHittingTime_val_eq (procS1c δ) _ true 3 (Or.inr rfl)
      intro s hs
      fin_cases s
      · simp [procS1c]; linarith
      · simp [procS1c]; linarith
      · simp [procS1c]; linarith
      · exact absurd hs (lt_irrefl _)
    have hf : (spatialHittingTime (procS1c δ) {-δ}).val false = 2 := by
      apply spaceTimeHittingTime_val_eq (procS1c δ) _ false 2 (Or.inl (Set.mem_singleton (-δ)))
      intro s hs
      fin_cases s
      · simp [procS1c]; linarith
      · simp [procS1c]; linarith
      · exact absurd hs (lt_irrefl _)
      · exact absurd hs (by decide)
    rw [ht, hf]; simp [procS1c]; ring

/-- Canonical `δ = 1/2` instance of Theorem S1c: exact gap `1/4`. -/
theorem sep_S1c_canonical_half :
    (∀ I : Set ℝ, IsInterval I →
      uniformCoin.expect (StoppingTime.stoppedValue (procS1c (1 / 2)) (intervalExitTime (procS1c (1 / 2)) I)) = 0) ∧
    uniformCoin.expect (StoppingTime.stoppedValue (procS1c (1 / 2)) (spatialHittingTime (procS1c (1 / 2)) {-(1 / 2)})) -
      uniformCoin.expect (procS1c (1 / 2) 0) = 1 / 4 := by
  have h := sep_S1c_intervals_lt_markov (δ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  exact ⟨h.2.2.1, by linarith [h.2.2.2]⟩

end TheoremS1

section TheoremS2a

/-- Uniform probability space on `Fin 4` (`1/4` each). -/
noncomputable def probS2a : FiniteProbSpace (Fin 4) where
  prob := fun _ => (1 : ℝ) / 4
  prob_nonneg := fun _ => by norm_num
  prob_sum := by simp

/-- **Theorem S2a (Markov-Hitting-Time Trap)**: 4-path horizon-3 process
`(0, 1/2, 1, 1)`, `(0, 1/2, 0, 1)`, `(0, -1/2, 0, -1)`, `(0, -1/2, -1, -1)`. -/
noncomputable def procS2a : Fin 4 → Fin 4 → ℝ
  | 0, _ => 0
  | 1, 0 => 1 / 2
  | 1, 1 => 1 / 2
  | 1, 2 => -1 / 2
  | 1, 3 => -1 / 2
  | 2, 0 => 1
  | 2, 1 => 0
  | 2, 2 => 0
  | 2, 3 => -1
  | 3, 0 => 1
  | 3, 1 => 1
  | 3, 2 => -1
  | 3, 3 => -1

theorem sep_S2a_markov_hitting_trap :
    (∀ t ω, |procS2a t ω| ≤ 1) ∧
    (∀ t : Fin 4, probS2a.expect (procS2a t) = 0) ∧
    (∀ (t : Fin 3) (A : Set ℝ),
      probS2a.expect (StoppingTime.stoppedValue procS2a (oneStepMarkovProbe procS2a t A)) = 0) ∧
    probS2a.expect (StoppingTime.stoppedValue procS2a
        (spatialHittingTime procS2a {x : ℝ | x ≤ -(1 / 2)})) -
      probS2a.expect (procS2a 0) = 1 / 4 := by
  have hdet : ∀ t : Fin 4, probS2a.expect (procS2a t) = 0 := by
    intro t
    unfold FiniteProbSpace.expect probS2a
    rw [Fin.sum_univ_four]
    fin_cases t <;> simp [procS2a]
    norm_num
  refine ⟨?_, hdet, ?_, ?_⟩
  · intro t ω
    fin_cases t <;> fin_cases ω <;> simp [procS2a] <;> norm_num
  · intro t A
    have hsub := expect_oneStepProbe_sub probS2a (FiniteFiltration.natural procS2a) procS2a t
      (fun ω => procS2a t.castSucc ω ∈ A) (fun ω₁ ω₂ hrel => by dsimp only; rw [hrel t.castSucc le_rfl])
    have hzero : probS2a.expect (fun ω => ind (fun ω' => procS2a t.castSucc ω' ∈ A) ω *
        (procS2a t.succ ω - procS2a t.castSucc ω)) = 0 := by
      unfold FiniteProbSpace.expect probS2a ind
      rw [Fin.sum_univ_four]
      fin_cases t
      · -- `t = 0`: `X_0 = 0` on all 4 paths
        change (1 / 4 : ℝ) * ((if procS2a 0 0 ∈ A then 1 else 0) * (procS2a 1 0 - procS2a 0 0)) +
          (1 / 4 : ℝ) * ((if procS2a 0 1 ∈ A then 1 else 0) * (procS2a 1 1 - procS2a 0 1)) +
          (1 / 4 : ℝ) * ((if procS2a 0 2 ∈ A then 1 else 0) * (procS2a 1 2 - procS2a 0 2)) +
          (1 / 4 : ℝ) * ((if procS2a 0 3 ∈ A then 1 else 0) * (procS2a 1 3 - procS2a 0 3)) = 0
        simp only [procS2a]
        by_cases h0 : (0 : ℝ) ∈ A
        · simp [h0]; norm_num
        · simp [h0]
      · -- `t = 1`: `X_1 = 1/2` on `{0, 1}` and `-1/2` on `{2, 3}`
        change (1 / 4 : ℝ) * ((if procS2a 1 0 ∈ A then 1 else 0) * (procS2a 2 0 - procS2a 1 0)) +
          (1 / 4 : ℝ) * ((if procS2a 1 1 ∈ A then 1 else 0) * (procS2a 2 1 - procS2a 1 1)) +
          (1 / 4 : ℝ) * ((if procS2a 1 2 ∈ A then 1 else 0) * (procS2a 2 2 - procS2a 1 2)) +
          (1 / 4 : ℝ) * ((if procS2a 1 3 ∈ A then 1 else 0) * (procS2a 2 3 - procS2a 1 3)) = 0
        simp only [procS2a]
        by_cases hp : (1 / 2 : ℝ) ∈ A <;> by_cases hm : (-1 / 2 : ℝ) ∈ A <;> simp only [hp, hm, ↓reduceIte] <;> ring
      · -- `t = 2`: `X_2 = 1` on `0`, `0` on `{1, 2}`, `-1` on `3`
        change (1 / 4 : ℝ) * ((if procS2a 2 0 ∈ A then 1 else 0) * (procS2a 3 0 - procS2a 2 0)) +
          (1 / 4 : ℝ) * ((if procS2a 2 1 ∈ A then 1 else 0) * (procS2a 3 1 - procS2a 2 1)) +
          (1 / 4 : ℝ) * ((if procS2a 2 2 ∈ A then 1 else 0) * (procS2a 3 2 - procS2a 2 2)) +
          (1 / 4 : ℝ) * ((if procS2a 2 3 ∈ A then 1 else 0) * (procS2a 3 3 - procS2a 2 3)) = 0
        simp only [procS2a]
        by_cases h0 : (0 : ℝ) ∈ A <;> simp [h0]
    change probS2a.expect (StoppingTime.stoppedValue procS2a (oneStepProbe _ _ _ _)) = 0
    have ht := hdet t.castSucc
    linarith
  · rw [hdet 0, sub_zero]
    unfold FiniteProbSpace.expect StoppingTime.stoppedValue probS2a
    rw [Fin.sum_univ_four]
    let B : Set ℝ := {x : ℝ | x ≤ -(1 / 2)}
    have hω0 : (spatialHittingTime procS2a B).val 0 = 3 := by
      apply spaceTimeHittingTime_val_eq procS2a _ 0 3 (Or.inr rfl)
      intro s hs; fin_cases s <;> simp [procS2a, B] <;> try norm_num
      exact absurd hs (lt_irrefl _)
    have hω1 : (spatialHittingTime procS2a B).val 1 = 3 := by
      apply spaceTimeHittingTime_val_eq procS2a _ 1 3 (Or.inr rfl)
      intro s hs
      fin_cases s
      · simp [procS2a, B]
      · simp [procS2a, B]
      · simp [procS2a, B]
      · exact absurd hs (lt_irrefl _)
    have hω2 : (spatialHittingTime procS2a B).val 2 = 1 := by
      apply spaceTimeHittingTime_val_eq procS2a _ 2 1 (Or.inl (by simp [procS2a, B]; norm_num))
      intro s hs; fin_cases s
      · simp [procS2a, B]
      · exact absurd hs (lt_irrefl _)
      · exact absurd hs (by decide)
      · exact absurd hs (by decide)
    have hω3 : (spatialHittingTime procS2a B).val 3 = 1 := by
      apply spaceTimeHittingTime_val_eq procS2a _ 3 1 (Or.inl (by simp [procS2a, B]; norm_num))
      intro s hs; fin_cases s
      · simp [procS2a, B]
      · exact absurd hs (lt_irrefl _)
      · exact absurd hs (by decide)
      · exact absurd hs (by decide)
    change (1 / 4 : ℝ) * procS2a ((spatialHittingTime procS2a B).val 0) 0 +
      (1 / 4 : ℝ) * procS2a ((spatialHittingTime procS2a B).val 1) 1 +
      (1 / 4 : ℝ) * procS2a ((spatialHittingTime procS2a B).val 2) 2 +
      (1 / 4 : ℝ) * procS2a ((spatialHittingTime procS2a B).val 3) 3 = 1 / 4
    rw [hω0, hω1, hω2, hω3]
    simp [procS2a]; norm_num

end TheoremS2a

section TheoremS2b

/-- The 3-point grid `G = {-1/2, 1/6, 1/3}` for Theorem S2b. -/
noncomputable def gridS2b : Fin 3 → ℝ
  | 0 => -(1 / 2)
  | 1 => 1 / 6
  | 2 => 1 / 3

/-- The 3×3 skew-symmetric circulant drift matrix `D_3` for Theorem S2b. -/
def matD3 : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 0
  | 0, 1 => 1
  | 0, 2 => -1
  | 1, 0 => -1
  | 1, 1 => 0
  | 1, 2 => 1
  | 2, 0 => 1
  | 2, 1 => -1
  | 2, 2 => 0

/-- Sample space of Theorem S2b: 9 inner pairs `(i, j) ∈ Fin 3 × Fin 3` plus 5 absorbing paths
indexed by `Fin 5` (`(g_0, -1), (g_1, +1), (g_1, -1), (g_2, +1), (g_2, -1)`). -/
abbrev OmegaS2b := (Fin 3 × Fin 3) ⊕ Fin 5

noncomputable def probS2b : FiniteProbSpace OmegaS2b where
  prob
    | Sum.inl _ => 1 / 18
    | Sum.inr 0 => 1 / 6
    | Sum.inr 1 => 1 / 9
    | Sum.inr 2 => 1 / 18
    | Sum.inr 3 => 5 / 36
    | Sum.inr 4 => 1 / 36
  prob_nonneg := by
    intro ω
    rcases ω with ⟨i, j⟩ | k
    · norm_num
    · fin_cases k <;> norm_num
  prob_sum := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, Fin.sum_univ_five]
    norm_num

/-- **Theorem S2b (14-path Skew-Symmetric Process `C-S2b`)**. -/
noncomputable def procS2b : Fin 4 → OmegaS2b → ℝ
  | 0, _ => 0
  | 1, Sum.inl (i, _) => gridS2b i
  | 1, Sum.inr 0 => gridS2b 0
  | 1, Sum.inr 1 => gridS2b 1
  | 1, Sum.inr 2 => gridS2b 1
  | 1, Sum.inr 3 => gridS2b 2
  | 1, Sum.inr 4 => gridS2b 2
  | 2, Sum.inl (_, j) => gridS2b j
  | 2, Sum.inr 0 => -1
  | 2, Sum.inr 1 => 1
  | 2, Sum.inr 2 => -1
  | 2, Sum.inr 3 => 1
  | 2, Sum.inr 4 => -1
  | 3, Sum.inl (i, j) => gridS2b j + (1 / 2) * matD3 i j
  | 3, Sum.inr 0 => -1
  | 3, Sum.inr 1 => 1
  | 3, Sum.inr 2 => -1
  | 3, Sum.inr 3 => 1
  | 3, Sum.inr 4 => -1

private lemma procS2b_martingale_step0 (A : OmegaS2b → Prop)
    (hA : (FiniteFiltration.natural procS2b).IsMeasurableEvent 0 A) :
    probS2b.expect (fun ω => ind A ω * (procS2b 1 ω - procS2b 0 ω)) = 0 := by
  have hconst : ∀ ω : OmegaS2b, A ω ↔ A (Sum.inr 0) :=
    fun ω => hA ω (Sum.inr 0) (fun s hs => by
      have hs0 : s = 0 := Fin.le_zero_iff.mp hs
      subst hs0; rfl)
  unfold FiniteProbSpace.expect probS2b ind
  simp_rw [hconst]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, Fin.sum_univ_five, procS2b, gridS2b]
  by_cases h : A (Sum.inr 0)
  · simp [h]; norm_num
  · simp [h]

private lemma procS2b_martingale_step1 (A : OmegaS2b → Prop)
    (hA : (FiniteFiltration.natural procS2b).IsMeasurableEvent 1 A) :
    probS2b.expect (fun ω => ind A ω * (procS2b 2 ω - procS2b 1 ω)) = 0 := by
  -- Any `F_1`-measurable event depends only on `X_1 ∈ {g_0, g_1, g_2}`.
  have hrel1 : ∀ ω₁ ω₂ : OmegaS2b, procS2b 1 ω₁ = procS2b 1 ω₂ → (A ω₁ ↔ A ω₂) := by
    intro ω₁ ω₂ h1
    apply hA ω₁ ω₂
    intro s hs
    fin_cases s
    · rfl
    · exact h1
    · exact absurd hs (by decide)
    · exact absurd hs (by decide)
  have hg0 : ∀ ω, procS2b 1 ω = -(1 / 2) → (A ω ↔ A (Sum.inr 0)) := fun ω h => hrel1 ω (Sum.inr 0) (by simpa [procS2b, gridS2b] using h)
  have hg1 : ∀ ω, procS2b 1 ω = 1 / 6 → (A ω ↔ A (Sum.inr 1)) := fun ω h => hrel1 ω (Sum.inr 1) (by simpa [procS2b, gridS2b] using h)
  have hg2 : ∀ ω, procS2b 1 ω = 1 / 3 → (A ω ↔ A (Sum.inr 3)) := fun ω h => hrel1 ω (Sum.inr 3) (by simpa [procS2b, gridS2b] using h)
  unfold FiniteProbSpace.expect probS2b ind
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, Fin.sum_univ_five]
  -- Rewrite every `A ω` using `hg0`, `hg1`, `hg2`
  have hA00 : A (Sum.inl (0, 0)) ↔ A (Sum.inr 0) := hg0 _ rfl
  have hA01 : A (Sum.inl (0, 1)) ↔ A (Sum.inr 0) := hg0 _ rfl
  have hA02 : A (Sum.inl (0, 2)) ↔ A (Sum.inr 0) := hg0 _ rfl
  have hA10 : A (Sum.inl (1, 0)) ↔ A (Sum.inr 1) := hg1 _ rfl
  have hA11 : A (Sum.inl (1, 1)) ↔ A (Sum.inr 1) := hg1 _ rfl
  have hA12 : A (Sum.inl (1, 2)) ↔ A (Sum.inr 1) := hg1 _ rfl
  have hAr2 : A (Sum.inr 2) ↔ A (Sum.inr 1) := hg1 _ rfl
  have hA20 : A (Sum.inl (2, 0)) ↔ A (Sum.inr 3) := hg2 _ rfl
  have hA21 : A (Sum.inl (2, 1)) ↔ A (Sum.inr 3) := hg2 _ rfl
  have hA22 : A (Sum.inl (2, 2)) ↔ A (Sum.inr 3) := hg2 _ rfl
  have hAr4 : A (Sum.inr 4) ↔ A (Sum.inr 3) := hg2 _ rfl
  simp only [hA00, hA01, hA02, hA10, hA11, hA12, hAr2, hA20, hA21, hA22, hAr4, procS2b, gridS2b]
  by_cases h0 : A (Sum.inr 0) <;> by_cases h1 : A (Sum.inr 1) <;> by_cases h2 : A (Sum.inr 3) <;>
    simp [h0, h1, h2] <;> norm_num

/-- **Theorem S2b**:
The 14-path skew-symmetric process `procS2b` is bounded in `[-1, 1]`, has exact ZERO violation
on ALL deterministic times `S_det`, ALL 1-step Markov probes `S_{1-probe}`, and ALL
time-homogeneous spatial hitting times `S_hom` (`∀ B : Set ℝ`), yet:
- a space-time hitting time `τ_A ∈ S_Mark` achieves `+1/36`, and
- a 2-step memory stopping time achieves `+1/12`. -/
theorem sep_S2b_hom_and_1probe_lt_markov_and_2mem :
    (∀ t ω, |procS2b t ω| ≤ 1) ∧
    (∀ t : Fin 4, probS2b.expect (procS2b t) = 0) ∧
    (∀ (t : Fin 3) (A : Set ℝ),
      probS2b.expect (StoppingTime.stoppedValue procS2b (oneStepMarkovProbe procS2b t A)) = 0) ∧
    (∀ B : Set ℝ,
      probS2b.expect (StoppingTime.stoppedValue procS2b (spatialHittingTime procS2b B)) = 0) ∧
    (∃ A : Fin 4 → Set ℝ,
      probS2b.expect (StoppingTime.stoppedValue procS2b (spaceTimeHittingTime procS2b A)) -
        probS2b.expect (procS2b 0) = 1 / 36) ∧
    (∃ τ : StoppingTime (FiniteFiltration.natural procS2b),
      probS2b.expect (StoppingTime.stoppedValue procS2b τ) -
        probS2b.expect (procS2b 0) = 1 / 12) := by
  have hdet : ∀ t : Fin 4, probS2b.expect (procS2b t) = 0 := by
    intro t
    unfold FiniteProbSpace.expect probS2b
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    fin_cases t <;> simp only [Fin.sum_univ_three, Fin.sum_univ_five, procS2b, gridS2b, matD3] <;> norm_num
  -- Helper: by telescoping + martingale up to `t = 2`, `E[X_τ] = E[1_{τ > 2} * (X_3 - X_2)]`!
  have hstep2_only : ∀ τ : StoppingTime (FiniteFiltration.natural procS2b),
      probS2b.expect (StoppingTime.stoppedValue procS2b τ) =
        probS2b.expect (fun ω => ind (fun ω' => (2 : Fin 4) < τ.val ω') ω * (procS2b 3 ω - procS2b 2 ω)) := by
    intro τ
    have htel := expect_stoppedValue_sub_initial probS2b procS2b τ
    rw [hdet 0, sub_zero, Fin.sum_univ_three] at htel
    have h0 := procS2b_martingale_step0 _ (τ.measurable_gt 0)
    have h1 := procS2b_martingale_step1 _ (τ.measurable_gt 1)
    change probS2b.expect (StoppingTime.stoppedValue procS2b τ) =
      probS2b.expect (fun ω => ind (fun ω' => (0 : Fin 4) < τ.val ω') ω * (procS2b 1 ω - procS2b 0 ω)) +
      probS2b.expect (fun ω => ind (fun ω' => (1 : Fin 4) < τ.val ω') ω * (procS2b 2 ω - procS2b 1 ω)) +
      probS2b.expect (fun ω => ind (fun ω' => (2 : Fin 4) < τ.val ω') ω * (procS2b 3 ω - procS2b 2 ω)) at htel
    linarith
  refine ⟨?_, hdet, ?_, ?_, ?_, ?_⟩
  · -- Boundedness in `[-1, 1]`
    intro t ω
    rcases ω with ⟨i, j⟩ | k
    · fin_cases t <;> fin_cases i <;> fin_cases j <;> simp [procS2b, gridS2b, matD3] <;> norm_num
    · fin_cases t <;> fin_cases k <;> simp [procS2b, gridS2b] <;> norm_num
  · -- Exact `0` on all 1-step Markov probes `S_{1-probe}`
    intro t A
    have hsub := expect_oneStepProbe_sub probS2b (FiniteFiltration.natural procS2b) procS2b t
      (fun ω => procS2b t.castSucc ω ∈ A) (fun ω₁ ω₂ hrel => by dsimp only; rw [hrel t.castSucc le_rfl])
    have hinc0 : probS2b.expect (fun ω => ind (fun ω' => procS2b t.castSucc ω' ∈ A) ω *
        (procS2b t.succ ω - procS2b t.castSucc ω)) = 0 := by
      fin_cases t
      · exact procS2b_martingale_step0 _ (fun ω₁ ω₂ hrel => by
          change procS2b 0 ω₁ ∈ A ↔ procS2b 0 ω₂ ∈ A; rw [hrel 0 le_rfl])
      · exact procS2b_martingale_step1 _ (fun ω₁ ω₂ hrel => by
          change procS2b 1 ω₁ ∈ A ↔ procS2b 1 ω₂ ∈ A; rw [hrel 1 le_rfl])
      · change probS2b.expect (fun ω => ind (fun ω' => procS2b 2 ω' ∈ A) ω *
            (procS2b 3 ω - procS2b 2 ω)) = 0
        unfold FiniteProbSpace.expect probS2b ind
        rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
        simp only [Fin.sum_univ_three, Fin.sum_univ_five, procS2b, gridS2b, matD3]
        by_cases h0 : (-(1 / 2) : ℝ) ∈ A <;> by_cases h1 : (1 / 6 : ℝ) ∈ A <;> by_cases h2 : (1 / 3 : ℝ) ∈ A <;>
          simp only [h0, h1, h2, ↓reduceIte] <;> ring
    change probS2b.expect (StoppingTime.stoppedValue procS2b (oneStepProbe _ _ _ _)) = 0
    linarith [hdet t.castSucc]
  · -- Exact `0` on ALL spatial hitting times `S_hom` (`∀ B : Set ℝ`)!
    intro B
    rw [hstep2_only (spatialHittingTime procS2b B)]
    have hgt2 : ∀ i j : Fin 3,
        ((2 : Fin 4) < (spatialHittingTime procS2b B).val (Sum.inl (i, j))) ↔
          (0 : ℝ) ∉ B ∧ gridS2b i ∉ B ∧ gridS2b j ∉ B := by
      intro i j
      unfold spatialHittingTime
      rw [← not_le, spaceTimeHittingTime_val_le_iff]
      constructor
      · intro hnot
        refine ⟨?_, ?_, ?_⟩
        · intro h0; exact hnot ⟨0, by decide, Or.inl (by simpa [procS2b] using h0)⟩
        · intro hi; exact hnot ⟨1, by decide, Or.inl (by simpa [procS2b] using hi)⟩
        · intro hj; exact hnot ⟨2, by decide, Or.inl (by simpa [procS2b] using hj)⟩
      · rintro ⟨h0, hi, hj⟩ ⟨s, hsle, hs⟩
        fin_cases s
        · rcases hs with h | h; exact h0 (by simpa [procS2b] using h); exact absurd h (by decide)
        · rcases hs with h | h; exact hi (by simpa [procS2b] using h); exact absurd h (by decide)
        · rcases hs with h | h; exact hj (by simpa [procS2b] using h); exact absurd h (by decide)
        · exact absurd hsle (by decide)
    unfold FiniteProbSpace.expect probS2b ind
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [hgt2, Fin.sum_univ_three, Fin.sum_univ_five, procS2b, gridS2b, matD3]
    by_cases h0 : (0 : ℝ) ∉ B <;> by_cases hg0 : (-(1 / 2) : ℝ) ∉ B <;>
      by_cases hg1 : (1 / 6 : ℝ) ∉ B <;> by_cases hg2 : (1 / 3 : ℝ) ∉ B <;>
      simp only [h0, hg0, hg1, hg2, and_self, and_false, false_and, ↓reduceIte] <;>
      ring
  · -- Explicit `S_Mark` witness achieving `1/36`: `A 0 = ∅, A 1 = {1/6, 1/3}, A 2 = {-1/2, 1/3}, A 3 = ∅`
    let A : Fin 4 → Set ℝ
      | 0 => ∅
      | 1 => {1 / 6, 1 / 3}
      | 2 => {-(1 / 2), 1 / 3}
      | 3 => ∅
    refine ⟨A, ?_⟩
    rw [hdet 0, sub_zero, hstep2_only (spaceTimeHittingTime procS2b A)]
    have hgt2 : ∀ i j : Fin 3,
        ((2 : Fin 4) < (spaceTimeHittingTime procS2b A).val (Sum.inl (i, j))) ↔ (i = 0 ∧ j = 1) := by
      intro i j
      rw [← not_le, spaceTimeHittingTime_val_le_iff]
      constructor
      · intro hnot
        have hi0 : i = 0 := by
          fin_cases i
          · rfl
          · exfalso; apply hnot; refine ⟨1, by decide, Or.inl ?_⟩; simp [procS2b, gridS2b, A]
          · exfalso; apply hnot; refine ⟨1, by decide, Or.inl ?_⟩; simp [procS2b, gridS2b, A]
        have hj1 : j = 1 := by
          fin_cases j
          · exfalso; apply hnot; refine ⟨2, by decide, Or.inl ?_⟩; simp [procS2b, gridS2b, A]
          · rfl
          · exfalso; apply hnot; refine ⟨2, by decide, Or.inl ?_⟩; simp [procS2b, gridS2b, A]
        exact ⟨hi0, hj1⟩
      · rintro ⟨rfl, rfl⟩ ⟨s, hsle, hs⟩
        fin_cases s
        · rcases hs with h | h
          · simp [procS2b, A] at h
          · exact absurd h (by decide)
        · rcases hs with h | h
          · simp [procS2b, gridS2b, A] at h; norm_num at h
          · exact absurd h (by decide)
        · rcases hs with h | h
          · simp [procS2b, gridS2b, A] at h; norm_num at h
          · exact absurd h (by decide)
        · exact absurd hsle (by decide)
    unfold FiniteProbSpace.expect probS2b ind
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [hgt2, Fin.sum_univ_three, Fin.sum_univ_five, procS2b, gridS2b, matD3]
    norm_num
  · -- Explicit 2-step memory stopping time achieving `1/12`: continue at `t = 2` iff `D_3(i, j) = 1`
    let E2 : OmegaS2b → Prop := fun ω =>
      (procS2b 1 ω = -(1 / 2) ∧ procS2b 2 ω = 1 / 6) ∨
      (procS2b 1 ω = 1 / 6 ∧ procS2b 2 ω = 1 / 3) ∨
      (procS2b 1 ω = 1 / 3 ∧ procS2b 2 ω = -(1 / 2))
    have hE2 : (FiniteFiltration.natural procS2b).IsMeasurableEvent (2 : Fin 4) E2 := by
      intro ω₁ ω₂ hrel
      dsimp only [E2]
      rw [hrel 1 (by decide), hrel 2 le_rfl]
    let τ2 := oneStepProbe (FiniteFiltration.natural procS2b) (2 : Fin 3) E2 hE2
    refine ⟨τ2, ?_⟩
    rw [hdet 0, sub_zero]
    have hsub : probS2b.expect (StoppingTime.stoppedValue procS2b τ2) - probS2b.expect (procS2b 2) =
        probS2b.expect (fun ω => ind E2 ω * (procS2b 3 ω - procS2b 2 ω)) :=
      expect_oneStepProbe_sub probS2b (FiniteFiltration.natural procS2b) procS2b (2 : Fin 3) E2 hE2
    have ht2 := hdet 2
    have hval : probS2b.expect (StoppingTime.stoppedValue procS2b τ2) =
        probS2b.expect (fun ω => ind E2 ω * (procS2b 3 ω - procS2b 2 ω)) := by
      linarith
    rw [hval]
    unfold FiniteProbSpace.expect probS2b ind E2
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, Fin.sum_univ_five, procS2b, gridS2b, matD3]
    norm_num

end TheoremS2b

section TheoremS2c

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- **Theorem S2c (Exact Zero-Error Collapse of Space-Time Hitting Times `S_Mark`)**:
On any finite probability space, a process `X` is a true martingale in its natural filtration
IF AND ONLY IF `E[X_{τ_A}] = E[X_0]` for EVERY time-inhomogeneous space-time hitting time
`τ_A = inf { t : X_t ∈ A_t } ∧ n` (`A : Fin (n + 1) → Set ℝ`)! -/
theorem sep_S2c_markov_exact_collapse (P : FiniteProbSpace Ω) (X : Fin (n + 1) → Ω → ℝ) :
    IsMartingale P (FiniteFiltration.natural X) X ↔
      ∀ A : Fin (n + 1) → Set ℝ,
        P.expect (StoppingTime.stoppedValue X (spaceTimeHittingTime X A)) = P.expect (X 0) := by
  let F := FiniteFiltration.natural X
  constructor
  · intro hM A
    exact optional_stopping_martingale P hM (spaceTimeHittingTime X A)
  · intro hmark
    -- Prove by strong induction on `t : ℕ` (with `t < n`) that for all `F_t`-measurable `E`,
    -- `E[1_E * (X_{t+1} - X_t)] = 0`.
    have hind : ∀ (m : ℕ) (hm : m < n) (A : Ω → Prop),
        F.IsMeasurableEvent ⟨m, by omega⟩ A →
        P.expect (fun ω => ind A ω * (X ⟨m + 1, by omega⟩ ω - X ⟨m, by omega⟩ ω)) = 0 := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
        intro hm E hE
        -- First prove vanishing on every atom `F.rel ⟨m, _⟩ ω₀ ·` via a space-time cylinder hitting time!
        have hatom : ∀ ω₀ : Ω,
            P.expect (fun ω => ind (fun ω' => F.rel ⟨m, by omega⟩ ω₀ ω') ω *
              (X ⟨m + 1, by omega⟩ ω - X ⟨m, by omega⟩ ω)) = 0 := by
          intro ω₀
          let A : Fin (n + 1) → Set ℝ := fun r =>
            if r.val ≤ m then {X r ω₀}ᶜ else Set.univ
          let τ := spaceTimeHittingTime X A
          have htel := expect_stoppedValue_sub_initial P X τ
          rw [hmark A, sub_self] at htel
          -- Split the sum `∑ s : Fin n` at `s₀ = ⟨m, hm⟩`:
          -- * for `s < m`: vanishes by strong induction hypothesis `ih`!
          -- * for `s > m`: `{τ > s}` is EMPTY because `A ⟨m+1, _⟩ = Set.univ`!
          -- * for `s = m`: `{τ > m} ↔ F.rel ⟨m, _⟩ ω₀ ω`!
          let s₀ : Fin n := ⟨m, hm⟩
          have hgt_m : ∀ ω, (s₀.castSucc < τ.val ω) ↔ F.rel ⟨m, by omega⟩ ω₀ ω := by
            intro ω
            rw [← not_le, spaceTimeHittingTime_val_le_iff]
            constructor
            · intro hnot r hr
              by_contra hne
              apply hnot
              refine ⟨r, hr, Or.inl ?_⟩
              have hrval : r.val ≤ m := hr
              simp only [A, hrval, ↓reduceIte, Set.mem_compl_iff, Set.mem_singleton_iff]
              exact Ne.symm hne
            · rintro hrel ⟨r, hrle, hr⟩
              have hrval : r.val ≤ m := hrle
              rcases hr with hin | hlast
              · simp only [A, hrval, ↓reduceIte, Set.mem_compl_iff, Set.mem_singleton_iff] at hin
                exact hin (hrel r hrle).symm
              · have : r.val = n := congrArg Fin.val hlast
                omega
          have hgt_hi : ∀ (s : Fin n), m < s.val → ∀ ω, ¬ (s.castSucc < τ.val ω) := by
            intro s hs ω hlt
            have hle : τ.val ω ≤ ⟨m + 1, by omega⟩ := by
              rw [spaceTimeHittingTime_val_le_iff]
              refine ⟨⟨m + 1, by omega⟩, le_rfl, Or.inl ?_⟩
              have hnotle : ¬ (m + 1 ≤ m) := by omega
              simp [A, hnotle]
            have h1 : s.val < (τ.val ω).val := hlt
            have h2 : (τ.val ω).val ≤ m + 1 := hle
            omega
          have hrest : ∀ s ∈ Finset.univ.erase s₀,
              P.expect (fun ω => ind (fun ω' => s.castSucc < τ.val ω') ω * (X s.succ ω - X s.castSucc ω)) = 0 := by
            intro s hs
            have hne : s.val ≠ m := fun heq => (Finset.mem_erase.mp hs).1 (Fin.ext heq)
            by_cases hlt : s.val < m
            · exact ih s.val hlt s.isLt (fun ω' => s.castSucc < τ.val ω') (τ.measurable_gt s.castSucc)
            · have hgt : m < s.val := by omega
              have h0 : (fun ω => ind (fun ω' => s.castSucc < τ.val ω') ω * (X s.succ ω - X s.castSucc ω)) =
                  fun _ => 0 := by
                funext ω
                have hn := hgt_hi s hgt ω
                simp [ind, hn]
              rw [h0, P.expect_zero]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀), Finset.sum_eq_zero hrest, add_zero] at htel
          have hcongr :
              P.expect (fun ω => ind (fun ω' => F.rel ⟨m, by omega⟩ ω₀ ω') ω *
                (X ⟨m + 1, by omega⟩ ω - X ⟨m, by omega⟩ ω)) =
              P.expect (fun ω => ind (fun ω' => s₀.castSucc < τ.val ω') ω *
                (X s₀.succ ω - X s₀.castSucc ω)) := by
            congr 1; funext ω
            rw [ind_congr (fun ω' => (hgt_m ω').symm)]
            rfl
          rw [hcongr]
          exact htel.symm
        -- Now deduce `E[1_E * Δ_m] = 0` from vanishing on every atom via `condExp`!
        have hcond0 : ∀ ω : Ω, P.prob ω ≠ 0 →
            condExp P F ⟨m, by omega⟩ (fun ω' => X ⟨m + 1, by omega⟩ ω' - X ⟨m, by omega⟩ ω') ω = 0 := by
          intro ω hp
          unfold condExp
          have hnum : ∑ ω' ∈ F.atom ⟨m, by omega⟩ ω,
              P.prob ω' * (X ⟨m + 1, by omega⟩ ω' - X ⟨m, by omega⟩ ω') = 0 := by
            rw [← expect_atom_ind_mul]
            exact hatom ω
          rw [hnum, zero_div]
        rw [← expect_mul_condExp P F (F.isMeasurableEvent_ind hE)]
        have hzero : ∀ ω, P.prob ω ≠ 0 →
            ind E ω * condExp P F ⟨m, by omega⟩ (fun ω' => X ⟨m + 1, by omega⟩ ω' - X ⟨m, by omega⟩ ω') ω = 0 := by
          intro ω hp
          rw [hcond0 ω hp, mul_zero]
        rw [P.expect_congr_ae hzero, P.expect_zero]
    refine ⟨FiniteFiltration.isAdapted_natural X, fun t A hA => ?_⟩
    exact hind t.val t.isLt A hA

end TheoremS2c

section Theorem4Tightness

/-- Degenerate (point-mass) probability space on `Unit` (trivial `F_0`). -/
noncomputable def pointMassSpace : FiniteProbSpace Unit where
  prob := fun _ => 1
  prob_nonneg := fun _ => by norm_num
  prob_sum := by simp

/-- Trivial filtration on `Unit`. -/
def trivialUnitFiltration (n : ℕ) : FiniteFiltration Unit n where
  rel _ _ _ := True
  refl _ _ := trivial
  symm _ _ _ _ := trivial
  trans _ _ _ _ _ _ := trivial
  refines _ _ _ _ := trivial

/-- Deterministic alternating process `X_0 = 0`, `X_t = (-1)^(t-1)` for `1 ≤ t ≤ n`. -/
def detAltProcess (n : ℕ) (t : Fin (n + 1)) (_ : Unit) : ℝ :=
  if t.val = 0 then 0 else (-1 : ℝ) ^ (t.val - 1)

/-- **Theorem 4 (Part 2 — Exact Tightness of `(2n - 1)` for Trivial `F_0`)**:
For every `n ≥ 1`, `detAltProcess n` has trivial `F_0`, satisfies `|E[X_τ] - E[X_0]| ≤ 1` for
every stopping time `τ`, yet attains `totalPredictableDrift = 2 * n - 1`! -/
theorem sep_thm4_trivial_F0_tight (n : ℕ) (hn : 1 ≤ n) :
    (∀ τ : StoppingTime (trivialUnitFiltration n),
      |pointMassSpace.expect (StoppingTime.stoppedValue (detAltProcess n) τ) -
        pointMassSpace.expect (detAltProcess n 0)| ≤ 1) ∧
    totalPredictableDrift pointMassSpace (trivialUnitFiltration n) (detAltProcess n) =
      2 * (n : ℝ) - 1 := by
  have hX0 : pointMassSpace.expect (detAltProcess n 0) = 0 := by
    simp [FiniteProbSpace.expect, pointMassSpace, detAltProcess]
  constructor
  · intro τ
    rw [hX0, sub_zero]
    simp only [FiniteProbSpace.expect, pointMassSpace, Finset.univ_unique, Finset.sum_singleton,
      one_mul, StoppingTime.stoppedValue, detAltProcess]
    split_ifs <;> simp
  · unfold totalPredictableDrift
    let t0 : Fin n := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0)]
    have hce : ∀ (t : Fin n) (ω : Unit),
        doobDriftStep pointMassSpace (trivialUnitFiltration n) (detAltProcess n) t ω =
          detAltProcess n t.succ ω - detAltProcess n t.castSucc ω := by
      intro t ω
      unfold doobDriftStep
      exact condExp_of_measurable_ae pointMassSpace (trivialUnitFiltration n)
        (fun _ _ _ => rfl) (by unfold pointMassSpace; norm_num)
    have ht0 : pointMassSpace.expect (fun ω =>
        |doobDriftStep pointMassSpace (trivialUnitFiltration n) (detAltProcess n) t0 ω|) = 1 := by
      simp_rw [hce]
      simp [FiniteProbSpace.expect, pointMassSpace, detAltProcess, t0]
    have hrest : ∀ t ∈ Finset.univ.erase t0,
        pointMassSpace.expect (fun ω =>
          |doobDriftStep pointMassSpace (trivialUnitFiltration n) (detAltProcess n) t ω|) = 2 := by
      intro t ht
      have hne : t.val ≠ 0 := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
      simp_rw [hce]
      simp only [FiniteProbSpace.expect, pointMassSpace, Finset.univ_unique, Finset.sum_singleton, one_mul]
      unfold detAltProcess
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.succ_ne_zero, ↓reduceIte, hne,
        Nat.add_sub_cancel]
      have hpow : (-1 : ℝ) ^ t.val = (-1 : ℝ) ^ (t.val - 1) * (-1) := by
        have h1 : t.val = (t.val - 1) + 1 := by omega
        conv_lhs => rw [h1, pow_succ]
      rw [hpow]
      have hfac : (-1 : ℝ) ^ (t.val - 1) * -1 - (-1 : ℝ) ^ (t.val - 1) =
          (-2 : ℝ) * (-1 : ℝ) ^ (t.val - 1) := by ring
      rw [hfac, abs_mul, abs_pow]
      norm_num
    rw [ht0, Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ t0), Finset.card_univ, Fintype.card_fin]
    rw [Nat.cast_sub hn, Nat.cast_one]
    ring

/-- Deterministic process `(0, -1, 0)` on horizon `n = 2`. -/
def procOneSided : Fin 3 → Unit → ℝ
  | 0, _ => 0
  | 1, _ => -1
  | 2, _ => 0

/-- **Theorem 4 (Part 3 — One-Sided Gap Unboundedness)**:
The deterministic process `(0, -1, 0)` has `E[X_τ] ≤ 0 = E[X_0]` for EVERY stopping time `τ`
(`G_one = 0`), yet `totalPredictableDrift = 2 > 0`! -/
theorem sep_thm4_one_sided_unbounded :
    (∀ τ : StoppingTime (trivialUnitFiltration 2),
      pointMassSpace.expect (StoppingTime.stoppedValue procOneSided τ) ≤
        pointMassSpace.expect (procOneSided 0)) ∧
    totalPredictableDrift pointMassSpace (trivialUnitFiltration 2) procOneSided = 2 := by
  constructor
  · intro τ
    simp only [FiniteProbSpace.expect, pointMassSpace, Finset.univ_unique, Finset.sum_singleton,
      one_mul, StoppingTime.stoppedValue]
    generalize τ.val () = k
    fin_cases k <;> simp [procOneSided]
  · unfold totalPredictableDrift
    have hce : ∀ (t : Fin 2) (ω : Unit),
        doobDriftStep pointMassSpace (trivialUnitFiltration 2) procOneSided t ω =
          procOneSided t.succ ω - procOneSided t.castSucc ω := fun t ω =>
      condExp_of_measurable_ae pointMassSpace (trivialUnitFiltration 2)
        (fun _ _ _ => rfl) (by unfold pointMassSpace; norm_num)
    simp_rw [hce]
    rw [Fin.sum_univ_two]
    simp [FiniteProbSpace.expect, pointMassSpace, procOneSided]; norm_num

end Theorem4Tightness

end PracticalMartingales
