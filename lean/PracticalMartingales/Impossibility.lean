import PracticalMartingales.NoSmallChecklist
import Mathlib.Analysis.Real.Sqrt

/-!
# Quantitative Ω(1) No-Universal-Checklist Impossibility Theorems (Theorems 2A & 2B)

This file upgrades `NoSmallChecklist.lean` from the `1 / 2^(m + 1)` nullspace gap to the
full **constant Ω(1)** impossibility theorems (Theorems 2A and 2B of `separation_theory.md` /
Theorems 7.1 and 7.2 of the paper):

1. **Canonical Binary-Tree Process (`canonicalTreeProcess`)**:
   On `Ω = Fin m → Bool` with uniform measure (`uniformBoolSpace m`), horizon `n = m + 1`,
   parameter `δ ∈ [0, 1)`, and drift `d : Ω → [-(1 - δ), 1 - δ]`:
   - `M_t(ω) = (δ / (m + 1)) * ∑_{i < t} sign(ω i)` for `t ≤ m`,
   - `X_t = M_t` for `t ≤ m`, and `X_{m+1} = M_m + d`.
   We prove:
   - `canonicalTreeProcess_bounded`: `|X_t(ω)| ≤ 1` whenever `|d ω| ≤ 1 - δ`.
   - `canonicalTreeProcess_adapted`: `X` is adapted to `bitPrefixFiltration m`.
   - `canonicalTreeProcess_natural_eq`: when `δ > 0`, the natural filtration of `X` equals
     `bitPrefixFiltration m` up to time `m`.
   - `expect_canonicalTreeProcess_stopped`: `E[X_τ] - E[X_0] = E[1_{τ = m + 1} * d]` for every
     stopping time `τ`.

2. **Theorem 2A (`polytope_no_small_checklist_exact`)**:
   Via an elementary finite-dimensional boundary-pivoting induction (reducing the number of
   strictly interior coordinates `|d ω| < R` strictly at every step whenever `#free > k`),
   for ANY `k < 2^m` stopping times `𝒞 : Fin k → StoppingTime (bitPrefixFiltration m)` (and
   in fact any `k` linear functionals / randomized stopping times!), there exists `d*` with
   `|d* ω| ≤ 1 - δ` such that `X = canonicalTreeProcess δ d*` satisfies:
   - Exact ZERO violation: `E[X_{𝒞 i}] = E[X_0] = 0` for ALL `i : Fin k`,
   - Large predictable drift: `D_1(X) ≥ (1 - δ) * (1 - k / 2^m)`,
   - Constant Ω(1) stopping gap: `∃ τ*, E[X_{τ*}] - E[X_0] ≥ ((1 - δ) / 2) * (1 - k / 2^m)`!

3. **Theorem 2B (`walsh_fourier_no_small_checklist_approx`)**:
   We formalize the Walsh–Fourier characters `χ S ω = ∏ i ∈ S, sign(ω i)`, prove the exact
   **Parseval Identity** (`walsh_parseval`), the **variance bound** `∑_{S ≠ ∅} (vhat S)^2 ≤ 1/4`,
   and the **pigeonhole/averaging bound**: for ANY `m ≥ 1`, `δ ∈ [0, 1)`, and ANY `k` stopping
   times `𝒞 : Fin k → StoppingTime (bitPrefixFiltration m)`:
   - There exists a nonempty `S* : Finset (Fin m)` such that the parity process `X^{(S*)}`
     (bounded in `[-1, 1]`) satisfies for EVERY `i : Fin k`:
     `|E[X_{𝒞 i}^{(S*)}] - E[X_0^{(S*)}]| ≤ ((1 - δ) / 2) * √(k / (2^m - 1))`,
     and in particular `≤ ε` whenever `(k : ℝ) ≤ (4 * ε^2 / (1 - δ)^2) * (2^m - 1)`;
   - Yet the explicit parity stopping time `τ*` achieves the **constant Ω(1) gap `(1 - δ) / 2`**!
-/

namespace PracticalMartingales

open scoped BigOperators
open Classical

section CanonicalBinaryTree

/-- Rademacher sign of a Boolean bit: `true ↦ +1`, `false ↦ -1`. -/
def bitSign (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma bitSign_true : bitSign true = 1 := rfl
@[simp] lemma bitSign_false : bitSign false = -1 := rfl

lemma bitSign_sq (b : Bool) : (bitSign b) ^ 2 = 1 := by
  cases b <;> norm_num [bitSign]

lemma abs_bitSign (b : Bool) : |bitSign b| = 1 := by
  cases b <;> norm_num [bitSign]

lemma bitSign_not (b : Bool) : bitSign (!b) = -bitSign b := by
  cases b <;> norm_num [bitSign]

/-- Scaled symmetric random walk `M_t(ω) = (δ / (m + 1)) * ∑_{i < t} bitSign(ω i)` on `Fin m → Bool`. -/
noncomputable def scaledWalk {m : ℕ} (δ : ℝ) (t : Fin (m + 2)) (ω : Fin m → Bool) : ℝ :=
  (δ / ((m + 1 : ℕ) : ℝ)) * ∑ i : Fin m, if i.val < t.val then bitSign (ω i) else 0

/-- Canonical binary-tree process `X^{(d)}`: `X_t = M_t` for `t ≤ m`, and `X_{m+1} = M_m + d`. -/
noncomputable def canonicalTreeProcess {m : ℕ} (δ : ℝ) (d : (Fin m → Bool) → ℝ)
    (t : Fin (m + 2)) (ω : Fin m → Bool) : ℝ :=
  if t = Fin.last (m + 1) then scaledWalk δ (Fin.last m).castSucc ω + d ω else scaledWalk δ t ω

lemma scaledWalk_zero {m : ℕ} (δ : ℝ) (ω : Fin m → Bool) : scaledWalk δ 0 ω = 0 := by
  unfold scaledWalk
  simp

lemma canonicalTreeProcess_zero {m : ℕ} (δ : ℝ) (d : (Fin m → Bool) → ℝ) (ω : Fin m → Bool) :
    canonicalTreeProcess δ d 0 ω = 0 := by
  unfold canonicalTreeProcess
  have hne : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by
    intro h; have hv := congrArg Fin.val h; simp at hv
  simp [hne, scaledWalk_zero]

lemma abs_scaledWalk_le {m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (t : Fin (m + 2)) (ω : Fin m → Bool) :
    |scaledWalk δ t ω| ≤ δ := by
  unfold scaledWalk
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  rw [abs_mul, abs_of_nonneg (div_nonneg hδ (le_of_lt hm_pos))]
  have hsum : |∑ i : Fin m, if i.val < t.val then bitSign (ω i) else 0| ≤ (m : ℝ) := by
    calc
      |∑ i : Fin m, if i.val < t.val then bitSign (ω i) else 0|
          ≤ ∑ i : Fin m, |if i.val < t.val then bitSign (ω i) else 0| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin m, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            split_ifs
            · rw [abs_bitSign]
            · norm_num
      _ = (m : ℝ) := by simp
  have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
  calc
    δ / ((m + 1 : ℕ) : ℝ) * |∑ i : Fin m, if i.val < t.val then bitSign (ω i) else 0|
        ≤ δ / ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
          exact mul_le_mul_of_nonneg_left (le_trans hsum hle) (div_nonneg hδ (le_of_lt hm_pos))
    _ = δ := div_mul_cancel₀ δ (ne_of_gt hm_pos)

/-- Boundedness of `canonicalTreeProcess δ d` in `[-1, 1]` whenever `|d ω| ≤ 1 - δ`. -/
theorem canonicalTreeProcess_bounded {m : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {d : (Fin m → Bool) → ℝ} (hd : ∀ ω, |d ω| ≤ 1 - δ) (t : Fin (m + 2)) (ω : Fin m → Bool) :
    |canonicalTreeProcess δ d t ω| ≤ 1 := by
  unfold canonicalTreeProcess
  split_ifs
  · calc
      |scaledWalk δ (Fin.last m).castSucc ω + d ω|
          ≤ |scaledWalk δ (Fin.last m).castSucc ω| + |d ω| := abs_add_le _ _
      _ ≤ δ + (1 - δ) := add_le_add (abs_scaledWalk_le hδ0 _ ω) (hd ω)
      _ = 1 := by ring
  · exact le_trans (abs_scaledWalk_le hδ0 t ω) hδ1

lemma scaledWalk_adapted {m : ℕ} (δ : ℝ) :
    (bitPrefixFiltration m).IsAdapted (scaledWalk δ) := by
  intro t ω₁ ω₂ hrel
  unfold scaledWalk
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rw [hrel i hi]
  · rfl

/-- Adaptedness of `canonicalTreeProcess δ d` to `bitPrefixFiltration m`. -/
theorem canonicalTreeProcess_adapted {m : ℕ} (δ : ℝ) (d : (Fin m → Bool) → ℝ) :
    (bitPrefixFiltration m).IsAdapted (canonicalTreeProcess δ d) := by
  intro t ω₁ ω₂ hrel
  unfold canonicalTreeProcess
  split_ifs with ht
  · subst ht
    have heq : ω₁ = ω₂ := by
      funext i
      exact hrel i (by change i.val < m + 1; omega)
    rw [heq]
  · exact scaledWalk_adapted δ t ω₁ ω₂ hrel

/-- Increment of `scaledWalk` at step `t < m`: `(δ / (m + 1)) * bitSign (ω t)`. -/
lemma scaledWalk_step {m : ℕ} (δ : ℝ) (t : Fin (m + 1)) (ht : t.val < m) (ω : Fin m → Bool) :
    scaledWalk δ t.succ ω - scaledWalk δ t.castSucc ω =
      (δ / ((m + 1 : ℕ) : ℝ)) * bitSign (ω ⟨t.val, ht⟩) := by
  unfold scaledWalk
  rw [← mul_sub]
  congr 1
  let i₀ : Fin m := ⟨t.val, ht⟩
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]
  rw [← Finset.sum_erase_add (s := Finset.univ)
    (f := fun i : Fin m => if i.val < t.castSucc.val then bitSign (ω i) else 0)
    (a := i₀) (Finset.mem_univ i₀)]
  have h1 : i₀.val < t.succ.val := by simp [i₀]
  have h2 : ¬ (i₀.val < t.castSucc.val) := by simp [i₀]
  simp only [h1, h2, ↓reduceIte, add_zero]
  have hcongr :
      (∑ i ∈ Finset.univ.erase i₀, if i.val < t.succ.val then bitSign (ω i) else 0) =
      (∑ i ∈ Finset.univ.erase i₀, if i.val < t.castSucc.val then bitSign (ω i) else 0) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i.val ≠ t.val := fun heq => (Finset.mem_erase.mp hi).1 (Fin.ext heq)
    have hiff : (i.val < t.succ.val) ↔ (i.val < t.castSucc.val) := by
      simp only [Fin.val_succ, Fin.val_castSucc]; omega
    exact if_congr hiff rfl rfl
  rw [hcongr]; ring

/-- When `δ > 0`, the natural filtration of `canonicalTreeProcess δ d` coincides with
`bitPrefixFiltration m` at every time `t ≤ m` (independent of `d`!). -/
theorem canonicalTreeProcess_natural_rel_eq {m : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (d : (Fin m → Bool) → ℝ) (t : Fin (m + 2)) (ω₁ ω₂ : Fin m → Bool) :
    (FiniteFiltration.natural (canonicalTreeProcess δ d)).rel t ω₁ ω₂ ↔
      (bitPrefixFiltration m).rel t ω₁ ω₂ := by
  constructor
  · intro hnat i hi
    have his : i.val + 1 ≤ t.val := by omega
    let s₁ : Fin (m + 1) := ⟨i.val, by omega⟩
    have hle1 : s₁.castSucc ≤ t := by change i.val ≤ t.val; omega
    have hle2 : s₁.succ ≤ t := by change i.val + 1 ≤ t.val; omega
    have heq1 := hnat s₁.castSucc hle1
    have heq2 := hnat s₁.succ hle2
    have hne1 : s₁.castSucc ≠ Fin.last (m + 1) := by
      intro h; have hv := congrArg Fin.val h; simp [s₁] at hv; omega
    have hne2 : s₁.succ ≠ Fin.last (m + 1) := by
      intro h; have hv := congrArg Fin.val h; simp [s₁] at hv; omega
    unfold canonicalTreeProcess at heq1 heq2
    simp only [hne1, hne2, ↓reduceIte] at heq1 heq2
    have hdiff : scaledWalk δ s₁.succ ω₁ - scaledWalk δ s₁.castSucc ω₁ =
        scaledWalk δ s₁.succ ω₂ - scaledWalk δ s₁.castSucc ω₂ := by linarith
    rw [scaledWalk_step δ s₁ i.isLt ω₁, scaledWalk_step δ s₁ i.isLt ω₂] at hdiff
    have hc_pos : (0 : ℝ) < δ / ((m + 1 : ℕ) : ℝ) := by positivity
    have hsign : bitSign (ω₁ i) = bitSign (ω₂ i) := mul_left_cancel₀ (ne_of_gt hc_pos) hdiff
    cases h1 : ω₁ i <;> cases h2 : ω₂ i <;> simp [h1, h2, bitSign] at hsign ⊢ <;> norm_num at hsign
  · intro hbit s hs
    exact canonicalTreeProcess_adapted δ d s ω₁ ω₂ ((bitPrefixFiltration m).refines hs hbit)

/-- Helper: flipping bit `i₀` is an involution on `Fin m → Bool`. -/
def flipBit {m : ℕ} (i₀ : Fin m) (ω : Fin m → Bool) : Fin m → Bool :=
  Function.update ω i₀ (!ω i₀)

lemma flipBit_involutive {m : ℕ} (i₀ : Fin m) : Function.Involutive (flipBit i₀) := by
  intro ω
  funext i
  unfold flipBit
  by_cases h : i = i₀
  · subst h; simp
  · simp [h]

/-- For every `t < m`, the random walk step `X_{t+1} - X_t` has zero conditional expectation
given `F_t`, so `(X_0, ..., X_m)` is an exact martingale! -/
lemma canonicalTreeProcess_martingale_before_last {m : ℕ} (δ : ℝ) (d : (Fin m → Bool) → ℝ)
    (t : Fin (m + 1)) (ht : t.val < m) (A : (Fin m → Bool) → Prop)
    (hA : (bitPrefixFiltration m).IsMeasurableEvent t.castSucc A) :
    (uniformBoolSpace m).expect (fun ω =>
      ind A ω * (canonicalTreeProcess δ d t.succ ω - canonicalTreeProcess δ d t.castSucc ω)) = 0 := by
  let i₀ : Fin m := ⟨t.val, ht⟩
  have hne1 : t.castSucc ≠ Fin.last (m + 1) := by
    intro h; have hv := congrArg Fin.val h; simp at hv; omega
  have hne2 : t.succ ≠ Fin.last (m + 1) := by
    intro h; have hv := congrArg Fin.val h; simp at hv; omega
  have hinc : ∀ ω, canonicalTreeProcess δ d t.succ ω - canonicalTreeProcess δ d t.castSucc ω =
      (δ / ((m + 1 : ℕ) : ℝ)) * bitSign (ω i₀) := by
    intro ω
    unfold canonicalTreeProcess
    simp only [hne1, hne2, ↓reduceIte]
    exact scaledWalk_step δ t ht ω
  have hA_flip : ∀ ω, ind A (flipBit i₀ ω) = ind A ω := by
    intro ω
    have hrel : (bitPrefixFiltration m).rel t.castSucc (flipBit i₀ ω) ω := by
      intro i hi
      have hne : i ≠ i₀ := by intro h; subst h; simp [i₀] at hi
      simp [flipBit, hne]
    exact (bitPrefixFiltration m).isMeasurableEvent_ind hA _ _ hrel
  have hneg : ∀ ω,
      ind A (flipBit i₀ ω) * (canonicalTreeProcess δ d t.succ (flipBit i₀ ω) -
        canonicalTreeProcess δ d t.castSucc (flipBit i₀ ω)) =
      -(ind A ω * (canonicalTreeProcess δ d t.succ ω - canonicalTreeProcess δ d t.castSucc ω)) := by
    intro ω
    rw [hA_flip ω, hinc (flipBit i₀ ω), hinc ω]
    have hbit : flipBit i₀ ω i₀ = !(ω i₀) := by simp [flipBit]
    rw [hbit, bitSign_not]
    ring
  unfold FiniteProbSpace.expect uniformBoolSpace
  have hbij : ∑ ω : Fin m → Bool, (1 / (2 ^ m : ℝ)) *
      (ind A (flipBit i₀ ω) * (canonicalTreeProcess δ d t.succ (flipBit i₀ ω) -
        canonicalTreeProcess δ d t.castSucc (flipBit i₀ ω))) =
      ∑ ω : Fin m → Bool, (1 / (2 ^ m : ℝ)) *
      (ind A ω * (canonicalTreeProcess δ d t.succ ω - canonicalTreeProcess δ d t.castSucc ω)) := by
    refine Fintype.sum_equiv (Equiv.ofBijective (flipBit i₀) (flipBit_involutive i₀).bijective) _ _ ?_
    intro ω; rfl
  simp_rw [hneg, mul_neg, Finset.sum_neg_distrib] at hbij
  linarith

/-- **Exact Linear Functional Identity for `canonicalTreeProcess`**:
For EVERY stopping time `τ : StoppingTime (bitPrefixFiltration m)`:
`E[X_τ^{(d)}] - E[X_0^{(d)}] = E[1_{τ = m + 1} * d]`. -/
theorem expect_canonicalTreeProcess_stopped {m : ℕ} (δ : ℝ) (d : (Fin m → Bool) → ℝ)
    (τ : StoppingTime (bitPrefixFiltration m)) :
    (uniformBoolSpace m).expect (StoppingTime.stoppedValue (canonicalTreeProcess δ d) τ) -
      (uniformBoolSpace m).expect (canonicalTreeProcess δ d 0) =
    (uniformBoolSpace m).expect (fun ω => ind (fun ω' => τ.val ω' = Fin.last (m + 1)) ω * d ω) := by
  rw [expect_stoppedValue_sub_initial (uniformBoolSpace m) (canonicalTreeProcess δ d) τ]
  let tlast : Fin (m + 1) := Fin.last m
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ tlast)]
  have hrest : ∑ t ∈ Finset.univ.erase tlast,
      (uniformBoolSpace m).expect (fun ω =>
        ind (fun ω' => t.castSucc < τ.val ω') ω *
          (canonicalTreeProcess δ d t.succ ω - canonicalTreeProcess δ d t.castSucc ω)) = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    have hlt : t.val < m := by
      have hne : t.val ≠ m := fun heq => (Finset.mem_erase.mp ht).1 (Fin.ext heq)
      omega
    exact canonicalTreeProcess_martingale_before_last δ d t hlt _ (τ.measurable_gt t.castSucc)
  rw [hrest, add_zero]
  congr 1; funext ω
  have hiff : ∀ ω' : Fin m → Bool, (tlast.castSucc < τ.val ω') ↔ τ.val ω' = Fin.last (m + 1) := by
    intro ω'
    constructor
    · intro hlt
      apply Fin.ext
      have h1 : m < (τ.val ω').val := hlt
      have h2 : (τ.val ω').val < m + 2 := (τ.val ω').isLt
      simp only [Fin.val_last]; omega
    · intro heq
      rw [heq]; change m < m + 1; omega
  rw [ind_congr hiff]
  have hlast_inc : canonicalTreeProcess δ d tlast.succ ω - canonicalTreeProcess δ d tlast.castSucc ω = d ω := by
    unfold canonicalTreeProcess
    have h1 : tlast.succ = Fin.last (m + 1) := Fin.ext rfl
    have h2 : tlast.castSucc ≠ Fin.last (m + 1) := by
      intro h; have hv := congrArg Fin.val h; simp [tlast] at hv
    simp only [h1, h2, ↓reduceIte]
    ring
  rw [hlast_inc]

/-- Total predictable `L^1` drift of `canonicalTreeProcess δ d` equals `E[|d|]`. -/
theorem totalPredictableDrift_canonicalTreeProcess {m : ℕ} (δ : ℝ) (d : (Fin m → Bool) → ℝ) :
    totalPredictableDrift (uniformBoolSpace m) (bitPrefixFiltration m) (canonicalTreeProcess δ d) =
      (uniformBoolSpace m).expect (fun ω => |d ω|) := by
  unfold totalPredictableDrift
  let tlast : Fin (m + 1) := Fin.last m
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ tlast)]
  have hrest : ∑ t ∈ Finset.univ.erase tlast,
      (uniformBoolSpace m).expect (fun ω =>
        |doobDriftStep (uniformBoolSpace m) (bitPrefixFiltration m) (canonicalTreeProcess δ d) t ω|) = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    have hlt : t.val < m := by
      have hne : t.val ≠ m := fun heq => (Finset.mem_erase.mp ht).1 (Fin.ext heq)
      omega
    have hzero : ∀ ω, doobDriftStep (uniformBoolSpace m) (bitPrefixFiltration m)
        (canonicalTreeProcess δ d) t ω = 0 := by
      intro ω
      unfold doobDriftStep condExp
      have hnum : ∑ ω' ∈ (bitPrefixFiltration m).atom t.castSucc ω,
          (uniformBoolSpace m).prob ω' *
            (canonicalTreeProcess δ d t.succ ω' - canonicalTreeProcess δ d t.castSucc ω') = 0 := by
        rw [← expect_atom_ind_mul]
        exact canonicalTreeProcess_martingale_before_last δ d t hlt _
          (isMeasurableEvent_rel (bitPrefixFiltration m) t.castSucc ω)
      rw [hnum, zero_div]
    simp_rw [hzero, abs_zero]
    exact (uniformBoolSpace m).expect_zero
  rw [hrest, add_zero]
  congr 1; funext ω
  have hlast_step : doobDriftStep (uniformBoolSpace m) (bitPrefixFiltration m)
      (canonicalTreeProcess δ d) tlast ω = d ω := by
    unfold doobDriftStep
    have hmeas : (bitPrefixFiltration m).IsMeasurable tlast.castSucc
        (fun ω' => canonicalTreeProcess δ d tlast.succ ω' - canonicalTreeProcess δ d tlast.castSucc ω') := by
      intro ω₁ ω₂ hrel
      have heq : ω₁ = ω₂ := funext fun i => hrel i (by change i.val < m; exact i.isLt)
      rw [heq]
    have hp : (uniformBoolSpace m).prob ω ≠ 0 := by unfold uniformBoolSpace; positivity
    rw [condExp_of_measurable_ae (uniformBoolSpace m) (bitPrefixFiltration m) hmeas hp]
    unfold canonicalTreeProcess
    have h1 : tlast.succ = Fin.last (m + 1) := Fin.ext rfl
    have h2 : tlast.castSucc ≠ Fin.last (m + 1) := by
      intro h; have hv := congrArg Fin.val h; simp [tlast] at hv
    simp only [h1, h2, ↓reduceIte]
    ring
  rw [hlast_step]

end CanonicalBinaryTree

section PolytopeExtremePointTheorem2A

/-- **Elementary Boundary-Pivoting Lemma (Pure Linear Algebra)**:
For any finite set `Ω`, linear map `L : (Ω → ℝ) →ₗ[ℝ] (Fin k → ℝ)`, radius `R > 0`, and
feasible point `d` with `L d = 0` and `∀ ω, |d ω| ≤ R`, there exists a vertex-like point
`d*` with `L d* = 0`, `∀ ω, |d* ω| ≤ R`, and **at most `k` strictly interior coordinates**
(`(Finset.univ.filter (fun ω => |d* ω| < R)).card ≤ k`). -/
theorem exists_boundary_point_ker {Ω : Type*} [Fintype Ω] {k : ℕ}
    (L : (Ω → ℝ) →ₗ[ℝ] (Fin k → ℝ)) {R : ℝ} (hR : 0 < R) :
    ∃ d : Ω → ℝ,
      L d = 0 ∧
      (∀ ω, |d ω| ≤ R) ∧
      (Finset.univ.filter (fun ω => |d ω| < R)).card ≤ k := by
  -- Prove by strong induction on `c = (Finset.univ.filter (fun ω => |d ω| < R)).card`.
  have hstep : ∀ c : ℕ, ∀ d : Ω → ℝ,
      L d = 0 →
      (∀ ω, |d ω| ≤ R) →
      (Finset.univ.filter (fun ω => |d ω| < R)).card = c →
      ∃ d' : Ω → ℝ,
        L d' = 0 ∧
        (∀ ω, |d' ω| ≤ R) ∧
        (Finset.univ.filter (fun ω => |d' ω| < R)).card ≤ k := by
    intro c
    induction c using Nat.strongRecOn with
    | ind c ih =>
      intro d hd_ker hd_bdd hcard
      let Fset : Finset Ω := Finset.univ.filter (fun ω => |d ω| < R)
      by_cases hle : c ≤ k
      · exact ⟨d, hd_ker, hd_bdd, by rwa [hcard]⟩
      · have hFcard : Fset.card = c := hcard
        have hgt : k < Fset.card := by omega
        -- Restrict `L` to vectors supported on `Fset` via the embedding `(Fset → ℝ) →ₗ[ℝ] (Ω → ℝ)`.
        let emb : (Fset → ℝ) →ₗ[ℝ] (Ω → ℝ) :=
          { toFun := fun v ω => if h : ω ∈ Fset then v ⟨ω, h⟩ else 0
            map_add' := fun v₁ v₂ => by funext ω; by_cases h : ω ∈ Fset <;> simp [h]
            map_smul' := fun a v => by funext ω; by_cases h : ω ∈ Fset <;> simp [h] }
        let L' := L.comp emb
        have hdim_dom : Module.finrank ℝ (Fset → ℝ) = Fset.card := by
          rw [Module.finrank_pi, Fintype.card_coe]
        have hdim_cod : Module.finrank ℝ (Fin k → ℝ) = k := by
          rw [Module.finrank_pi, Fintype.card_fin]
        have hker_nontriv : ∃ v : Fset → ℝ, L' v = 0 ∧ v ≠ 0 := by
          by_contra h
          push Not at h
          have hbot : LinearMap.ker L' = ⊥ := by
            ext x
            simp only [Submodule.mem_bot, LinearMap.mem_ker]
            exact ⟨fun hx => h x hx, fun hx => by rw [hx, map_zero]⟩
          have hinj : Function.Injective L' := LinearMap.ker_eq_bot.mp hbot
          have hfin := LinearMap.finrank_le_finrank_of_injective hinj
          omega
        rcases hker_nontriv with ⟨v, hv_ker, hv_ne⟩
        let u : Ω → ℝ := emb v
        have hu_ker : L u = 0 := hv_ker
        have hu_supp : ∀ ω, ω ∉ Fset → u ω = 0 := fun ω hω => by simp [u, emb, hω]
        have hu_ne : ∃ ω ∈ Fset, u ω ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hv_ne
          funext ⟨ω, hω⟩
          have := hall ω hω
          simpa [u, emb, hω] using this
        -- Let `S` be the nonempty finset of active interior coordinates where `u ω ≠ 0`.
        let S : Finset Ω := Fset.filter (fun ω => u ω ≠ 0)
        have hS_ne : S.Nonempty := by
          rcases hu_ne with ⟨ω, hω, huω⟩
          exact ⟨ω, Finset.mem_filter.mpr ⟨hω, huω⟩⟩
        -- Step size to hit the boundary `±R` along direction `u`:
        let stepLen : Ω → ℝ := fun ω =>
          if 0 < u ω then (R - d ω) / u ω else (R + d ω) / (-u ω)
        have hstep_pos : ∀ ω ∈ S, 0 < stepLen ω := by
          intro ω hω
          have hmemF : ω ∈ Fset := (Finset.mem_filter.mp hω).1
          have hu0 : u ω ≠ 0 := (Finset.mem_filter.mp hω).2
          have hltR : |d ω| < R := (Finset.mem_filter.mp hmemF).2
          have hbounds := abs_lt.mp hltR
          unfold stepLen
          split_ifs with hpos
          · exact div_pos (by linarith) hpos
          · have hneg : 0 < -u ω := by
              have : u ω < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hu0
              linarith
            exact div_pos (by linarith) hneg
        let tstar : ℝ := S.inf' hS_ne stepLen
        rcases Finset.exists_mem_eq_inf' hS_ne stepLen with ⟨ωstar, hωstar_S, htstar_eq⟩
        have htstar_pos : 0 < tstar := by
          unfold tstar; rw [htstar_eq]; exact hstep_pos ωstar hωstar_S
        have htstar_le : ∀ ω ∈ S, tstar ≤ stepLen ω := fun ω hω => Finset.inf'_le stepLen hω
        let d₁ : Ω → ℝ := fun ω => d ω + tstar * u ω
        have hd₁_ker : L d₁ = 0 := by
          have hlin : d₁ = d + tstar • u := rfl
          rw [hlin, map_add, map_smul, hd_ker, hu_ker, smul_zero, add_zero]
        have hd₁_bdd : ∀ ω, |d₁ ω| ≤ R := by
          intro ω
          by_cases hωS : ω ∈ S
          · have hmemF : ω ∈ Fset := (Finset.mem_filter.mp hωS).1
            have hu0 : u ω ≠ 0 := (Finset.mem_filter.mp hωS).2
            have hbounds := abs_le.mp (hd_bdd ω)
            have htle := htstar_le ω hωS
            unfold d₁
            unfold stepLen at htle
            rw [abs_le]
            split_ifs at htle with hpos
            · have hmul : tstar * u ω ≤ R - d ω := (le_div_iff₀ hpos).mp htle
              constructor
              · nlinarith
              · linarith
            · have hneg : 0 < -u ω := by
                have : u ω < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hu0
                linarith
              have hmul : tstar * (-u ω) ≤ R + d ω := (le_div_iff₀ hneg).mp htle
              constructor
              · linarith
              · nlinarith
          · have hu0 : u ω = 0 := by
              by_cases hωF : ω ∈ Fset
              · by_contra hne
                exact hωS (Finset.mem_filter.mpr ⟨hωF, hne⟩)
              · exact hu_supp ω hωF
            simp [d₁, hu0, hd_bdd ω]
        -- Boundary coordinates stay on the boundary, AND `ωstar` moves onto the boundary!
        let Fset₁ : Finset Ω := Finset.univ.filter (fun ω => |d₁ ω| < R)
        have hsub : Fset₁ ⊆ Fset := by
          intro ω hω
          have hlt1 : |d₁ ω| < R := (Finset.mem_filter.mp hω).2
          by_contra hnotF
          have hu0 : u ω = 0 := hu_supp ω hnotF
          have hd1_eq : d₁ ω = d ω := by simp [d₁, hu0]
          rw [hd1_eq] at hlt1
          exact hnotF (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hlt1⟩)
        have hωstar_not : ωstar ∉ Fset₁ := by
          intro hmem1
          have hlt1 : |d₁ ωstar| < R := (Finset.mem_filter.mp hmem1).2
          have hu0 : u ωstar ≠ 0 := (Finset.mem_filter.mp hωstar_S).2
          have habs_eq : |d₁ ωstar| = R := by
            unfold d₁ tstar
            rw [htstar_eq]
            unfold stepLen
            split_ifs with hpos
            · have : d ωstar + (R - d ωstar) / u ωstar * u ωstar = R := by
                field_simp [ne_of_gt hpos]; ring
              rw [this, abs_of_pos hR]
            · have hneg : -u ωstar ≠ 0 := by
                intro h0; exact hu0 (by linarith)
              have : d ωstar + (R + d ωstar) / (-u ωstar) * u ωstar = -R := by
                field_simp [hneg]; ring
              rw [this, abs_neg, abs_of_pos hR]
          linarith
        have hωstar_F : ωstar ∈ Fset := (Finset.mem_filter.mp hωstar_S).1
        have hssub : Fset₁ ⊂ Fset := Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun heq => hωstar_not (heq ▸ hωstar_F)⟩
        have hcard_lt : Fset₁.card < c := by
          rw [← hcard]; exact Finset.card_lt_card hssub
        exact ih Fset₁.card hcard_lt d₁ hd₁_ker hd₁_bdd rfl
  exact hstep (Finset.univ.filter (fun _ : Ω => |(0 : ℝ)| < R)).card 0 (map_zero L)
    (fun _ => by simp [le_of_lt hR]) rfl

/-- **Theorem 2A (Exact Zero-Violation Polytope Extreme-Point Impossibility with Ω(1) Gap)**:
For any `m : ℕ`, `δ ∈ [0, 1)`, and ANY fixed checklist `𝒞` of `k < 2^m` stopping times on the
canonical binary tree of horizon `n = m + 1`, there exists a drift `d*` such that
`X = canonicalTreeProcess δ d*` is adapted, bounded in `[-1, 1]`, and satisfies:
1. **Exact zero violation on the entire checklist**: `E[X_{𝒞 i}] = E[X_0] = 0` for ALL `i : Fin k`;
2. **Large predictable `L^1` drift**: `D_1(X) ≥ (1 - δ) * (1 - k / 2^m)`;
3. **Constant Ω(1) optimal stopping gap**: there exists a deterministic stopping time `τ*` with
   `E[X_{τ*}] - E[X_0] ≥ ((1 - δ) / 2) * (1 - k / 2^m)`! -/
theorem polytope_no_small_checklist_exact (m k : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hk : k < 2 ^ m)
    (𝒞 : Fin k → StoppingTime (bitPrefixFiltration m)) :
    ∃ d : (Fin m → Bool) → ℝ,
      let X := canonicalTreeProcess δ d
      (bitPrefixFiltration m).IsAdapted X ∧
      (∀ t ω, |X t ω| ≤ 1) ∧
      (∀ i : Fin k,
        (uniformBoolSpace m).expect (StoppingTime.stoppedValue X (𝒞 i)) =
          (uniformBoolSpace m).expect (X 0)) ∧
      (1 - δ) * (1 - (k : ℝ) / (2 ^ m : ℝ)) ≤
        totalPredictableDrift (uniformBoolSpace m) (bitPrefixFiltration m) X ∧
      (∃ τ : StoppingTime (bitPrefixFiltration m),
        ((1 - δ) / 2) * (1 - (k : ℝ) / (2 ^ m : ℝ)) ≤
          (uniformBoolSpace m).expect (StoppingTime.stoppedValue X τ) -
            (uniformBoolSpace m).expect (X 0)) := by
  let R : ℝ := 1 - δ
  have hR : 0 < R := by linarith
  -- Linear map sending `d` to `(E[1_{𝒞 i = m + 1} * d])_{i < k}`.
  let L : ((Fin m → Bool) → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun d i =>
        (uniformBoolSpace m).expect (fun ω => ind (fun ω' => (𝒞 i).val ω' = Fin.last (m + 1)) ω * d ω)
      map_add' := fun d₁ d₂ => by
        funext i
        simp only [Pi.add_apply]
        rw [← (uniformBoolSpace m).expect_add]
        congr 1; funext ω; ring
      map_smul' := fun c d => by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← (uniformBoolSpace m).expect_const_mul]
        congr 1; funext ω; ring }
  rcases exists_boundary_point_ker L hR with ⟨d₀, hd₀_ker, hd₀_bdd, hd₀_int⟩
  -- Pick sign `s ∈ {1, -1}` so that `E[(s * d₀)_+] ≥ E[(s * d₀)_-]`, hence `E[(s * d₀)_+] ≥ E[|d₀|] / 2`.
  let pos0 := (uniformBoolSpace m).expect (fun ω => ind (fun ω' => 0 ≤ d₀ ω') ω * d₀ ω)
  let neg0 := (uniformBoolSpace m).expect (fun ω => ind (fun ω' => d₀ ω' < 0) ω * (-d₀ ω))
  have hsum_abs : pos0 + neg0 = (uniformBoolSpace m).expect (fun ω => |d₀ ω|) := by
    unfold pos0 neg0
    rw [← (uniformBoolSpace m).expect_add]
    congr 1; funext ω
    by_cases h : 0 ≤ d₀ ω
    · have hlt : ¬ (d₀ ω < 0) := not_lt_of_ge h
      simp only [ind, h, hlt, ↓reduceIte, one_mul, zero_mul, add_zero, abs_of_nonneg h]
    · have hlt : d₀ ω < 0 := lt_of_not_ge h
      simp only [ind, h, hlt, ↓reduceIte, one_mul, zero_mul, zero_add, abs_of_neg hlt]
  let d : (Fin m → Bool) → ℝ := if neg0 ≤ pos0 then d₀ else fun ω => -d₀ ω
  have hd_ker : L d = 0 := by
    unfold d
    split_ifs
    · exact hd₀_ker
    · change L (-d₀) = 0
      rw [map_neg, hd₀_ker, neg_zero]
  have hd_bdd : ∀ ω, |d ω| ≤ R := by
    intro ω
    unfold d
    split_ifs
    · exact hd₀_bdd ω
    · simp [hd₀_bdd ω]
  have habs_eq : ∀ ω, |d ω| = |d₀ ω| := by
    intro ω; unfold d; split_ifs <;> simp
  -- Lower bound `E[|d|] ≥ R * (1 - k / 2^m)` from at least `2^m - k` boundary coordinates!
  let Bset : Finset (Fin m → Bool) := Finset.univ.filter (fun ω => |d₀ ω| = R)
  let Iset : Finset (Fin m → Bool) := Finset.univ.filter (fun ω => |d₀ ω| < R)
  have hdisj : Disjoint Bset Iset :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => ne_of_lt h2 h1
  have hunion : Bset ∪ Iset = Finset.univ := by
    ext ω
    simp only [Bset, Iset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact eq_or_lt_of_le (hd₀_bdd ω)
  have hBcard : 2 ^ m - k ≤ Bset.card := by
    have hadd := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hadd
    have hIcard : Iset.card ≤ k := hd₀_int
    omega
  have hD1_ge : R * (1 - (k : ℝ) / (2 ^ m : ℝ)) ≤ (uniformBoolSpace m).expect (fun ω => |d ω|) := by
    have hpow_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
    calc
      R * (1 - (k : ℝ) / (2 ^ m : ℝ))
          = ((1 : ℝ) / (2 ^ m : ℝ)) * ((2 ^ m - k : ℕ) : ℝ) * R := by
            rw [Nat.cast_sub (le_of_lt hk), Nat.cast_pow, Nat.cast_ofNat]
            field_simp [ne_of_gt hpow_pos]
      _ ≤ ((1 : ℝ) / (2 ^ m : ℝ)) * (Bset.card : ℝ) * R := by
            have hle : ((2 ^ m - k : ℕ) : ℝ) ≤ (Bset.card : ℝ) := by exact_mod_cast hBcard
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hle (by positivity)) (le_of_lt hR)
      _ = ∑ _ω ∈ Bset, ((1 : ℝ) / (2 ^ m : ℝ)) * R := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ = ∑ ω ∈ Bset, ((1 : ℝ) / (2 ^ m : ℝ)) * |d ω| := by
            refine Finset.sum_congr rfl fun ω hω => ?_
            rw [habs_eq ω, (Finset.mem_filter.mp hω).2]
      _ ≤ ∑ ω : Fin m → Bool, ((1 : ℝ) / (2 ^ m : ℝ)) * |d ω| := by
            exact Finset.sum_le_univ_sum_of_nonneg fun ω => by positivity
      _ = (uniformBoolSpace m).expect (fun ω => |d ω|) := rfl
  -- Construct the explicit deterministic stopping time `τ*` continuing at `t = m` iff `0 ≤ d ω`!
  let tlast : Fin (m + 1) := Fin.last m
  have hrel_last : ∀ ω₁ ω₂, (bitPrefixFiltration m).rel tlast.castSucc ω₁ ω₂ → ω₁ = ω₂ :=
    fun ω₁ ω₂ hrel => funext fun i => hrel i (by change i.val < m; exact i.isLt)
  have hpos_meas : (bitPrefixFiltration m).IsMeasurableEvent tlast.castSucc (fun ω => 0 ≤ d ω) :=
    fun ω₁ ω₂ hrel => by rw [hrel_last ω₁ ω₂ hrel]
  let τstar := oneStepProbe (bitPrefixFiltration m) tlast (fun ω => 0 ≤ d ω) hpos_meas
  have htau_val :
      (uniformBoolSpace m).expect (StoppingTime.stoppedValue (canonicalTreeProcess δ d) τstar) -
        (uniformBoolSpace m).expect (canonicalTreeProcess δ d 0) =
      (uniformBoolSpace m).expect (fun ω => ind (fun ω' => 0 ≤ d ω') ω * d ω) := by
    rw [expect_canonicalTreeProcess_stopped δ d τstar]
    congr 1; funext ω
    have hiff : ∀ ω' : Fin m → Bool, τstar.val ω' = Fin.last (m + 1) ↔ 0 ≤ d ω' := by
      intro ω'
      unfold τstar oneStepProbe
      dsimp only
      by_cases h : 0 ≤ d ω'
      · simp only [h, ↓reduceIte, iff_true]; exact Fin.ext rfl
      · simp only [h, ↓reduceIte, iff_false]
        intro heq; have hv := congrArg Fin.val heq; simp [tlast] at hv
    rw [ind_congr hiff]
  have hpos_ge_half :
      (uniformBoolSpace m).expect (fun ω => |d ω|) / 2 ≤
        (uniformBoolSpace m).expect (fun ω => ind (fun ω' => 0 ≤ d ω') ω * d ω) := by
    have habs_d : (uniformBoolSpace m).expect (fun ω => |d ω|) =
        (uniformBoolSpace m).expect (fun ω => |d₀ ω|) := by
      congr 1; funext ω; exact habs_eq ω
    rw [habs_d, ← hsum_abs]
    unfold d
    split_ifs with hge
    · change (pos0 + neg0) / 2 ≤ pos0; linarith
    · have hge_neg : neg0 ≤ (uniformBoolSpace m).expect (fun ω => ind (fun ω' => 0 ≤ -d₀ ω') ω * (-d₀ ω)) := by
        unfold neg0
        refine (uniformBoolSpace m).expect_mono fun ω => ?_
        by_cases h : d₀ ω < 0
        · have h' : 0 ≤ -d₀ ω := by linarith
          simp only [ind, h, h', ↓reduceIte, one_mul, le_rfl]
        · have h1 : ¬ (d₀ ω < 0) := h
          by_cases h0 : d₀ ω = 0
          · simp [ind, h0]
          · have h2 : ¬ (0 ≤ -d₀ ω) := by
              have : 0 < d₀ ω := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm h0)
              linarith
            simp [ind, h1, h2]
      linarith
  refine ⟨d, canonicalTreeProcess_adapted δ d, canonicalTreeProcess_bounded hδ0 (le_of_lt hδ1) hd_bdd,
    ?_, ?_, ⟨τstar, ?_⟩⟩
  · intro i
    have h := expect_canonicalTreeProcess_stopped δ d (𝒞 i)
    have h0 : L d i = 0 := congrFun hd_ker i
    change (uniformBoolSpace m).expect (fun ω => ind (fun ω' => (𝒞 i).val ω' = Fin.last (m + 1)) ω * d ω) = 0 at h0
    linarith
  · rw [totalPredictableDrift_canonicalTreeProcess δ d]
    exact hD1_ge
  · rw [htau_val]
    have hdiv : ((1 - δ) / 2) * (1 - (k : ℝ) / (2 ^ m : ℝ)) = R * (1 - (k : ℝ) / (2 ^ m : ℝ)) / 2 := by
      unfold R; ring
    linarith

end PolytopeExtremePointTheorem2A

section WalshFourierTheorem2B

/-- Walsh–Fourier character `χ_S(ω) = ∏_{i ∈ S} bitSign(ω i)` on `Fin m → Bool`. -/
def walshChar {m : ℕ} (S : Finset (Fin m)) (ω : Fin m → Bool) : ℝ :=
  ∏ i ∈ S, bitSign (ω i)

@[simp] lemma walshChar_empty {m : ℕ} (ω : Fin m → Bool) : walshChar ∅ ω = 1 := by
  simp [walshChar]

lemma abs_walshChar {m : ℕ} (S : Finset (Fin m)) (ω : Fin m → Bool) : |walshChar S ω| = 1 := by
  unfold walshChar
  rw [Finset.abs_prod]
  simp [abs_bitSign]

lemma walshChar_sq {m : ℕ} (S : Finset (Fin m)) (ω : Fin m → Bool) : (walshChar S ω) ^ 2 = 1 := by
  have h := abs_walshChar S ω
  nlinarith [sq_abs (walshChar S ω)]

/-- Flipping any bit `i₀ ∈ S` negates `walshChar S`. -/
lemma walshChar_flipBit_of_mem {m : ℕ} {S : Finset (Fin m)} {i₀ : Fin m} (hi₀ : i₀ ∈ S)
    (ω : Fin m → Bool) :
    walshChar S (flipBit i₀ ω) = -walshChar S ω := by
  unfold walshChar
  rw [← Finset.mul_prod_erase S _ hi₀, ← Finset.mul_prod_erase S (fun i => bitSign (ω i)) hi₀]
  have hself : bitSign (flipBit i₀ ω i₀) = -bitSign (ω i₀) := by
    simp [flipBit, bitSign_not]
  have hrest : ∏ i ∈ S.erase i₀, bitSign (flipBit i₀ ω i) = ∏ i ∈ S.erase i₀, bitSign (ω i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    simp [flipBit, hne]
  rw [hself, hrest]
  ring

/-- Every nonempty Walsh character has exact mean zero on `{false, true}^m`. -/
lemma sum_walshChar_eq_zero {m : ℕ} {S : Finset (Fin m)} (hS : S.Nonempty) :
    ∑ ω : Fin m → Bool, walshChar S ω = 0 := by
  rcases hS with ⟨i₀, hi₀⟩
  have hbij : ∑ ω : Fin m → Bool, walshChar S (flipBit i₀ ω) = ∑ ω : Fin m → Bool, walshChar S ω := by
    refine Fintype.sum_equiv (Equiv.ofBijective (flipBit i₀) (flipBit_involutive i₀).bijective) _ _ ?_
    intro ω; rfl
  simp_rw [walshChar_flipBit_of_mem hi₀, Finset.sum_neg_distrib] at hbij
  linarith

/-- Dual orthogonality: `∑_{S ⊆ [m]} χ_S(ω₁) χ_S(ω₂) = if ω₁ = ω₂ then 2^m else 0`. -/
lemma sum_walshChar_mul_eq {m : ℕ} (ω₁ ω₂ : Fin m → Bool) :
    ∑ S : Finset (Fin m), walshChar S ω₁ * walshChar S ω₂ =
      if ω₁ = ω₂ then (2 ^ m : ℝ) else 0 := by
  have hprod : ∀ S : Finset (Fin m),
      walshChar S ω₁ * walshChar S ω₂ = ∏ i ∈ S, (bitSign (ω₁ i) * bitSign (ω₂ i)) := by
    intro S
    unfold walshChar
    rw [Finset.prod_mul_distrib]
  simp_rw [hprod]
  have hbin : ∑ S : Finset (Fin m), ∏ i ∈ S, (bitSign (ω₁ i) * bitSign (ω₂ i)) =
      ∏ i : Fin m, (1 + bitSign (ω₁ i) * bitSign (ω₂ i)) := by
    have h := Finset.prod_one_add (s := (Finset.univ : Finset (Fin m)))
      (f := fun i => bitSign (ω₁ i) * bitSign (ω₂ i))
    rw [h]
    change ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset, ∏ i ∈ S, (bitSign (ω₁ i) * bitSign (ω₂ i)) = _
    rfl
  rw [hbin]
  by_cases heq : ω₁ = ω₂
  · subst heq
    simp only [↓reduceIte]
    have h2 : ∀ i : Fin m, 1 + bitSign (ω₁ i) * bitSign (ω₁ i) = (2 : ℝ) := by
      intro i; cases ω₁ i <;> norm_num [bitSign]
    simp_rw [h2]
    simp [Finset.prod_const, Fintype.card_fin]
  · simp only [heq, ↓reduceIte]
    have hex : ∃ i₀ : Fin m, ω₁ i₀ ≠ ω₂ i₀ := by
      by_contra hall
      push Not at hall
      exact heq (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    cases h1 : ω₁ i₀ <;> cases h2 : ω₂ i₀ <;> simp [h1, h2] at hi₀ <;> norm_num [bitSign]

/-- Walsh–Fourier coefficient `v̂(S) = E[v * χ_S]` on `uniformBoolSpace m`. -/
noncomputable def walshCoeff {m : ℕ} (v : (Fin m → Bool) → ℝ) (S : Finset (Fin m)) : ℝ :=
  (uniformBoolSpace m).expect (fun ω => v ω * walshChar S ω)

/-- **Exact Parseval Identity on the Boolean Hypercube**:
`∑_{S ⊆ [m]} v̂(S)^2 = E[v^2]`. -/
theorem walsh_parseval {m : ℕ} (v : (Fin m → Bool) → ℝ) :
    ∑ S : Finset (Fin m), (walshCoeff v S) ^ 2 =
      (uniformBoolSpace m).expect (fun ω => (v ω) ^ 2) := by
  have hpow : (2 ^ m : ℝ) ≠ 0 := by positivity
  have hexp : ∀ S : Finset (Fin m),
      (walshCoeff v S) ^ 2 =
        ((1 : ℝ) / (2 ^ m : ℝ)) ^ 2 *
          ∑ ω₁ : Fin m → Bool, ∑ ω₂ : Fin m → Bool,
            v ω₁ * v ω₂ * (walshChar S ω₁ * walshChar S ω₂) := by
    intro S
    unfold walshCoeff FiniteProbSpace.expect uniformBoolSpace
    rw [← Finset.mul_sum, mul_pow]
    congr 1
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun ω₁ _ => Finset.sum_congr rfl fun ω₂ _ => ?_
    ring
  simp_rw [hexp]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hswap :
      (∑ ω₁ : Fin m → Bool, ∑ S : Finset (Fin m), ∑ ω₂ : Fin m → Bool,
        v ω₁ * v ω₂ * (walshChar S ω₁ * walshChar S ω₂)) =
      ∑ ω₁ : Fin m → Bool, ∑ ω₂ : Fin m → Bool,
        v ω₁ * v ω₂ * (∑ S : Finset (Fin m), walshChar S ω₁ * walshChar S ω₂) := by
    refine Finset.sum_congr rfl fun ω₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω₂ _ => ?_
    rw [← Finset.mul_sum]
  rw [hswap]
  simp_rw [sum_walshChar_mul_eq]
  have hdiag : ∀ ω₁ : Fin m → Bool,
      (∑ ω₂ : Fin m → Bool, v ω₁ * v ω₂ * (if ω₁ = ω₂ then (2 ^ m : ℝ) else 0)) =
        (v ω₁) ^ 2 * (2 ^ m : ℝ) := by
    intro ω₁
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ω₁)]
    have hrest : ∑ ω₂ ∈ Finset.univ.erase ω₁, v ω₁ * v ω₂ * (if ω₁ = ω₂ then (2 ^ m : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun ω₂ hω₂ => ?_
      have hne : ω₁ ≠ ω₂ := (Finset.mem_erase.mp hω₂).1.symm
      simp [hne]
    rw [hrest, add_zero]
    simp [sq]
  simp_rw [hdiag]
  unfold FiniteProbSpace.expect uniformBoolSpace
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  field_simp [hpow]

/-- **Boolean Variance Bound**: for any `v : Ω → [0, 1]`,
`∑_{S ≠ ∅} v̂(S)^2 ≤ 1 / 4`. -/
theorem walsh_nonempty_sq_sum_le_quarter {m : ℕ} (v : (Fin m → Bool) → ℝ)
    (hv : ∀ ω, 0 ≤ v ω ∧ v ω ≤ 1) :
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin m))).erase ∅, (walshCoeff v S) ^ 2 ≤ 1 / 4 := by
  have hp := walsh_parseval v
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin m)))] at hp
  have h0 : walshCoeff v ∅ = (uniformBoolSpace m).expect v := by
    unfold walshCoeff; simp
  have hv2 : (uniformBoolSpace m).expect (fun ω => (v ω) ^ 2) ≤ (uniformBoolSpace m).expect v := by
    refine (uniformBoolSpace m).expect_mono fun ω => ?_
    have ⟨h0, h1⟩ := hv ω
    nlinarith
  have hquad : (uniformBoolSpace m).expect v - ((uniformBoolSpace m).expect v) ^ 2 ≤ 1 / 4 := by
    nlinarith [sq_nonneg ((uniformBoolSpace m).expect v - 1 / 2)]
  rw [h0] at hp
  linarith

/-- **Theorem 2B (Quantitative ε-Approximate Impossibility with Constant `(1 - δ) / 2` Gap)**:
For any `m ≥ 1`, `δ ∈ [0, 1)`, and ANY fixed checklist `𝒞` of `k` stopping times on the
canonical binary tree of horizon `n = m + 1`, there exists a nonempty subset `S* : Finset (Fin m)`
such that the parity process `X^{(S*)} := canonicalTreeProcess δ (fun ω => (1 - δ) * walshChar S* ω)`
satisfies:
1. Adaptedness to `bitPrefixFiltration m` and boundedness `|X_t^{(S*)}(ω)| ≤ 1`;
2. **Exponentially small checklist error**: for EVERY `i : Fin k`,
   `|E[X_{𝒞 i}^{(S*)}] - E[X_0^{(S*)}]| ≤ ((1 - δ) / 2) * √(k / (2^m - 1))`;
3. **Constant Ω(1) parity exploitation**: the explicit parity stopping time `τ*` achieves
   `E[X_{τ*}^{(S*)}] - E[X_0^{(S*)}] = (1 - δ) / 2`! -/
theorem walsh_fourier_no_small_checklist_approx (m k : ℕ) (hm : 1 ≤ m)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (𝒞 : Fin k → StoppingTime (bitPrefixFiltration m)) :
    ∃ S : Finset (Fin m), S.Nonempty ∧
      let d : (Fin m → Bool) → ℝ := fun ω => (1 - δ) * walshChar S ω
      let X := canonicalTreeProcess δ d
      (bitPrefixFiltration m).IsAdapted X ∧
      (∀ t ω, |X t ω| ≤ 1) ∧
      (∀ i : Fin k,
        |(uniformBoolSpace m).expect (StoppingTime.stoppedValue X (𝒞 i)) -
          (uniformBoolSpace m).expect (X 0)| ≤
          ((1 - δ) / 2) * Real.sqrt ((k : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ))) ∧
      (∃ τ : StoppingTime (bitPrefixFiltration m),
        (uniformBoolSpace m).expect (StoppingTime.stoppedValue X τ) -
          (uniformBoolSpace m).expect (X 0) = (1 - δ) / 2) := by
  let U : Finset (Finset (Fin m)) := (Finset.univ : Finset (Finset (Fin m))).erase ∅
  have hU_card : U.card = 2 ^ m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  have hU_pos_nat : 0 < U.card := by
    rw [hU_card]
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  have hU_ne : U.Nonempty := Finset.card_pos.mp hU_pos_nat
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hU_pos_nat
  let v : Fin k → (Fin m → Bool) → ℝ := fun i ω => ind (fun ω' => (𝒞 i).val ω' = Fin.last (m + 1)) ω
  -- Total Walsh energy across all `i < k` and `S ≠ ∅` is `≤ k / 4`.
  have htot : ∑ S ∈ U, ∑ i : Fin k, (walshCoeff (v i) S) ^ 2 ≤ (k : ℝ) / 4 := by
    rw [Finset.sum_comm]
    calc
      ∑ i : Fin k, ∑ S ∈ U, (walshCoeff (v i) S) ^ 2
          ≤ ∑ _i : Fin k, (1 / 4 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact walsh_nonempty_sq_sum_le_quarter (v i) (fun ω => ⟨ind_nonneg _ ω, ind_le_one _ ω⟩)
      _ = (k : ℝ) / 4 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  -- Pigeonhole: pick `S ∈ U` minimizing `∑ i, (walshCoeff (v i) S)^2`.
  rcases Finset.exists_mem_eq_inf' hU_ne (fun S => ∑ i : Fin k, (walshCoeff (v i) S) ^ 2) with
    ⟨S, hS_U, hS_min⟩
  have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS_U).1
  have hS_sum_le : ∑ i : Fin k, (walshCoeff (v i) S) ^ 2 ≤ (k : ℝ) / (4 * ((2 ^ m - 1 : ℕ) : ℝ)) := by
    have hmul : (U.card : ℝ) * (∑ i : Fin k, (walshCoeff (v i) S) ^ 2) ≤
        ∑ T ∈ U, ∑ i : Fin k, (walshCoeff (v i) T) ^ 2 := by
      calc
        (U.card : ℝ) * (∑ i : Fin k, (walshCoeff (v i) S) ^ 2)
            = ∑ _T ∈ U, ∑ i : Fin k, (walshCoeff (v i) S) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ T ∈ U, ∑ i : Fin k, (walshCoeff (v i) T) ^ 2 := by
              refine Finset.sum_le_sum fun T hT => ?_
              rw [← hS_min]
              exact Finset.inf'_le (fun T => ∑ i : Fin k, (walshCoeff (v i) T) ^ 2) hT
    have hle : (U.card : ℝ) * (∑ i : Fin k, (walshCoeff (v i) S) ^ 2) ≤ (k : ℝ) / 4 :=
      le_trans hmul htot
    rw [hU_card] at hle hU_pos
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * ((2 ^ m - 1 : ℕ) : ℝ))]
    linarith
  let d : (Fin m → Bool) → ℝ := fun ω => (1 - δ) * walshChar S ω
  have hd_bdd : ∀ ω, |d ω| ≤ 1 - δ := fun ω => by
    unfold d
    rw [abs_mul, abs_of_nonneg (by linarith), abs_walshChar, mul_one]
  -- Explicit parity stopping time `τ*` continuing at `t = m` iff `walshChar S ω = 1`.
  let tlast : Fin (m + 1) := Fin.last m
  have hrel_last : ∀ ω₁ ω₂, (bitPrefixFiltration m).rel tlast.castSucc ω₁ ω₂ → ω₁ = ω₂ :=
    fun ω₁ ω₂ hrel => funext fun i => hrel i (by change i.val < m; exact i.isLt)
  have hpar_meas : (bitPrefixFiltration m).IsMeasurableEvent tlast.castSucc (fun ω => walshChar S ω = 1) :=
    fun ω₁ ω₂ hrel => by rw [hrel_last ω₁ ω₂ hrel]
  let τstar := oneStepProbe (bitPrefixFiltration m) tlast (fun ω => walshChar S ω = 1) hpar_meas
  refine ⟨S, hS_ne, canonicalTreeProcess_adapted δ d,
    canonicalTreeProcess_bounded hδ0 (le_of_lt hδ1) hd_bdd, ?_, ⟨τstar, ?_⟩⟩
  · -- Checklist error bound for every `i : Fin k`
    intro i
    rw [expect_canonicalTreeProcess_stopped δ d (𝒞 i)]
    have hfac : (uniformBoolSpace m).expect (fun ω =>
        ind (fun ω' => (𝒞 i).val ω' = Fin.last (m + 1)) ω * d ω) =
        (1 - δ) * walshCoeff (v i) S := by
      unfold walshCoeff v d
      rw [← (uniformBoolSpace m).expect_const_mul]
      congr 1; funext ω; ring
    rw [hfac, abs_mul, abs_of_nonneg (by linarith)]
    have hsingle : (walshCoeff (v i) S) ^ 2 ≤ (k : ℝ) / (4 * ((2 ^ m - 1 : ℕ) : ℝ)) :=
      le_trans (Finset.single_le_sum (f := fun j : Fin k => (walshCoeff (v j) S) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)) hS_sum_le
    have hsqrt : |walshCoeff (v i) S| ≤ (1 / 2) * Real.sqrt ((k : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ)) := by
      have hsq : |walshCoeff (v i) S| ^ 2 ≤ ((1 / 2) * Real.sqrt ((k : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ))) ^ 2 := by
        rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
        have hrhs : (1 / 2 : ℝ) ^ 2 * ((k : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ)) =
            (k : ℝ) / (4 * ((2 ^ m - 1 : ℕ) : ℝ)) := by ring
        rw [hrhs]
        exact hsingle
      nlinarith [abs_nonneg (walshCoeff (v i) S),
        Real.sqrt_nonneg ((k : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ))]
    calc
      (1 - δ) * |walshCoeff (v i) S|
          ≤ (1 - δ) * ((1 / 2) * Real.sqrt ((k : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hsqrt (by linarith)
      _ = ((1 - δ) / 2) * Real.sqrt ((k : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ)) := by ring
  · -- Exact `(1 - δ) / 2` parity gain!
    rw [expect_canonicalTreeProcess_stopped δ d τstar]
    have hpt : ∀ ω, ind (fun ω' => τstar.val ω' = Fin.last (m + 1)) ω * d ω =
        ((1 - δ) / 2) * (1 + walshChar S ω) := by
      intro ω
      have hiff : τstar.val ω = Fin.last (m + 1) ↔ walshChar S ω = 1 := by
        unfold τstar oneStepProbe; dsimp only
        by_cases h : walshChar S ω = 1
        · simp only [h, ↓reduceIte, iff_true]; exact Fin.ext rfl
        · simp only [h, ↓reduceIte, iff_false]
          intro heq; have hv := congrArg Fin.val heq; simp [tlast] at hv
      have hval : walshChar S ω = 1 ∨ walshChar S ω = -1 := by
        have h := abs_walshChar S ω
        rcases eq_or_eq_neg_of_abs_eq h with h1 | h2
        · exact Or.inl h1
        · exact Or.inr h2
      rcases hval with h1 | hm1
      · have hpos : τstar.val ω = Fin.last (m + 1) := hiff.mpr h1
        simp only [ind, hpos, ↓reduceIte, one_mul, d, h1]
        ring
      · have hneg : ¬ (τstar.val ω = Fin.last (m + 1)) := by
          intro h; have := hiff.mp h; linarith
        simp only [ind, hneg, ↓reduceIte, zero_mul, hm1]
        ring
    simp_rw [hpt]
    rw [(uniformBoolSpace m).expect_const_mul, (uniformBoolSpace m).expect_add,
      (uniformBoolSpace m).expect_const]
    have hmean0 : (uniformBoolSpace m).expect (walshChar S) = 0 := by
      unfold FiniteProbSpace.expect uniformBoolSpace
      rw [← Finset.mul_sum, sum_walshChar_eq_zero hS_ne, mul_zero]
    rw [hmean0, add_zero, mul_one]

/-- **Corollary (Theorem 2B Threshold Form)**:
If `k ≤ (4 * ε^2 / (1 - δ)^2) * (2^m - 1)` (with `ε ≥ 0`, `m ≥ 1`, `δ ∈ [0, 1)`),
then some parity process `X^{(S*)}` is an `(𝒞, ε)-MPP` yet admits a stopping time with
constant gain `(1 - δ) / 2`. -/
theorem walsh_fourier_no_small_checklist_eps (m k : ℕ) (hm : 1 ≤ m)
    {δ ε : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hε : 0 ≤ ε)
    (hk : (k : ℝ) ≤ (4 * ε ^ 2 / (1 - δ) ^ 2) * ((2 ^ m - 1 : ℕ) : ℝ))
    (𝒞 : Fin k → StoppingTime (bitPrefixFiltration m)) :
    ∃ S : Finset (Fin m), S.Nonempty ∧
      let X := canonicalTreeProcess δ (fun ω => (1 - δ) * walshChar S ω)
      (bitPrefixFiltration m).IsAdapted X ∧
      (∀ t ω, |X t ω| ≤ 1) ∧
      (∀ i : Fin k,
        |(uniformBoolSpace m).expect (StoppingTime.stoppedValue X (𝒞 i)) -
          (uniformBoolSpace m).expect (X 0)| ≤ ε) ∧
      (∃ τ : StoppingTime (bitPrefixFiltration m),
        (uniformBoolSpace m).expect (StoppingTime.stoppedValue X τ) -
          (uniformBoolSpace m).expect (X 0) = (1 - δ) / 2) := by
  rcases walsh_fourier_no_small_checklist_approx m k hm hδ0 hδ1 𝒞 with
    ⟨S, hSne, hadapt, hbdd, hchk, hex⟩
  refine ⟨S, hSne, hadapt, hbdd, fun i => le_trans (hchk i) ?_, hex⟩
  have h1m : 0 < 1 - δ := by linarith
  have hdenom : (0 : ℝ) < ((2 ^ m - 1 : ℕ) : ℝ) := by
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    exact_mod_cast (show 0 < 2 ^ m - 1 by omega)
  have hdiv : (k : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ) ≤ (2 * ε / (1 - δ)) ^ 2 := by
    rw [div_le_iff₀ hdenom]
    have heq : (2 * ε / (1 - δ)) ^ 2 = 4 * ε ^ 2 / (1 - δ) ^ 2 := by
      field_simp [ne_of_gt h1m]; ring
    rw [heq]
    exact hk
  have hsq : Real.sqrt ((k : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ)) ≤ 2 * ε / (1 - δ) := by
    calc
      Real.sqrt ((k : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ))
          ≤ Real.sqrt ((2 * ε / (1 - δ)) ^ 2) := Real.sqrt_le_sqrt hdiv
      _ = 2 * ε / (1 - δ) := Real.sqrt_sq (by positivity)
  calc
    ((1 - δ) / 2) * Real.sqrt ((k : ℝ) / ((2 ^ m - 1 : ℕ) : ℝ))
        ≤ ((1 - δ) / 2) * (2 * ε / (1 - δ)) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = ε := by field_simp [ne_of_gt h1m]

end WalshFourierTheorem2B

end PracticalMartingales
