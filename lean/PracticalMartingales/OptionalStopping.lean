import PracticalMartingales.Basic

/-!
# Discrete Optional Stopping Theorem and One-Step Probe Converse

This file establishes:
1. The exact discrete telescoping identity:
   `E[X_τ] - E[X_0] = ∑_{t < n} E[1_{τ > t} * (X_{t+1} - X_t)]`.
2. The discrete Optional Stopping Theorem for martingales, supermartingales, and submartingales
   (including the pair comparison `σ ≤ τ → E[X_τ] ≤ E[X_σ]` for supermartingales).
3. One-step probe stopping times `τ_{t, A}(ω) = if A ω then t + 1 else t` and their exact
   increment identity `E[X_{τ_{t,A}}] - E[X_t] = E[1_A * (X_{t+1} - X_t)]`.
4. The exact converse: an adapted process is a martingale iff `E[X_τ] = E[X_0]` for all
   stopping times `τ`, and is a supermartingale iff `E[X_τ] ≤ E[X_σ]` for all `σ ≤ τ`.
-/

namespace PracticalMartingales

open scoped BigOperators
open Classical

section Telescoping

/-- Purely algebraic telescoping sum on `Fin (n + 1)`. -/
lemma fin_telescoping {n : ℕ} (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    x k - x 0 =
      ∑ t : Fin n, (if t.castSucc < k then (1 : ℝ) else 0) * (x t.succ - x t.castSucc) := by
  rcases k with ⟨m, hm⟩
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hm_lt : m < n := by omega
    have ih' := ih (by omega)
    let t₀ : Fin n := ⟨m, hm_lt⟩
    have hsplit :
        (∑ t : Fin n,
          (if t.castSucc < (⟨m + 1, hm⟩ : Fin (n + 1)) then (1 : ℝ) else 0) *
            (x t.succ - x t.castSucc)) =
        (∑ t : Fin n,
          (if t.castSucc < (⟨m, by omega⟩ : Fin (n + 1)) then (1 : ℝ) else 0) *
            (x t.succ - x t.castSucc)) +
        (x t₀.succ - x t₀.castSucc) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ t₀)]
      rw [← Finset.sum_erase_add (s := Finset.univ)
        (f := fun t : Fin n =>
          (if t.castSucc < (⟨m, by omega⟩ : Fin (n + 1)) then (1 : ℝ) else 0) *
            (x t.succ - x t.castSucc))
        (a := t₀) (Finset.mem_univ t₀)]
      have ht₀_succ : t₀.castSucc < (⟨m + 1, hm⟩ : Fin (n + 1)) := by
        change m < m + 1; omega
      have ht₀_not : ¬ (t₀.castSucc < (⟨m, by omega⟩ : Fin (n + 1))) := by
        change ¬ (m < m); omega
      simp only [ht₀_succ, ht₀_not, ↓reduceIte, one_mul, zero_mul, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun t ht => ?_
      have hne : t.val ≠ m := by
        intro heq
        exact (Finset.mem_erase.mp ht).1 (Fin.ext heq)
      have hiff : (t.castSucc < (⟨m + 1, hm⟩ : Fin (n + 1))) ↔
          (t.castSucc < (⟨m, by omega⟩ : Fin (n + 1))) := by
        change t.val < m + 1 ↔ t.val < m
        omega
      by_cases h : t.castSucc < (⟨m, by omega⟩ : Fin (n + 1))
      · simp [h, hiff.mpr h]
      · simp [h, mt hiff.mp h]
    rw [hsplit, ← ih']
    have h1 : t₀.succ = ⟨m + 1, hm⟩ := Fin.ext rfl
    have h2 : t₀.castSucc = ⟨m, by omega⟩ := Fin.ext rfl
    rw [h1, h2]
    ring

/-- Pointwise telescoping identity for any stopping time `τ`. -/
theorem stoppedValue_sub_initial {Ω : Type*} {n : ℕ} {F : FiniteFiltration Ω n}
    (X : Fin (n + 1) → Ω → ℝ) (τ : StoppingTime F) (ω : Ω) :
    StoppingTime.stoppedValue X τ ω - X 0 ω =
      ∑ t : Fin n,
        ind (fun ω' => t.castSucc < τ.val ω') ω * (X t.succ ω - X t.castSucc ω) := by
  simpa [StoppingTime.stoppedValue, ind] using fin_telescoping (fun s => X s ω) (τ.val ω)

/-- Pointwise telescoping identity between two ordered stopping times `σ ≤ τ`. -/
theorem stoppedValue_sub_stoppedValue {Ω : Type*} {n : ℕ} {F : FiniteFiltration Ω n}
    (X : Fin (n + 1) → Ω → ℝ) {σ τ : StoppingTime F} (hle : ∀ ω, σ.val ω ≤ τ.val ω) (ω : Ω) :
    StoppingTime.stoppedValue X τ ω - StoppingTime.stoppedValue X σ ω =
      ∑ t : Fin n,
        ind (fun ω' => σ.val ω' ≤ t.castSucc ∧ t.castSucc < τ.val ω') ω *
          (X t.succ ω - X t.castSucc ω) := by
  have hτ := stoppedValue_sub_initial X τ ω
  have hσ := stoppedValue_sub_initial X σ ω
  have hdiff : StoppingTime.stoppedValue X τ ω - StoppingTime.stoppedValue X σ ω =
      (StoppingTime.stoppedValue X τ ω - X 0 ω) - (StoppingTime.stoppedValue X σ ω - X 0 ω) := by
    ring
  rw [hdiff, hτ, hσ, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hind : ind (fun ω' => t.castSucc < τ.val ω') ω - ind (fun ω' => t.castSucc < σ.val ω') ω =
      ind (fun ω' => σ.val ω' ≤ t.castSucc ∧ t.castSucc < τ.val ω') ω := by
    unfold ind
    have h := hle ω
    by_cases h1 : t.castSucc < σ.val ω
    · have h2 : t.castSucc < τ.val ω := lt_of_lt_of_le h1 h
      have h3 : ¬ (σ.val ω ≤ t.castSucc) := not_le_of_gt h1
      simp [h1, h2, h3]
    · have h3 : σ.val ω ≤ t.castSucc := le_of_not_gt h1
      by_cases h2 : t.castSucc < τ.val ω
      · simp [h1, h2, h3]
      · simp [h1, h2]
  calc
    ind (fun ω' => t.castSucc < τ.val ω') ω * (X t.succ ω - X t.castSucc ω) -
        ind (fun ω' => t.castSucc < σ.val ω') ω * (X t.succ ω - X t.castSucc ω)
        = (ind (fun ω' => t.castSucc < τ.val ω') ω - ind (fun ω' => t.castSucc < σ.val ω') ω) *
            (X t.succ ω - X t.castSucc ω) := by ring
    _ = ind (fun ω' => σ.val ω' ≤ t.castSucc ∧ t.castSucc < τ.val ω') ω *
          (X t.succ ω - X t.castSucc ω) := by rw [hind]

/-- **Exact Expected Telescoping Identity**:
`E[X_τ] - E[X_0] = ∑_{t=0}^{n-1} E[1_{τ > t} * (X_{t+1} - X_t)]`. -/
theorem expect_stoppedValue_sub_initial {Ω : Type*} [Fintype Ω] {n : ℕ}
    (P : FiniteProbSpace Ω) {F : FiniteFiltration Ω n}
    (X : Fin (n + 1) → Ω → ℝ) (τ : StoppingTime F) :
    P.expect (StoppingTime.stoppedValue X τ) - P.expect (X 0) =
      ∑ t : Fin n,
        P.expect (fun ω => ind (fun ω' => t.castSucc < τ.val ω') ω * (X t.succ ω - X t.castSucc ω)) := by
  rw [← P.expect_sub, ← P.expect_sum]
  congr 1
  funext ω
  exact stoppedValue_sub_initial X τ ω

/-- **Exact Pairwise Telescoping Identity** for ordered stopping times `σ ≤ τ`:
`E[X_τ] - E[X_σ] = ∑_{t=0}^{n-1} E[1_{σ ≤ t < τ} * (X_{t+1} - X_t)]`. -/
theorem expect_stoppedValue_sub_stoppedValue {Ω : Type*} [Fintype Ω] {n : ℕ}
    (P : FiniteProbSpace Ω) {F : FiniteFiltration Ω n}
    (X : Fin (n + 1) → Ω → ℝ) {σ τ : StoppingTime F} (hle : ∀ ω, σ.val ω ≤ τ.val ω) :
    P.expect (StoppingTime.stoppedValue X τ) - P.expect (StoppingTime.stoppedValue X σ) =
      ∑ t : Fin n,
        P.expect (fun ω =>
          ind (fun ω' => σ.val ω' ≤ t.castSucc ∧ t.castSucc < τ.val ω') ω *
            (X t.succ ω - X t.castSucc ω)) := by
  rw [← P.expect_sub, ← P.expect_sum]
  congr 1
  funext ω
  exact stoppedValue_sub_stoppedValue X hle ω

end Telescoping

section OptionalStopping

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- **Discrete Optional Stopping Theorem (Martingale)**:
If `X` is a martingale, then `E[X_τ] = E[X_0]` for every stopping time `τ`. -/
theorem optional_stopping_martingale (P : FiniteProbSpace Ω) {F : FiniteFiltration Ω n}
    {X : Fin (n + 1) → Ω → ℝ} (hM : IsMartingale P F X) (τ : StoppingTime F) :
    P.expect (StoppingTime.stoppedValue X τ) = P.expect (X 0) := by
  have htel := expect_stoppedValue_sub_initial P X τ
  have hzero :
      (∑ t : Fin n,
        P.expect (fun ω => ind (fun ω' => t.castSucc < τ.val ω') ω * (X t.succ ω - X t.castSucc ω))) = 0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    exact hM.2 t (fun ω' => t.castSucc < τ.val ω') (τ.measurable_gt t.castSucc)
  linarith

/-- **Discrete Optional Stopping Theorem (Supermartingale, initial comparison)**:
If `X` is a supermartingale, then `E[X_τ] ≤ E[X_0]` for every stopping time `τ`. -/
theorem optional_stopping_supermartingale (P : FiniteProbSpace Ω) {F : FiniteFiltration Ω n}
    {X : Fin (n + 1) → Ω → ℝ} (hS : IsSupermartingale P F X) (τ : StoppingTime F) :
    P.expect (StoppingTime.stoppedValue X τ) ≤ P.expect (X 0) := by
  have htel := expect_stoppedValue_sub_initial P X τ
  have hle :
      (∑ t : Fin n,
        P.expect (fun ω => ind (fun ω' => t.castSucc < τ.val ω') ω * (X t.succ ω - X t.castSucc ω))) ≤ 0 := by
    refine Finset.sum_nonpos fun t _ => ?_
    exact hS.2 t (fun ω' => t.castSucc < τ.val ω') (τ.measurable_gt t.castSucc)
  linarith

/-- **Discrete Optional Stopping Theorem (Supermartingale, pairwise comparison)**:
If `X` is a supermartingale and `σ ≤ τ`, then `E[X_τ] ≤ E[X_σ]`. -/
theorem optional_stopping_supermartingale_pair (P : FiniteProbSpace Ω) {F : FiniteFiltration Ω n}
    {X : Fin (n + 1) → Ω → ℝ} (hS : IsSupermartingale P F X)
    {σ τ : StoppingTime F} (hle : ∀ ω, σ.val ω ≤ τ.val ω) :
    P.expect (StoppingTime.stoppedValue X τ) ≤ P.expect (StoppingTime.stoppedValue X σ) := by
  have htel := expect_stoppedValue_sub_stoppedValue P X hle
  have hnonpos :
      (∑ t : Fin n,
        P.expect (fun ω =>
          ind (fun ω' => σ.val ω' ≤ t.castSucc ∧ t.castSucc < τ.val ω') ω *
            (X t.succ ω - X t.castSucc ω))) ≤ 0 := by
    refine Finset.sum_nonpos fun t _ => ?_
    exact hS.2 t _ (F.isMeasurableEvent_and (σ.measurable_le t.castSucc) (τ.measurable_gt t.castSucc))
  linarith

/-- **Discrete Optional Stopping Theorem (Submartingale)**:
If `X` is a submartingale, then `E[X_0] ≤ E[X_τ]` for every stopping time `τ`. -/
theorem optional_stopping_submartingale (P : FiniteProbSpace Ω) {F : FiniteFiltration Ω n}
    {X : Fin (n + 1) → Ω → ℝ} (hS : IsSubmartingale P F X) (τ : StoppingTime F) :
    P.expect (X 0) ≤ P.expect (StoppingTime.stoppedValue X τ) := by
  have htel := expect_stoppedValue_sub_initial P X τ
  have hge :
      0 ≤ (∑ t : Fin n,
        P.expect (fun ω => ind (fun ω' => t.castSucc < τ.val ω') ω * (X t.succ ω - X t.castSucc ω))) := by
    refine Finset.sum_nonneg fun t _ => ?_
    exact hS.2 t (fun ω' => t.castSucc < τ.val ω') (τ.measurable_gt t.castSucc)
  linarith

end OptionalStopping

section OneStepProbes

variable {Ω : Type*} {n : ℕ}

/-- **One-step probe stopping time** `τ_{t, A}`:
given `t < n` and an `F_t`-measurable event `A`, stop at `t + 1` on `A` and at `t` on `A^c`. -/
noncomputable def oneStepProbe (F : FiniteFiltration Ω n) (t : Fin n) (A : Ω → Prop)
    (hA : F.IsMeasurableEvent t.castSucc A) : StoppingTime F where
  val := fun ω => if A ω then t.succ else t.castSucc
  measurable_le := by
    intro s ω₁ ω₂ hrel
    by_cases hlt : s.val < t.val
    · have hfalse : ∀ ω, ¬ ((if A ω then t.succ else t.castSucc) ≤ s) := by
        intro ω hle
        have hle' : (if A ω then t.succ else t.castSucc).val ≤ s.val := hle
        split_ifs at hle' <;> simp only [Fin.val_succ, Fin.val_castSucc] at hle' <;> omega
      simp [hfalse]
    · by_cases heq : s.val = t.val
      · have hs : s = t.castSucc := Fin.ext heq
        subst hs
        have hiff : ∀ ω, ((if A ω then t.succ else t.castSucc) ≤ t.castSucc) ↔ ¬ A ω := by
          intro ω
          by_cases h : A ω
          · have hnot : ¬ (t.succ ≤ t.castSucc) := by
              intro hle
              have hle' : t.succ.val ≤ t.castSucc.val := hle
              simp only [Fin.val_succ, Fin.val_castSucc] at hle'
              omega
            simp [h, hnot]
          · simp [h]
        dsimp only
        rw [hiff ω₁, hiff ω₂]
        exact not_congr (hA ω₁ ω₂ hrel)
      · have hgt : t.val + 1 ≤ s.val := by omega
        have htrue : ∀ ω, (if A ω then t.succ else t.castSucc) ≤ s := by
          intro ω
          change (if A ω then t.succ else t.castSucc).val ≤ s.val
          split_ifs <;> simp only [Fin.val_succ, Fin.val_castSucc] <;> omega
        simp [htrue]

/-- Pointwise increment identity for a one-step probe stopping time. -/
lemma stoppedValue_oneStepProbe_sub (F : FiniteFiltration Ω n) (X : Fin (n + 1) → Ω → ℝ)
    (t : Fin n) (A : Ω → Prop) (hA : F.IsMeasurableEvent t.castSucc A) (ω : Ω) :
    StoppingTime.stoppedValue X (oneStepProbe F t A hA) ω - X t.castSucc ω =
      ind A ω * (X t.succ ω - X t.castSucc ω) := by
  unfold StoppingTime.stoppedValue oneStepProbe ind
  by_cases h : A ω <;> simp [h]

/-- Expected increment identity for a one-step probe stopping time:
`E[X_{τ_{t,A}}] - E[X_t] = E[1_A * (X_{t+1} - X_t)]`. -/
theorem expect_oneStepProbe_sub [Fintype Ω] (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) (t : Fin n) (A : Ω → Prop) (hA : F.IsMeasurableEvent t.castSucc A) :
    P.expect (StoppingTime.stoppedValue X (oneStepProbe F t A hA)) - P.expect (X t.castSucc) =
      P.expect (fun ω => ind A ω * (X t.succ ω - X t.castSucc ω)) := by
  rw [← P.expect_sub]
  congr 1
  funext ω
  exact stoppedValue_oneStepProbe_sub F X t A hA ω

/-- Triangle-inequality bound isolating a single conditional increment via a one-step probe
and a constant stopping time:
`|E[1_A * (X_{t+1} - X_t)]| ≤ |E[X_{τ_{t,A}}] - E[X_0]| + |E[X_t] - E[X_0]|`. -/
theorem abs_expect_ind_increment_le_probes [Fintype Ω] (P : FiniteProbSpace Ω)
    (F : FiniteFiltration Ω n) (X : Fin (n + 1) → Ω → ℝ) (t : Fin n)
    (A : Ω → Prop) (hA : F.IsMeasurableEvent t.castSucc A) :
    |P.expect (fun ω => ind A ω * (X t.succ ω - X t.castSucc ω))| ≤
      |P.expect (StoppingTime.stoppedValue X (oneStepProbe F t A hA)) - P.expect (X 0)| +
      |P.expect (StoppingTime.stoppedValue X (StoppingTime.const F t.castSucc)) - P.expect (X 0)| := by
  rw [← expect_oneStepProbe_sub P F X t A hA]
  have hconst : StoppingTime.stoppedValue X (StoppingTime.const F t.castSucc) = X t.castSucc := rfl
  rw [hconst]
  have hsplit :
      P.expect (StoppingTime.stoppedValue X (oneStepProbe F t A hA)) - P.expect (X t.castSucc) =
      (P.expect (StoppingTime.stoppedValue X (oneStepProbe F t A hA)) - P.expect (X 0)) -
      (P.expect (X t.castSucc) - P.expect (X 0)) := by ring
  rw [hsplit]
  exact abs_sub _ _

/-- **Converse of the Discrete Optional Stopping Theorem (Martingales)**:
An adapted process `X` is a martingale iff `E[X_τ] = E[X_0]` for every stopping time `τ`. -/
theorem isMartingale_iff_optional_stopping [Fintype Ω] (P : FiniteProbSpace Ω)
    (F : FiniteFiltration Ω n) {X : Fin (n + 1) → Ω → ℝ} (hadapt : F.IsAdapted X) :
    IsMartingale P F X ↔
      ∀ τ : StoppingTime F, P.expect (StoppingTime.stoppedValue X τ) = P.expect (X 0) := by
  constructor
  · intro hM τ
    exact optional_stopping_martingale P hM τ
  · intro hopt
    refine ⟨hadapt, fun t A hA => ?_⟩
    have hprobe := hopt (oneStepProbe F t A hA)
    have hconst := hopt (StoppingTime.const F t.castSucc)
    have hconst' : P.expect (X t.castSucc) = P.expect (X 0) := hconst
    rw [← expect_oneStepProbe_sub P F X t A hA, hprobe, hconst', sub_self]

/-- **Converse of the Discrete Optional Stopping Theorem (Supermartingales)**:
An adapted process `X` is a supermartingale iff `E[X_τ] ≤ E[X_σ]` for all `σ ≤ τ`. -/
theorem isSupermartingale_iff_optional_stopping_pair [Fintype Ω] (P : FiniteProbSpace Ω)
    (F : FiniteFiltration Ω n) {X : Fin (n + 1) → Ω → ℝ} (hadapt : F.IsAdapted X) :
    IsSupermartingale P F X ↔
      ∀ (σ τ : StoppingTime F), (∀ ω, σ.val ω ≤ τ.val ω) →
        P.expect (StoppingTime.stoppedValue X τ) ≤ P.expect (StoppingTime.stoppedValue X σ) := by
  constructor
  · intro hS σ τ hle
    exact optional_stopping_supermartingale_pair P hS hle
  · intro hopt
    refine ⟨hadapt, fun t A hA => ?_⟩
    have hle : ∀ ω, (StoppingTime.const F t.castSucc).val ω ≤ (oneStepProbe F t A hA).val ω := by
      intro ω
      change t.castSucc ≤ if A ω then t.succ else t.castSucc
      split_ifs
      · exact Fin.le_of_lt t.castSucc_lt_succ
      · exact le_rfl
    have hcmp := hopt (StoppingTime.const F t.castSucc) (oneStepProbe F t A hA) hle
    rw [← expect_oneStepProbe_sub P F X t A hA]
    have hconst : StoppingTime.stoppedValue X (StoppingTime.const F t.castSucc) = X t.castSucc := rfl
    rw [hconst] at hcmp
    linarith

end OneStepProbes

end PracticalMartingales
