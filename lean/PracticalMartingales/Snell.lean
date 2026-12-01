import PracticalMartingales.OptionalStopping

/-!
# Discrete Snell Envelope and Optimal Stopping

This file formalizes the discrete-time Snell envelope via backward induction:
  `S_n = X_n`,
  `S_t = max(X_t, E[S_{t+1} | F_t])` for `t < n`.

Main results:
1. `snell_adapted`: `S` is adapted to `F`.
2. `snell_ge`: `X_t ≤ S_t` pointwise for all `t`.
3. `snell_isSupermartingale`: `S` is a supermartingale.
4. `expect_stoppedValue_le_expect_snell_zero`: `E[X_τ] ≤ E[S_0]` for EVERY stopping time `τ`.
5. `optimalStoppingTime`: `τ* = inf { t | S_t = X_t }` is a valid stopping time attaining
   `E[X_{τ*}] = E[S_0]` (`expect_stoppedValue_optimalStoppingTime`).
6. Lower Snell envelope `lowerSnell` and minimizing optimal stopping time attaining
   `inf_τ E[X_τ]`.
-/

namespace PracticalMartingales

open scoped BigOperators
open Classical

section SnellEnvelope

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- Auxiliary backward-induction helper for the Snell envelope, indexed by steps remaining `k = n - t`. -/
noncomputable def snellAux (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) : (k : ℕ) → k ≤ n → Ω → ℝ
  | 0, _, ω => X ⟨n, Nat.lt_succ_self n⟩ ω
  | k + 1, hk, ω =>
      let t : Fin (n + 1) := ⟨n - (k + 1), by omega⟩
      max (X t ω) (condExp P F t (snellAux P F X k (by omega)) ω)

/-- The discrete Snell envelope `S_t` of a process `X` on horizon `n`. -/
noncomputable def snell (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) (t : Fin (n + 1)) (ω : Ω) : ℝ :=
  snellAux P F X (n - t.val) (Nat.sub_le n t.val) ω

lemma snellAux_eq_of_eq (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ n) (h : k₁ = k₂) :
    snellAux P F X k₁ hk₁ = snellAux P F X k₂ hk₂ := by
  subst h
  rfl

/-- Terminal boundary condition of the Snell envelope: `S_n = X_n`. -/
theorem snell_last (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) (ω : Ω) :
    snell P F X (Fin.last n) ω = X (Fin.last n) ω := by
  unfold snell
  have hsub : n - (Fin.last n).val = 0 := by simp
  have haux := congrFun (snellAux_eq_of_eq P F X (Nat.sub_le n (Fin.last n).val) (Nat.zero_le n) hsub) ω
  rw [haux]
  rfl

/-- Backward Bellman recursion of the Snell envelope: `S_t = max(X_t, E[S_{t+1} | F_t])`. -/
theorem snell_castSucc (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) (t : Fin n) (ω : Ω) :
    snell P F X t.castSucc ω =
      max (X t.castSucc ω) (condExp P F t.castSucc (snell P F X t.succ) ω) := by
  unfold snell
  have hk : n - t.castSucc.val = (n - t.succ.val) + 1 := by
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  have hk_le : (n - t.succ.val) + 1 ≤ n := by
    simp only [Fin.val_succ]
    omega
  have haux := congrFun (snellAux_eq_of_eq P F X (Nat.sub_le n t.castSucc.val) hk_le hk) ω
  rw [haux]
  simp only [snellAux]
  have ht_eq : (⟨n - (n - t.succ.val + 1), by omega⟩ : Fin (n + 1)) = t.castSucc := by
    apply Fin.ext
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  rw [ht_eq]

/-- The Snell envelope dominates `X` pointwise at every time `t`. -/
theorem snell_ge (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) (t : Fin (n + 1)) (ω : Ω) :
    X t ω ≤ snell P F X t ω := by
  refine Fin.lastCases ?_ ?_ t
  · rw [snell_last]
  · intro s
    rw [snell_castSucc]
    exact le_max_left _ _

/-- The Snell envelope dominates its own one-step conditional expectation. -/
theorem snell_ge_condExp (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) (t : Fin n) (ω : Ω) :
    condExp P F t.castSucc (snell P F X t.succ) ω ≤ snell P F X t.castSucc ω := by
  rw [snell_castSucc]
  exact le_max_right _ _

/-- The Snell envelope of an adapted process is adapted. -/
theorem snell_adapted (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {X : Fin (n + 1) → Ω → ℝ} (hadapt : F.IsAdapted X) :
    F.IsAdapted (snell P F X) := by
  intro t
  refine Fin.lastCases ?_ ?_ t
  · have heq : snell P F X (Fin.last n) = X (Fin.last n) := funext (snell_last P F X)
    rw [heq]
    exact hadapt (Fin.last n)
  · intro s
    have heq : snell P F X s.castSucc =
        fun ω => max (X s.castSucc ω) (condExp P F s.castSucc (snell P F X s.succ) ω) :=
      funext (snell_castSucc P F X s)
    rw [heq]
    exact F.isMeasurable_max (hadapt s.castSucc) (condExp_measurable P F s.castSucc _)

/-- The Snell envelope is a supermartingale. -/
theorem snell_isSupermartingale (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {X : Fin (n + 1) → Ω → ℝ} (hadapt : F.IsAdapted X) :
    IsSupermartingale P F (snell P F X) := by
  rw [isSupermartingale_iff_condExp]
  exact ⟨snell_adapted P F hadapt, fun t ω _ => snell_ge_condExp P F X t ω⟩

/-- **Snell Upper Bound**: `E[X_τ] ≤ E[S_0]` for every stopping time `τ`. -/
theorem expect_stoppedValue_le_expect_snell_zero (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {X : Fin (n + 1) → Ω → ℝ} (hadapt : F.IsAdapted X) (τ : StoppingTime F) :
    P.expect (StoppingTime.stoppedValue X τ) ≤ P.expect (snell P F X 0) := by
  calc
    P.expect (StoppingTime.stoppedValue X τ)
        ≤ P.expect (StoppingTime.stoppedValue (snell P F X) τ) :=
          P.expect_mono fun ω => snell_ge P F X (τ.val ω) ω
    _ ≤ P.expect (snell P F X 0) :=
          optional_stopping_supermartingale P (snell_isSupermartingale P F hadapt) τ

/-- The set of times where the Snell envelope touches `X` is nonempty (contains `Fin.last n`). -/
private lemma contactSet_nonempty (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) (ω : Ω) :
    (Finset.univ.filter (fun t : Fin (n + 1) => snell P F X t ω = X t ω)).Nonempty :=
  ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, snell_last P F X ω⟩⟩

/-- **Optimal Stopping Time** `τ*(ω) = inf { t : S_t(ω) = X_t(ω) }`. -/
noncomputable def optimalStoppingTime (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {X : Fin (n + 1) → Ω → ℝ} (hadapt : F.IsAdapted X) : StoppingTime F where
  val := fun ω =>
    (Finset.univ.filter (fun t : Fin (n + 1) => snell P F X t ω = X t ω)).min'
      (contactSet_nonempty P F X ω)
  measurable_le := by
    intro t ω₁ ω₂ hrel
    have hchar : ∀ ω,
        ((Finset.univ.filter (fun s : Fin (n + 1) => snell P F X s ω = X s ω)).min'
          (contactSet_nonempty P F X ω) ≤ t) ↔
        ∃ s : Fin (n + 1), s ≤ t ∧ snell P F X s ω = X s ω := by
      intro ω
      constructor
      · intro hle
        refine ⟨_, hle, ?_⟩
        exact (Finset.mem_filter.mp (Finset.min'_mem _ (contactSet_nonempty P F X ω))).2
      · rintro ⟨s, hsle, hseq⟩
        have hmem : s ∈ Finset.univ.filter (fun u : Fin (n + 1) => snell P F X u ω = X u ω) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ s, hseq⟩
        exact le_trans (Finset.min'_le _ s hmem) hsle
    dsimp only
    rw [hchar ω₁, hchar ω₂]
    have hS := snell_adapted P F hadapt
    refine exists_congr fun s => and_congr_right fun hst => ?_
    rw [hS s ω₁ ω₂ (F.refines hst hrel), hadapt s ω₁ ω₂ (F.refines hst hrel)]

/-- At `τ*(ω)`, the Snell envelope coincides with `X`. -/
lemma snell_at_optimalStoppingTime (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {X : Fin (n + 1) → Ω → ℝ} (hadapt : F.IsAdapted X) (ω : Ω) :
    snell P F X ((optimalStoppingTime P F hadapt).val ω) ω =
      X ((optimalStoppingTime P F hadapt).val ω) ω :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (contactSet_nonempty P F X ω))).2

/-- Strictly before `τ*(ω)`, the Snell envelope does not touch `X`. -/
lemma snell_ne_of_lt_optimalStoppingTime (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {X : Fin (n + 1) → Ω → ℝ} (hadapt : F.IsAdapted X) {t : Fin (n + 1)} {ω : Ω}
    (hlt : t < (optimalStoppingTime P F hadapt).val ω) :
    snell P F X t ω ≠ X t ω := by
  intro heq
  have hmem : t ∈ Finset.univ.filter (fun u : Fin (n + 1) => snell P F X u ω = X u ω) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ t, heq⟩
  have hle : (optimalStoppingTime P F hadapt).val ω ≤ t := Finset.min'_le _ t hmem
  exact not_lt_of_ge hle hlt

/-- Strictly before `τ*(ω)`, the Snell envelope satisfies the martingale identity
`S_t(ω) = E[S_{t+1} | F_t](ω)`. -/
lemma snell_eq_condExp_of_lt_optimalStoppingTime (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {X : Fin (n + 1) → Ω → ℝ} (hadapt : F.IsAdapted X) {t : Fin n} {ω : Ω}
    (hlt : t.castSucc < (optimalStoppingTime P F hadapt).val ω) :
    snell P F X t.castSucc ω = condExp P F t.castSucc (snell P F X t.succ) ω := by
  have hne := snell_ne_of_lt_optimalStoppingTime P F hadapt hlt
  have hrec := snell_castSucc P F X t ω
  rcases max_choice (X t.castSucc ω) (condExp P F t.castSucc (snell P F X t.succ) ω) with h1 | h2
  · exact absurd (hrec.trans h1) hne
  · exact hrec.trans h2

/-- **Optimality of `τ*` (Discrete Snell Envelope Attainment)**:
The optimal stopping time `τ* = inf { t | S_t = X_t }` attains `E[X_{τ*}] = E[S_0]`. -/
theorem expect_stoppedValue_optimalStoppingTime (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {X : Fin (n + 1) → Ω → ℝ} (hadapt : F.IsAdapted X) :
    P.expect (StoppingTime.stoppedValue X (optimalStoppingTime P F hadapt)) =
      P.expect (snell P F X 0) := by
  let τ := optimalStoppingTime P F hadapt
  have hstop : StoppingTime.stoppedValue X τ = StoppingTime.stoppedValue (snell P F X) τ := by
    funext ω
    exact (snell_at_optimalStoppingTime P F hadapt ω).symm
  rw [hstop]
  have htel := expect_stoppedValue_sub_initial P (snell P F X) τ
  have hzero :
      (∑ t : Fin n,
        P.expect (fun ω =>
          ind (fun ω' => t.castSucc < τ.val ω') ω *
            (snell P F X t.succ ω - snell P F X t.castSucc ω))) = 0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    have hg : F.IsMeasurable t.castSucc (ind (fun ω' => t.castSucc < τ.val ω')) :=
      F.isMeasurableEvent_ind (τ.measurable_gt t.castSucc)
    have hsplit :
        P.expect (fun ω =>
          ind (fun ω' => t.castSucc < τ.val ω') ω *
            (snell P F X t.succ ω - snell P F X t.castSucc ω)) =
        P.expect (fun ω =>
          ind (fun ω' => t.castSucc < τ.val ω') ω * snell P F X t.succ ω) -
        P.expect (fun ω =>
          ind (fun ω' => t.castSucc < τ.val ω') ω * snell P F X t.castSucc ω) := by
      rw [← P.expect_sub]
      congr 1; funext ω; ring
    rw [hsplit, ← expect_mul_condExp P F hg (snell P F X t.succ), ← P.expect_sub]
    have hpt : (fun ω =>
        ind (fun ω' => t.castSucc < τ.val ω') ω * condExp P F t.castSucc (snell P F X t.succ) ω -
        ind (fun ω' => t.castSucc < τ.val ω') ω * snell P F X t.castSucc ω) = (fun _ => 0) := by
      funext ω
      by_cases hlt : t.castSucc < τ.val ω
      · simp only [ind, hlt, ↓reduceIte, one_mul]
        rw [snell_eq_condExp_of_lt_optimalStoppingTime P F hadapt hlt, sub_self]
      · simp only [ind, hlt, ↓reduceIte, zero_mul, sub_self]
    rw [hpt, P.expect_zero]
  linarith

/-- **Lower Snell Envelope** `L_t = -S_t(-X)`, characterizing `inf_τ E[X_τ]`. -/
noncomputable def lowerSnell (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) (t : Fin (n + 1)) (ω : Ω) : ℝ :=
  -snell P F (fun s ω' => -X s ω') t ω

omit [Fintype Ω] in
lemma isAdapted_neg {F : FiniteFiltration Ω n} {X : Fin (n + 1) → Ω → ℝ}
    (hadapt : F.IsAdapted X) : F.IsAdapted (fun s ω => -X s ω) :=
  fun s ω₁ ω₂ hrel => congrArg Neg.neg (hadapt s ω₁ ω₂ hrel)

/-- **Lower Snell Bound**: `E[L_0] ≤ E[X_τ]` for every stopping time `τ`. -/
theorem expect_lowerSnell_zero_le_expect_stoppedValue (P : FiniteProbSpace Ω)
    (F : FiniteFiltration Ω n) {X : Fin (n + 1) → Ω → ℝ} (hadapt : F.IsAdapted X)
    (τ : StoppingTime F) :
    P.expect (lowerSnell P F X 0) ≤ P.expect (StoppingTime.stoppedValue X τ) := by
  have hneg := expect_stoppedValue_le_expect_snell_zero P F (isAdapted_neg hadapt) τ
  have h1 : P.expect (StoppingTime.stoppedValue (fun s ω => -X s ω) τ) =
      -P.expect (StoppingTime.stoppedValue X τ) := by
    rw [← P.expect_neg]; rfl
  have h2 : P.expect (lowerSnell P F X 0) = -P.expect (snell P F (fun s ω => -X s ω) 0) := by
    rw [← P.expect_neg]; rfl
  linarith

/-- **Lower Snell Attainment**: there exists a stopping time `τ_*` attaining `E[X_{τ_*}] = E[L_0]`. -/
theorem exists_minimizing_stoppingTime (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {X : Fin (n + 1) → Ω → ℝ} (hadapt : F.IsAdapted X) :
    ∃ τ : StoppingTime F,
      P.expect (StoppingTime.stoppedValue X τ) = P.expect (lowerSnell P F X 0) := by
  refine ⟨optimalStoppingTime P F (isAdapted_neg hadapt), ?_⟩
  have hopt := expect_stoppedValue_optimalStoppingTime P F (isAdapted_neg hadapt)
  have h1 : P.expect (StoppingTime.stoppedValue (fun s ω => -X s ω)
      (optimalStoppingTime P F (isAdapted_neg hadapt))) =
      -P.expect (StoppingTime.stoppedValue X (optimalStoppingTime P F (isAdapted_neg hadapt))) := by
    rw [← P.expect_neg]; rfl
  have h2 : P.expect (lowerSnell P F X 0) = -P.expect (snell P F (fun s ω => -X s ω) 0) := by
    rw [← P.expect_neg]; rfl
  linarith

end SnellEnvelope

end PracticalMartingales
