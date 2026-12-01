import PracticalMartingales.Snell

/-!
# Doob Decomposition, Drift-vs-Stopping-Gap Inequalities, and Polynomial Checklist Certification

This file establishes:
1. **Discrete Doob Decomposition**: Every adapted process `X` decomposes as `X = M + A`,
   where `M` is a martingale (`doobMartingale_isMartingale`) and `A` is predictable with `A_0 = 0`
   (`doobPredictable_predictable`).
2. **Total Predictable L¹ Drift vs. Stopping Gap**:
   - `abs_expect_stoppedValue_sub_initial_le_drift`: `|E[X_τ] - E[X_0]| ≤ D_1(X)` for every `τ`.
   - `expect_abs_doobDriftStep_eq_probe_diff`: `E[|E[Δ_t | F_t]|] = E[X_{τ_{t, A^+}}] - E[X_{τ_{t, A^-}}]`.
   - `totalPredictableDrift_le_n_mul_snell_range`: `D_1(X) ≤ n * (E[S_0] - E[L_0])`.
   - `totalPredictableDrift_le_two_n_mul_eps`: if `∀ τ, |E[X_τ] - E[X_0]| ≤ ε`, then `D_1(X) ≤ 2 n ε`.
   - `exists_martingale_dist_le_drift`: `∃ M` martingale with `E[max_t |X_t - M_t|] ≤ D_1(X)`.
3. **Polynomial Partition-Checklist Certification Theorem**:
   Given a family of `M`-cell `F_t`-measurable partitions `part : Fin n → Ω → Fin M`:
   - `partition_checklist_bound`: if the `O(n M)` one-step probe checklist
     `{const_t : t < n} ∪ {τ_{t, cell(t, j)}}` satisfies `|E[X_T] - E[X_0]| ≤ ε`, then EVERY
     partition-measurable stopping time `τ` satisfies `|E[X_τ] - E[X_0]| ≤ 2 n M ε`.
   - `partition_checklist_bound_sharp`: if `M ≥ 2` and all `n + 1` constant times `const_t`
     (`t ≤ n`) plus all `n M` probes `τ_{t, cell(t, j)}` satisfy `|E[X_T] - E[X_0]| ≤ ε`,
     then EVERY partition-measurable stopping time `τ` satisfies `|E[X_τ] - E[X_0]| ≤ n M ε`.
-/

namespace PracticalMartingales

open scoped BigOperators
open Classical

section DoobDecomposition

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- One-step predictable drift `d_t = E[X_{t+1} - X_t | F_t]`. -/
noncomputable def doobDriftStep (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) (t : Fin n) (ω : Ω) : ℝ :=
  condExp P F t.castSucc (fun ω' => X t.succ ω' - X t.castSucc ω') ω

lemma doobDriftStep_measurable (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) (t : Fin n) :
    F.IsMeasurable t.castSucc (doobDriftStep P F X t) :=
  condExp_measurable P F t.castSucc _

/-- The predictable drift process `A_t = ∑_{s < t} E[X_{s+1} - X_s | F_s]`. -/
noncomputable def doobPredictable (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) (t : Fin (n + 1)) (ω : Ω) : ℝ :=
  ∑ s : Fin n, if s.castSucc < t then doobDriftStep P F X s ω else 0

/-- The martingale part `M_t = X_t - A_t` of the Doob decomposition. -/
noncomputable def doobMartingale (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) (t : Fin (n + 1)) (ω : Ω) : ℝ :=
  X t ω - doobPredictable P F X t ω

theorem doob_decomp (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) (t : Fin (n + 1)) (ω : Ω) :
    X t ω = doobMartingale P F X t ω + doobPredictable P F X t ω := by
  unfold doobMartingale
  ring

@[simp]
theorem doobPredictable_zero (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) (ω : Ω) :
    doobPredictable P F X 0 ω = 0 := by
  unfold doobPredictable
  simp

@[simp]
theorem doobMartingale_zero (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) (ω : Ω) :
    doobMartingale P F X 0 ω = X 0 ω := by
  unfold doobMartingale
  rw [doobPredictable_zero, sub_zero]

/-- Increment of the predictable part: `A_{t+1} - A_t = E[X_{t+1} - X_t | F_t]`. -/
theorem doobPredictable_succ_sub (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) (t : Fin n) (ω : Ω) :
    doobPredictable P F X t.succ ω - doobPredictable P F X t.castSucc ω =
      doobDriftStep P F X t ω := by
  unfold doobPredictable
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ t)]
  rw [← Finset.sum_erase_add (s := Finset.univ)
    (f := fun s : Fin n => if s.castSucc < t.castSucc then doobDriftStep P F X s ω else 0)
    (a := t) (Finset.mem_univ t)]
  have h1 : t.castSucc < t.succ := t.castSucc_lt_succ
  have h2 : ¬ (t.castSucc < t.castSucc) := lt_irrefl _
  simp only [h1, h2, ↓reduceIte, add_zero]
  have hcongr :
      (∑ s ∈ Finset.univ.erase t, if s.castSucc < t.succ then doobDriftStep P F X s ω else 0) =
      (∑ s ∈ Finset.univ.erase t, if s.castSucc < t.castSucc then doobDriftStep P F X s ω else 0) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    have hne : s.val ≠ t.val := fun heq => (Finset.mem_erase.mp hs).1 (Fin.ext heq)
    have hiff : s.castSucc < t.succ ↔ s.castSucc < t.castSucc := by
      change s.val < t.val + 1 ↔ s.val < t.val
      omega
    by_cases h : s.castSucc < t.castSucc
    · simp [h, hiff.mpr h]
    · simp [h, mt hiff.mp h]
  rw [hcongr]
  ring

/-- Predictability of `A`: `A_{t+1}` is `F_t`-measurable for every `t < n`. -/
theorem doobPredictable_predictable (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) (t : Fin n) :
    F.IsMeasurable t.castSucc (doobPredictable P F X t.succ) := by
  intro ω₁ ω₂ hrel
  unfold doobPredictable
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : s.castSucc < t.succ
  · simp only [h, ↓reduceIte]
    have hle : s.castSucc ≤ t.castSucc := by
      change s.val ≤ t.val
      have h' : s.val < t.val + 1 := h
      omega
    exact doobDriftStep_measurable P F X s ω₁ ω₂ (F.refines hle hrel)
  · simp only [h, ↓reduceIte]

/-- Adaptedness of the predictable part `A`. -/
theorem doobPredictable_adapted (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) :
    F.IsAdapted (doobPredictable P F X) := by
  intro t
  refine Fin.cases ?_ ?_ t
  · intro ω₁ ω₂ _
    simp [doobPredictable_zero]
  · intro s
    exact F.isMeasurable_mono (Fin.le_of_lt s.castSucc_lt_succ) (doobPredictable_predictable P F X s)

/-- The Doob martingale part `M = X - A` is a true martingale! -/
theorem doobMartingale_isMartingale (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {X : Fin (n + 1) → Ω → ℝ} (hadapt : F.IsAdapted X) :
    IsMartingale P F (doobMartingale P F X) := by
  refine ⟨fun t => F.isMeasurable_sub (hadapt t) (doobPredictable_adapted P F X t), ?_⟩
  intro t A hA
  have hinc : ∀ ω, doobMartingale P F X t.succ ω - doobMartingale P F X t.castSucc ω =
      (X t.succ ω - X t.castSucc ω) - doobDriftStep P F X t ω := by
    intro ω
    unfold doobMartingale
    have hAinc := doobPredictable_succ_sub P F X t ω
    linarith
  have hsplit :
      P.expect (fun ω => ind A ω * (doobMartingale P F X t.succ ω - doobMartingale P F X t.castSucc ω)) =
      P.expect (fun ω => ind A ω * (X t.succ ω - X t.castSucc ω)) -
      P.expect (fun ω => ind A ω * doobDriftStep P F X t ω) := by
    rw [← P.expect_sub]
    congr 1; funext ω; rw [hinc ω]; ring
  rw [hsplit]
  have hce := expect_mul_condExp P F (F.isMeasurableEvent_ind hA) (fun ω => X t.succ ω - X t.castSucc ω)
  change P.expect (fun ω => ind A ω * (X t.succ ω - X t.castSucc ω)) -
      P.expect (fun ω => ind A ω * condExp P F t.castSucc (fun ω' => X t.succ ω' - X t.castSucc ω') ω) = 0
  rw [hce, sub_self]

/-- Total predictable L¹ drift `D_1(X) = ∑_{t < n} E[|E[X_{t+1} - X_t | F_t]|]`. -/
noncomputable def totalPredictableDrift (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) : ℝ :=
  ∑ t : Fin n, P.expect (fun ω => |doobDriftStep P F X t ω|)

/-- **Stopping Gap Bounded by Total Predictable L¹ Drift**:
For EVERY stopping time `τ`, `|E[X_τ] - E[X_0]| ≤ D_1(X)`. -/
theorem abs_expect_stoppedValue_sub_initial_le_drift (P : FiniteProbSpace Ω)
    (F : FiniteFiltration Ω n) (X : Fin (n + 1) → Ω → ℝ) (τ : StoppingTime F) :
    |P.expect (StoppingTime.stoppedValue X τ) - P.expect (X 0)| ≤
      totalPredictableDrift P F X := by
  rw [expect_stoppedValue_sub_initial P X τ]
  unfold totalPredictableDrift
  calc
    |∑ t : Fin n,
        P.expect (fun ω => ind (fun ω' => t.castSucc < τ.val ω') ω * (X t.succ ω - X t.castSucc ω))|
        ≤ ∑ t : Fin n,
          |P.expect (fun ω => ind (fun ω' => t.castSucc < τ.val ω') ω * (X t.succ ω - X t.castSucc ω))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t : Fin n, P.expect (fun ω => |doobDriftStep P F X t ω|) := by
          refine Finset.sum_le_sum fun t _ => ?_
          have hce := expect_mul_condExp P F
            (F.isMeasurableEvent_ind (τ.measurable_gt t.castSucc))
            (fun ω => X t.succ ω - X t.castSucc ω)
          rw [← hce]
          calc
            |P.expect (fun ω => ind (fun ω' => t.castSucc < τ.val ω') ω * doobDriftStep P F X t ω)|
                ≤ P.expect (fun ω => |ind (fun ω' => t.castSucc < τ.val ω') ω * doobDriftStep P F X t ω|) :=
                  P.abs_expect_le_expect_abs _
            _ ≤ P.expect (fun ω => |doobDriftStep P F X t ω|) := by
                  refine P.expect_mono fun ω => ?_
                  rw [abs_mul, abs_of_nonneg (ind_nonneg _ ω)]
                  exact mul_le_of_le_one_left (abs_nonneg _) (ind_le_one _ ω)

/-- **Exact One-Step L¹ Drift Identity via Two One-Step Probes**:
For each `t < n`, `E[|d_t|] = E[X_{τ_{t, A^+}}] - E[X_{τ_{t, A^-}}]`, where
`A^+ = {d_t ≥ 0}` and `A^- = {d_t < 0}` (the `E[X_t]` terms cancel identically!). -/
theorem expect_abs_doobDriftStep_eq_probe_diff (P : FiniteProbSpace Ω)
    (F : FiniteFiltration Ω n) (X : Fin (n + 1) → Ω → ℝ) (t : Fin n) :
    let hpos : F.IsMeasurableEvent t.castSucc (fun ω => 0 ≤ doobDriftStep P F X t ω) :=
      F.isMeasurableEvent_le (F.isMeasurable_const t.castSucc 0) (doobDriftStep_measurable P F X t)
    let hneg : F.IsMeasurableEvent t.castSucc (fun ω => doobDriftStep P F X t ω < 0) :=
      F.isMeasurableEvent_lt (doobDriftStep_measurable P F X t) (F.isMeasurable_const t.castSucc 0)
    P.expect (fun ω => |doobDriftStep P F X t ω|) =
      P.expect (StoppingTime.stoppedValue X (oneStepProbe F t _ hpos)) -
      P.expect (StoppingTime.stoppedValue X (oneStepProbe F t _ hneg)) := by
  intro hpos hneg
  have hp := expect_oneStepProbe_sub P F X t _ hpos
  have hn := expect_oneStepProbe_sub P F X t _ hneg
  have hdiff :
      P.expect (StoppingTime.stoppedValue X (oneStepProbe F t _ hpos)) -
        P.expect (StoppingTime.stoppedValue X (oneStepProbe F t _ hneg)) =
      P.expect (fun ω => ind (fun ω' => 0 ≤ doobDriftStep P F X t ω') ω * (X t.succ ω - X t.castSucc ω)) -
        P.expect (fun ω => ind (fun ω' => doobDriftStep P F X t ω' < 0) ω * (X t.succ ω - X t.castSucc ω)) := by
    linarith
  rw [hdiff]
  rw [← expect_mul_condExp P F (F.isMeasurableEvent_ind hpos) (fun ω => X t.succ ω - X t.castSucc ω)]
  rw [← expect_mul_condExp P F (F.isMeasurableEvent_ind hneg) (fun ω => X t.succ ω - X t.castSucc ω)]
  rw [← P.expect_sub]
  congr 1
  funext ω
  change |doobDriftStep P F X t ω| =
    ind (fun ω' => 0 ≤ doobDriftStep P F X t ω') ω * doobDriftStep P F X t ω -
    ind (fun ω' => doobDriftStep P F X t ω' < 0) ω * doobDriftStep P F X t ω
  by_cases h : 0 ≤ doobDriftStep P F X t ω
  · have hlt : ¬ (doobDriftStep P F X t ω < 0) := not_lt_of_ge h
    simp only [ind, h, hlt, ↓reduceIte, one_mul, zero_mul, sub_zero, abs_of_nonneg h]
  · have hlt : doobDriftStep P F X t ω < 0 := lt_of_not_ge h
    simp only [ind, h, hlt, ↓reduceIte, one_mul, zero_mul, zero_sub, abs_of_neg hlt]

/-- **Sharp Drift-vs-Snell-Range Inequality**:
`D_1(X) ≤ n * (E[S_0] - E[L_0])`.
This bound is tight (attained with equality by alternating ±δ processes). -/
theorem totalPredictableDrift_le_n_mul_snell_range (P : FiniteProbSpace Ω)
    (F : FiniteFiltration Ω n) {X : Fin (n + 1) → Ω → ℝ} (hadapt : F.IsAdapted X) :
    totalPredictableDrift P F X ≤
      (n : ℝ) * (P.expect (snell P F X 0) - P.expect (lowerSnell P F X 0)) := by
  unfold totalPredictableDrift
  calc
    ∑ t : Fin n, P.expect (fun ω => |doobDriftStep P F X t ω|)
        ≤ ∑ _t : Fin n, (P.expect (snell P F X 0) - P.expect (lowerSnell P F X 0)) := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [expect_abs_doobDriftStep_eq_probe_diff P F X t]
          have hpos : F.IsMeasurableEvent t.castSucc (fun ω => 0 ≤ doobDriftStep P F X t ω) :=
            F.isMeasurableEvent_le (F.isMeasurable_const t.castSucc 0) (doobDriftStep_measurable P F X t)
          have hneg : F.IsMeasurableEvent t.castSucc (fun ω => doobDriftStep P F X t ω < 0) :=
            F.isMeasurableEvent_lt (doobDriftStep_measurable P F X t) (F.isMeasurable_const t.castSucc 0)
          have hup := expect_stoppedValue_le_expect_snell_zero P F hadapt (oneStepProbe F t _ hpos)
          have hlo := expect_lowerSnell_zero_le_expect_stoppedValue P F hadapt (oneStepProbe F t _ hneg)
          linarith
    _ = (n : ℝ) * (P.expect (snell P F X 0) - P.expect (lowerSnell P F X 0)) := by
          simp
          ring

/-- **Sharp Drift-vs-Two-Sided-Gap Inequality**:
If `|E[X_τ] - E[X_0]| ≤ ε` for every stopping time `τ`, then `D_1(X) ≤ 2 * n * ε`. -/
theorem totalPredictableDrift_le_two_n_mul_eps (P : FiniteProbSpace Ω)
    (F : FiniteFiltration Ω n) (X : Fin (n + 1) → Ω → ℝ) {ε : ℝ}
    (hgap : ∀ τ : StoppingTime F, |P.expect (StoppingTime.stoppedValue X τ) - P.expect (X 0)| ≤ ε) :
    totalPredictableDrift P F X ≤ 2 * (n : ℝ) * ε := by
  unfold totalPredictableDrift
  calc
    ∑ t : Fin n, P.expect (fun ω => |doobDriftStep P F X t ω|)
        ≤ ∑ _t : Fin n, (2 * ε) := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [expect_abs_doobDriftStep_eq_probe_diff P F X t]
          have hpos : F.IsMeasurableEvent t.castSucc (fun ω => 0 ≤ doobDriftStep P F X t ω) :=
            F.isMeasurableEvent_le (F.isMeasurable_const t.castSucc 0) (doobDriftStep_measurable P F X t)
          have hneg : F.IsMeasurableEvent t.castSucc (fun ω => doobDriftStep P F X t ω < 0) :=
            F.isMeasurableEvent_lt (doobDriftStep_measurable P F X t) (F.isMeasurable_const t.castSucc 0)
          have h1 := (abs_le.mp (hgap (oneStepProbe F t _ hpos))).2
          have h2 := (abs_le.mp (hgap (oneStepProbe F t _ hneg))).1
          linarith
    _ = 2 * (n : ℝ) * ε := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring

/-- **Distance to the Set of True Martingales via Doob Decomposition**:
For every adapted process `X`, there exists a true martingale `M` (namely `doobMartingale P F X`)
such that `E[max_{t ≤ n} |X_t - M_t|] ≤ D_1(X)`. -/
theorem exists_martingale_dist_le_drift (P : FiniteProbSpace Ω)
    (F : FiniteFiltration Ω n) {X : Fin (n + 1) → Ω → ℝ} (hadapt : F.IsAdapted X) :
    ∃ M : Fin (n + 1) → Ω → ℝ,
      IsMartingale P F M ∧
        P.expect (fun ω =>
          (Finset.univ : Finset (Fin (n + 1))).sup' Finset.univ_nonempty
            (fun t => |X t ω - M t ω|)) ≤
        totalPredictableDrift P F X := by
  refine ⟨doobMartingale P F X, doobMartingale_isMartingale P F hadapt, ?_⟩
  unfold totalPredictableDrift
  rw [← P.expect_sum]
  refine P.expect_mono fun ω => ?_
  refine Finset.sup'_le _ _ fun t _ => ?_
  have hdiff : X t ω - doobMartingale P F X t ω = doobPredictable P F X t ω := by
    unfold doobMartingale; ring
  rw [hdiff]
  unfold doobPredictable
  calc
    |∑ s : Fin n, if s.castSucc < t then doobDriftStep P F X s ω else 0|
        ≤ ∑ s : Fin n, |if s.castSucc < t then doobDriftStep P F X s ω else 0| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s : Fin n, |doobDriftStep P F X s ω| := by
          refine Finset.sum_le_sum fun s _ => ?_
          split_ifs
          · exact le_rfl
          · simp [abs_nonneg]

end DoobDecomposition

section PartitionChecklist

variable {Ω : Type*} [Fintype Ω] {n M : ℕ}

/-- A stopping time `τ` is measurable with respect to a partition family `part : Fin n → Ω → Fin M`
if at every step `t < n`, the continuation event `{τ > t}` is constant on each partition cell. -/
def IsPartitionMeasurable {F : FiniteFiltration Ω n} (part : Fin n → Ω → Fin M)
    (τ : StoppingTime F) : Prop :=
  ∀ (t : Fin n) (ω₁ ω₂ : Ω), part t ω₁ = part t ω₂ →
    (t.castSucc < τ.val ω₁ ↔ t.castSucc < τ.val ω₂)

/-- Indicator decomposition of a partition-measurable continuation event `{τ > t}` as a sum over
the active cells `S_t ⊆ Fin M`. -/
lemma ind_continuation_eq_sum_cells {F : FiniteFiltration Ω n}
    (part : Fin n → Ω → Fin M) (τ : StoppingTime F) (hτ : IsPartitionMeasurable part τ)
    (t : Fin n) (ω : Ω) :
    let active : Finset (Fin M) :=
      Finset.univ.filter (fun j : Fin M => ∃ ω' : Ω, part t ω' = j ∧ t.castSucc < τ.val ω')
    ind (fun ω' => t.castSucc < τ.val ω') ω =
      ∑ j ∈ active, ind (fun ω' => part t ω' = j) ω := by
  intro active
  by_cases hgt : t.castSucc < τ.val ω
  · have hmem : part t ω ∈ active :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨ω, rfl, hgt⟩⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    have hself : ind (fun ω' => part t ω' = part t ω) ω = 1 := ind_of_pos rfl
    have hrest : ∑ j ∈ active.erase (part t ω), ind (fun ω' => part t ω' = j) ω = 0 :=
      Finset.sum_eq_zero fun j hj => ind_of_neg (Finset.mem_erase.mp hj).1.symm
    rw [hself, hrest, add_zero]
    exact ind_of_pos (A := fun ω' => t.castSucc < τ.val ω') hgt
  · have hrest : ∑ j ∈ active, ind (fun ω' => part t ω' = j) ω = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne : part t ω ≠ j := by
        intro heq
        rcases (Finset.mem_filter.mp hj).2 with ⟨ω', hω', hgt'⟩
        have hsame : part t ω = part t ω' := heq.trans hω'.symm
        exact hgt ((hτ t ω ω' hsame).mpr hgt')
      exact ind_of_neg hne
    rw [hrest]
    exact ind_of_neg (A := fun ω' => t.castSucc < τ.val ω') hgt

/-- **Polynomial Partition-Checklist Certification Theorem (`2 n M ε` bound)**:
If the `O(n M)` one-step probe checklist
  `{const_t : t < n} ∪ {τ_{t, cell(t, j)} : t < n, j < M}`
has optional-stopping violation at most `ε`, then EVERY partition-measurable stopping time `τ`
satisfies `|E[X_τ] - E[X_0]| ≤ 2 * n * M * ε`. -/
theorem partition_checklist_bound (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) (part : Fin n → Ω → Fin M)
    (hpart : ∀ (t : Fin n) (j : Fin M), F.IsMeasurableEvent t.castSucc (fun ω => part t ω = j))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hconst : ∀ t : Fin n,
      |P.expect (StoppingTime.stoppedValue X (StoppingTime.const F t.castSucc)) - P.expect (X 0)| ≤ ε)
    (hprobe : ∀ (t : Fin n) (j : Fin M),
      |P.expect (StoppingTime.stoppedValue X (oneStepProbe F t (fun ω => part t ω = j) (hpart t j))) -
        P.expect (X 0)| ≤ ε)
    (τ : StoppingTime F) (hτ : IsPartitionMeasurable part τ) :
    |P.expect (StoppingTime.stoppedValue X τ) - P.expect (X 0)| ≤
      2 * (n : ℝ) * (M : ℝ) * ε := by
  rw [expect_stoppedValue_sub_initial P X τ]
  calc
    |∑ t : Fin n,
        P.expect (fun ω => ind (fun ω' => t.castSucc < τ.val ω') ω * (X t.succ ω - X t.castSucc ω))|
        ≤ ∑ t : Fin n,
          |P.expect (fun ω => ind (fun ω' => t.castSucc < τ.val ω') ω * (X t.succ ω - X t.castSucc ω))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t : Fin n, (2 * (M : ℝ) * ε) := by
          refine Finset.sum_le_sum fun t _ => ?_
          let active : Finset (Fin M) :=
            Finset.univ.filter (fun j : Fin M => ∃ ω' : Ω, part t ω' = j ∧ t.castSucc < τ.val ω')
          have hstep :
              P.expect (fun ω => ind (fun ω' => t.castSucc < τ.val ω') ω * (X t.succ ω - X t.castSucc ω)) =
              ∑ j ∈ active,
                P.expect (fun ω => ind (fun ω' => part t ω' = j) ω * (X t.succ ω - X t.castSucc ω)) := by
            rw [← P.expect_sum]
            congr 1; funext ω
            rw [ind_continuation_eq_sum_cells part τ hτ t ω, Finset.sum_mul]
          rw [hstep]
          calc
            |∑ j ∈ active,
                P.expect (fun ω => ind (fun ω' => part t ω' = j) ω * (X t.succ ω - X t.castSucc ω))|
                ≤ ∑ j ∈ active,
                  |P.expect (fun ω => ind (fun ω' => part t ω' = j) ω * (X t.succ ω - X t.castSucc ω))| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j ∈ active, (2 * ε) := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  have htri := abs_expect_ind_increment_le_probes P F X t (fun ω => part t ω = j) (hpart t j)
                  linarith [hprobe t j, hconst t]
            _ = (active.card : ℝ) * (2 * ε) := by
                  simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (M : ℝ) * (2 * ε) := by
                  have hcard : active.card ≤ M := by
                    calc active.card ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_univ _
                    _ = M := Fintype.card_fin M
                  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by linarith)
            _ = 2 * (M : ℝ) * ε := by ring
    _ = 2 * (n : ℝ) * (M : ℝ) * ε := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring

/-- **Sharpened Polynomial Partition-Checklist Certification Theorem (`n M ε` bound for `M ≥ 2`)**:
Using complement duality (taking the smaller of `active` and `activeᶜ` at each step `t`),
when all `n + 1` constant stopping times `const_t` (`t ≤ n`) and all `n M` one-step cell probes
have violation `≤ ε`, EVERY partition-measurable stopping time `τ` satisfies
`|E[X_τ] - E[X_0]| ≤ n * M * ε`. -/
theorem partition_checklist_bound_sharp (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) (part : Fin n → Ω → Fin M)
    (hpart : ∀ (t : Fin n) (j : Fin M), F.IsMeasurableEvent t.castSucc (fun ω => part t ω = j))
    (hM : 2 ≤ M) {ε : ℝ} (hε : 0 ≤ ε)
    (hconst : ∀ t : Fin (n + 1),
      |P.expect (StoppingTime.stoppedValue X (StoppingTime.const F t)) - P.expect (X 0)| ≤ ε)
    (hprobe : ∀ (t : Fin n) (j : Fin M),
      |P.expect (StoppingTime.stoppedValue X (oneStepProbe F t (fun ω => part t ω = j) (hpart t j))) -
        P.expect (X 0)| ≤ ε)
    (τ : StoppingTime F) (hτ : IsPartitionMeasurable part τ) :
    |P.expect (StoppingTime.stoppedValue X τ) - P.expect (X 0)| ≤
      (n : ℝ) * (M : ℝ) * ε := by
  rw [expect_stoppedValue_sub_initial P X τ]
  calc
    |∑ t : Fin n,
        P.expect (fun ω => ind (fun ω' => t.castSucc < τ.val ω') ω * (X t.succ ω - X t.castSucc ω))|
        ≤ ∑ t : Fin n,
          |P.expect (fun ω => ind (fun ω' => t.castSucc < τ.val ω') ω * (X t.succ ω - X t.castSucc ω))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t : Fin n, ((M : ℝ) * ε) := by
          refine Finset.sum_le_sum fun t _ => ?_
          let active : Finset (Fin M) :=
            Finset.univ.filter (fun j : Fin M => ∃ ω' : Ω, part t ω' = j ∧ t.castSucc < τ.val ω')
          by_cases hhalf : 2 * active.card ≤ M
          · -- Direct sum over `active` (size ≤ M / 2)
            have hstep :
                P.expect (fun ω => ind (fun ω' => t.castSucc < τ.val ω') ω * (X t.succ ω - X t.castSucc ω)) =
                ∑ j ∈ active,
                  P.expect (fun ω => ind (fun ω' => part t ω' = j) ω * (X t.succ ω - X t.castSucc ω)) := by
              rw [← P.expect_sum]
              congr 1; funext ω
              rw [ind_continuation_eq_sum_cells part τ hτ t ω, Finset.sum_mul]
            rw [hstep]
            calc
              |∑ j ∈ active,
                  P.expect (fun ω => ind (fun ω' => part t ω' = j) ω * (X t.succ ω - X t.castSucc ω))|
                  ≤ ∑ j ∈ active,
                    |P.expect (fun ω => ind (fun ω' => part t ω' = j) ω * (X t.succ ω - X t.castSucc ω))| :=
                    Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _j ∈ active, (2 * ε) := by
                    refine Finset.sum_le_sum fun j _ => ?_
                    have htri := abs_expect_ind_increment_le_probes P F X t (fun ω => part t ω = j) (hpart t j)
                    linarith [hprobe t j, hconst t.castSucc]
              _ = (2 * active.card : ℕ) * ε := by
                    simp [Finset.sum_const, nsmul_eq_mul]
                    ring
              _ ≤ (M : ℝ) * ε := by
                    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hhalf) hε
          · -- Complement sum over `inactive = activeᶜ` (size ≤ M / 2)
            let inactive : Finset (Fin M) := activeᶜ
            have hcard_add : active.card + inactive.card = M := by
              rw [Finset.card_add_card_compl, Fintype.card_fin]
            have hcomp_half : 2 * inactive.card ≤ M := by omega
            have hind_comp : ∀ ω : Ω,
                ind (fun ω' => t.castSucc < τ.val ω') ω =
                  1 - ∑ j ∈ inactive, ind (fun ω' => part t ω' = j) ω := by
              intro ω
              have hall : ∑ j : Fin M, ind (fun ω' => part t ω' = j) ω = 1 := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (part t ω))]
                have hself : ind (fun ω' => part t ω' = part t ω) ω = 1 := ind_of_pos rfl
                have hrest : ∑ j ∈ Finset.univ.erase (part t ω), ind (fun ω' => part t ω' = j) ω = 0 :=
                  Finset.sum_eq_zero fun j hj => ind_of_neg (Finset.mem_erase.mp hj).1.symm
                rw [hself, hrest, add_zero]
              have hsplit : ∑ j ∈ active, ind (fun ω' => part t ω' = j) ω +
                  ∑ j ∈ inactive, ind (fun ω' => part t ω' = j) ω = 1 := by
                rw [Finset.sum_add_sum_compl, hall]
              rw [ind_continuation_eq_sum_cells part τ hτ t ω]
              linarith
            have hstep :
                P.expect (fun ω => ind (fun ω' => t.castSucc < τ.val ω') ω * (X t.succ ω - X t.castSucc ω)) =
                (P.expect (X t.succ) - P.expect (X t.castSucc)) -
                  ∑ j ∈ inactive,
                    P.expect (fun ω => ind (fun ω' => part t ω' = j) ω * (X t.succ ω - X t.castSucc ω)) := by
              rw [← P.expect_sub, ← P.expect_sum, ← P.expect_sub]
              congr 1; funext ω
              rw [hind_comp ω, sub_mul, one_mul, Finset.sum_mul]
            -- Rewrite in terms of deviations `δ_s = E[X_s] - E[X_0]` and `δ_{t,j} = E[X_{τ_{t,j}}] - E[X_0]`
            have hrew :
                (P.expect (X t.succ) - P.expect (X t.castSucc)) -
                  ∑ j ∈ inactive,
                    P.expect (fun ω => ind (fun ω' => part t ω' = j) ω * (X t.succ ω - X t.castSucc ω)) =
                (P.expect (X t.succ) - P.expect (X 0)) +
                  ((inactive.card : ℝ) - 1) * (P.expect (X t.castSucc) - P.expect (X 0)) -
                  ∑ j ∈ inactive,
                    (P.expect (StoppingTime.stoppedValue X (oneStepProbe F t (fun ω => part t ω = j) (hpart t j))) -
                      P.expect (X 0)) := by
              have hsum_probe :
                  (∑ j ∈ inactive,
                    P.expect (fun ω => ind (fun ω' => part t ω' = j) ω * (X t.succ ω - X t.castSucc ω))) =
                  (∑ j ∈ inactive,
                    (P.expect (StoppingTime.stoppedValue X (oneStepProbe F t (fun ω => part t ω = j) (hpart t j))) -
                      P.expect (X 0))) -
                  (inactive.card : ℝ) * (P.expect (X t.castSucc) - P.expect (X 0)) := by
                have hpt : ∀ j ∈ inactive,
                    P.expect (fun ω => ind (fun ω' => part t ω' = j) ω * (X t.succ ω - X t.castSucc ω)) =
                    (P.expect (StoppingTime.stoppedValue X (oneStepProbe F t (fun ω => part t ω = j) (hpart t j))) -
                      P.expect (X 0)) - (P.expect (X t.castSucc) - P.expect (X 0)) := by
                  intro j _
                  rw [← expect_oneStepProbe_sub P F X t (fun ω => part t ω = j) (hpart t j)]
                  ring
                rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
              rw [hsum_probe]
              ring
            rw [hstep, hrew]
            have hsucc_bd : |P.expect (X t.succ) - P.expect (X 0)| ≤ ε := hconst t.succ
            have hcur_bd : |P.expect (X t.castSucc) - P.expect (X 0)| ≤ ε := hconst t.castSucc
            have hsum_bd :
                |∑ j ∈ inactive,
                  (P.expect (StoppingTime.stoppedValue X (oneStepProbe F t (fun ω => part t ω = j) (hpart t j))) -
                    P.expect (X 0))| ≤ (inactive.card : ℝ) * ε := by
              calc
                |∑ j ∈ inactive,
                  (P.expect (StoppingTime.stoppedValue X (oneStepProbe F t (fun ω => part t ω = j) (hpart t j))) -
                    P.expect (X 0))|
                    ≤ ∑ j ∈ inactive,
                      |P.expect (StoppingTime.stoppedValue X (oneStepProbe F t (fun ω => part t ω = j) (hpart t j))) -
                        P.expect (X 0)| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _j ∈ inactive, ε := Finset.sum_le_sum fun j _ => hprobe t j
                _ = (inactive.card : ℝ) * ε := by simp [Finset.sum_const, nsmul_eq_mul]
            have htri1 :
                |(P.expect (X t.succ) - P.expect (X 0)) +
                  ((inactive.card : ℝ) - 1) * (P.expect (X t.castSucc) - P.expect (X 0)) -
                  ∑ j ∈ inactive,
                    (P.expect (StoppingTime.stoppedValue X (oneStepProbe F t (fun ω => part t ω = j) (hpart t j))) -
                      P.expect (X 0))| ≤
                |P.expect (X t.succ) - P.expect (X 0)| +
                  |(inactive.card : ℝ) - 1| * |P.expect (X t.castSucc) - P.expect (X 0)| +
                  |∑ j ∈ inactive,
                    (P.expect (StoppingTime.stoppedValue X (oneStepProbe F t (fun ω => part t ω = j) (hpart t j))) -
                      P.expect (X 0))| := by
              have ha := abs_sub
                ((P.expect (X t.succ) - P.expect (X 0)) +
                  ((inactive.card : ℝ) - 1) * (P.expect (X t.castSucc) - P.expect (X 0)))
                (∑ j ∈ inactive,
                  (P.expect (StoppingTime.stoppedValue X (oneStepProbe F t (fun ω => part t ω = j) (hpart t j))) -
                    P.expect (X 0)))
              have hb := abs_add_le
                (P.expect (X t.succ) - P.expect (X 0))
                (((inactive.card : ℝ) - 1) * (P.expect (X t.castSucc) - P.expect (X 0)))
              rw [abs_mul] at hb
              linarith
            have hcoeff : 1 + |(inactive.card : ℝ) - 1| + (inactive.card : ℝ) ≤ (M : ℝ) := by
              by_cases h0 : inactive.card = 0
              · rw [h0]
                norm_num
                exact_mod_cast hM
              · have h1 : (1 : ℝ) ≤ (inactive.card : ℝ) := by
                  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
                rw [abs_of_nonneg (by linarith : 0 ≤ (inactive.card : ℝ) - 1)]
                have h2 : 2 * (inactive.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcomp_half
                linarith
            have hmul_cur : |(inactive.card : ℝ) - 1| * |P.expect (X t.castSucc) - P.expect (X 0)| ≤
                |(inactive.card : ℝ) - 1| * ε :=
              mul_le_mul_of_nonneg_left hcur_bd (abs_nonneg _)
            calc
              |(P.expect (X t.succ) - P.expect (X 0)) +
                  ((inactive.card : ℝ) - 1) * (P.expect (X t.castSucc) - P.expect (X 0)) -
                  ∑ j ∈ inactive,
                    (P.expect (StoppingTime.stoppedValue X (oneStepProbe F t (fun ω => part t ω = j) (hpart t j))) -
                      P.expect (X 0))|
                  ≤ ε + |(inactive.card : ℝ) - 1| * ε + (inactive.card : ℝ) * ε := by linarith
              _ = (1 + |(inactive.card : ℝ) - 1| + (inactive.card : ℝ)) * ε := by ring
              _ ≤ (M : ℝ) * ε := mul_le_mul_of_nonneg_right hcoeff hε
    _ = (n : ℝ) * (M : ℝ) * ε := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring

/-- **Exact Partition-Checklist Certification Corollary (`ε = 0`)**:
If every constant stopping time `const_t` (`t < n`) and every one-step cell probe `τ_{t, cell(t,j)}`
satisfies `E[X_T] = E[X_0]`, then EVERY partition-measurable stopping time `τ` satisfies
`E[X_τ] = E[X_0]`. -/
theorem partition_checklist_exact (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) (part : Fin n → Ω → Fin M)
    (hpart : ∀ (t : Fin n) (j : Fin M), F.IsMeasurableEvent t.castSucc (fun ω => part t ω = j))
    (hconst : ∀ t : Fin n,
      P.expect (StoppingTime.stoppedValue X (StoppingTime.const F t.castSucc)) = P.expect (X 0))
    (hprobe : ∀ (t : Fin n) (j : Fin M),
      P.expect (StoppingTime.stoppedValue X (oneStepProbe F t (fun ω => part t ω = j) (hpart t j))) =
        P.expect (X 0))
    (τ : StoppingTime F) (hτ : IsPartitionMeasurable part τ) :
    P.expect (StoppingTime.stoppedValue X τ) = P.expect (X 0) := by
  have hbd := partition_checklist_bound P F X part hpart (ε := 0) le_rfl
    (fun t => by rw [hconst t, sub_self, abs_zero])
    (fun t j => by rw [hprobe t j, sub_self, abs_zero])
    τ hτ
  simp only [mul_zero] at hbd
  have h0 : P.expect (StoppingTime.stoppedValue X τ) - P.expect (X 0) = 0 :=
    abs_nonpos_iff.mp hbd
  linarith

end PartitionChecklist

end PracticalMartingales
