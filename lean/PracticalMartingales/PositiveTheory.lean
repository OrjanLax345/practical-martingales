import PracticalMartingales.Checklist
import Mathlib.Algebra.BigOperators.Fin

/-!
# Sharp Positive Theory Theorems

This file formalizes the sharp positive theorems of `notes/positive_theory.md`:
1. **Lemma 2.2 (`sharp_partition_sum_lemma`)**:
   For `M ≥ 2`, `|c|, |c'|, |y_j| ≤ ε₀`, `d_j = y_j - c`, `∑ d_j = c' - c`, we have
   `∑ |d_j| ≤ M * ε₀`.
2. **Theorem 2.3 (`sharp_partition_checklist_gamma`, `sharp_partition_checklist_osc`,
   `sharp_markov_checklist_all_stopping`)**:
   - Total partition drift `∑_t ∑_j |E[1_{part t = j} Δ_t]| ≤ n * M * ε₀`.
   - Sharp two-sided bound `|E[X_τ] - E[X_0]| ≤ ((n * M + 1) / 2) * ε₀` (~4× tighter than `2 n M ε₀`)
     and oscillation bound `E[X_{τ₁}] - E[X_{τ₂}] ≤ n * M * ε₀` for all partition-measurable `τ`.
   - Sufficient-statistic / Markov corollary: if `E[Δ_t | F_t]` is `part_t`-measurable, then
     `D_1(X) ≤ n * M * ε₀` and EVERY `F`-stopping time satisfies `|E[X_τ] - E[X_0]| ≤ ((n * M + 1) / 2) * ε₀`.
3. **Theorem 3.3 (Parts 2 & 3)**:
   - `totalPredictableDrift_le_two_n_sub_one_mul_eps`: Trivial-`F_0` tightening `D_1(X) ≤ (2n - 1) * ε`.
   - `abs_expect_stoppedValue_le_n_mul_oneStep`: Exact factor-`n` one-step reduction
     `|E[X_τ] - E[X_0]| ≤ n * ε₁` via adjacent-pair telescoping cancellation.
4. **Theorem 3.4 (`snell_midpoint_martingale_upper`, `snell_midpoint_martingale_lower`)**:
   Exact Snell-midpoint martingale distance identity:
   `d_opt(X, M_n) = sup_τ E[|X_τ - M*_τ|] = (1/2) * (E[S_0] - E[L_0]) = (1/2) * Osc(X)`.
5. **Theorem 4.1 (`clipped_l2_patching_descent`)**:
   Exact orthogonal `L²`-potential descent with `[-R, R]`-clipping:
   `E[(μ - f)^2] - E[(μ - clip_R(f + η h))^2] ≥ (1 - β^2) * (η^*)^2`.
-/

namespace PracticalMartingales

open scoped BigOperators
open Classical

section SharpPartitionChecklist

/-- **Lemma 2.2 (Sharp Partition-Sum Lemma)**:
If `M ≥ 2`, `ε₀ ≥ 0`, `|c|, |c'|, |y_j| ≤ ε₀`, `d_j = y_j - c`, and `∑ j, d_j = c' - c`,
then `∑ j, |d_j| ≤ M * ε₀`. -/
theorem sharp_partition_sum_lemma {M : ℕ} (hM : 2 ≤ M) {ε₀ c c' : ℝ}
    (y : Fin M → ℝ) (hc : |c| ≤ ε₀) (hc' : |c'| ≤ ε₀) (hy : ∀ j, |y j| ≤ ε₀)
    (hsum : ∑ j : Fin M, (y j - c) = c' - c) :
    ∑ j : Fin M, |y j - c| ≤ (M : ℝ) * ε₀ := by
  let d : Fin M → ℝ := fun j => y j - c
  let Ipos : Finset (Fin M) := Finset.univ.filter (fun j => 0 ≤ d j)
  let Ineg : Finset (Fin M) := Finset.univ.filter (fun j => ¬ 0 ≤ d j)
  let k : ℕ := Ipos.card
  let m : ℕ := Ineg.card
  let Psum : ℝ := ∑ j ∈ Ipos, d j
  let Nsum : ℝ := ∑ j ∈ Ineg, (-d j)
  have hε₀ : 0 ≤ ε₀ := le_trans (abs_nonneg c) hc
  have hkm : k + m = M := by
    have hdisj : Disjoint Ipos Ineg := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : Ipos ∪ Ineg = Finset.univ := by
      ext j
      simp only [Ipos, Ineg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Classical.em (0 ≤ d j)
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard.symm
  have habs_eq : ∑ j : Fin M, |d j| = Psum + Nsum := by
    have hdisj : Disjoint Ipos Ineg := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : Ipos ∪ Ineg = Finset.univ := by
      ext j
      simp only [Ipos, Ineg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Classical.em (0 ≤ d j)
    rw [← hunion, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => abs_of_nonneg (Finset.mem_filter.mp hj).2
    · refine Finset.sum_congr rfl fun j hj => abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hj).2)
  have hdiff_eq : Psum - Nsum = c' - c := by
    have hdisj : Disjoint Ipos Ineg := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : Ipos ∪ Ineg = Finset.univ := by
      ext j
      simp only [Ipos, Ineg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Classical.em (0 ≤ d j)
    have htot : Psum + ∑ j ∈ Ineg, d j = c' - c := by
      rw [← Finset.sum_union hdisj, hunion]
      exact hsum
    have hneg : Nsum = -(∑ j ∈ Ineg, d j) := by
      unfold Nsum
      rw [Finset.sum_neg_distrib]
    linarith
  have hP_le : Psum ≤ (k : ℝ) * (ε₀ - c) := by
    calc
      Psum = ∑ j ∈ Ipos, (y j - c) := rfl
      _ ≤ ∑ _j ∈ Ipos, (ε₀ - c) := by
            refine Finset.sum_le_sum fun j _ => ?_
            linarith [(abs_le.mp (hy j)).2]
      _ = (k : ℝ) * (ε₀ - c) := by simp [k, Finset.sum_const, nsmul_eq_mul]; ring
  have hN_le : Nsum ≤ (m : ℝ) * (ε₀ + c) := by
    calc
      Nsum = ∑ j ∈ Ineg, (-(y j - c)) := rfl
      _ ≤ ∑ _j ∈ Ineg, (ε₀ + c) := by
            refine Finset.sum_le_sum fun j _ => ?_
            linarith [(abs_le.mp (hy j)).1]
      _ = (m : ℝ) * (ε₀ + c) := by simp [m, Finset.sum_const, nsmul_eq_mul]
  have hc_le : -ε₀ ≤ c ∧ c ≤ ε₀ := abs_le.mp hc
  have hc'_le : -ε₀ ≤ c' ∧ c' ≤ ε₀ := abs_le.mp hc'
  have hP_le_N : Psum ≤ Nsum + (ε₀ - c) := by linarith
  have hN_le_P : Nsum ≤ Psum + (ε₀ + c) := by linarith
  have hM_real : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hkm_real : (k : ℝ) + (m : ℝ) = (M : ℝ) := by exact_mod_cast hkm
  rw [habs_eq]
  by_cases hk0 : k = 0
  · have hP0 : Psum = 0 := by
      have hemp : Ipos = ∅ := Finset.card_eq_zero.mp hk0
      simp [Psum, hemp]
    have hN2 : Nsum ≤ 2 * ε₀ := by linarith
    nlinarith
  · by_cases hm0 : m = 0
    · have hN0 : Nsum = 0 := by
        have hemp : Ineg = ∅ := Finset.card_eq_zero.mp hm0
        simp [Nsum, hemp]
      have hP2 : Psum ≤ 2 * ε₀ := by linarith
      nlinarith
    · by_cases hsign : ((m : ℝ) - (k : ℝ)) * c ≤ 0
      · nlinarith
      · have hsign_pos : 0 < ((m : ℝ) - (k : ℝ)) * c := lt_of_not_ge hsign
        by_cases hc_pos : 0 < c
        · have hmk : k < m := by
            have : (k : ℝ) < (m : ℝ) := by nlinarith
            exact_mod_cast this
          have h2k1 : (2 * k + 1 : ℕ) ≤ M := by omega
          have h2k1_real : 2 * (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast h2k1
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
          nlinarith
        · have hc_neg : c < 0 := by
            rcases lt_or_eq_of_le (le_of_not_gt hc_pos) with hlt | heq
            · exact hlt
            · rw [heq, mul_zero] at hsign_pos
              exact absurd hsign_pos (lt_irrefl 0)
          have hkm_lt : m < k := by
            have : (m : ℝ) < (k : ℝ) := by nlinarith
            exact_mod_cast this
          have h2m1 : (2 * m + 1 : ℕ) ≤ M := by omega
          have h2m1_real : 2 * (m : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast h2m1
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
          nlinarith

variable {Ω : Type*} [Fintype Ω] {n M : ℕ}

omit [Fintype Ω] in
/-- Helper: sum of partition indicators equals `1` pointwise. -/
private lemma sum_ind_part_eq_one (part : Fin n → Ω → Fin M) (t : Fin n) (ω : Ω) :
    ∑ j : Fin M, ind (fun ω' => part t ω' = j) ω = 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (part t ω))]
  have hself : ind (fun ω' => part t ω' = part t ω) ω = 1 := ind_of_pos rfl
  have hrest : ∑ j ∈ Finset.univ.erase (part t ω), ind (fun ω' => part t ω' = j) ω = 0 :=
    Finset.sum_eq_zero fun j hj => ind_of_neg (Finset.mem_erase.mp hj).1.symm
  rw [hself, hrest, add_zero]

/-- **Theorem 2.3 (Part 1 — Total Partition Drift Bound)**:
Under the `O(n M)` one-step probe checklist with error `≤ ε₀` and `M ≥ 2`,
`∑_{t < n} ∑_{j < M} |E[1_{part t = j} * (X_{t+1} - X_t)]| ≤ n * M * ε₀`. -/
theorem sharp_partition_total_drift (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) (part : Fin n → Ω → Fin M)
    (hpart : ∀ (t : Fin n) (j : Fin M), F.IsMeasurableEvent t.castSucc (fun ω => part t ω = j))
    (hM : 2 ≤ M) {ε₀ : ℝ}
    (hconst : ∀ t : Fin (n + 1),
      |P.expect (StoppingTime.stoppedValue X (StoppingTime.const F t)) - P.expect (X 0)| ≤ ε₀)
    (hprobe : ∀ (t : Fin n) (j : Fin M),
      |P.expect (StoppingTime.stoppedValue X (oneStepProbe F t (fun ω => part t ω = j) (hpart t j))) -
        P.expect (X 0)| ≤ ε₀) :
    ∑ t : Fin n, ∑ j : Fin M,
        |P.expect (fun ω => ind (fun ω' => part t ω' = j) ω * (X t.succ ω - X t.castSucc ω))| ≤
      (n : ℝ) * (M : ℝ) * ε₀ := by
  calc
    ∑ t : Fin n, ∑ j : Fin M,
        |P.expect (fun ω => ind (fun ω' => part t ω' = j) ω * (X t.succ ω - X t.castSucc ω))|
        ≤ ∑ _t : Fin n, ((M : ℝ) * ε₀) := by
          refine Finset.sum_le_sum fun t _ => ?_
          let c := P.expect (X t.castSucc) - P.expect (X 0)
          let c' := P.expect (X t.succ) - P.expect (X 0)
          let y : Fin M → ℝ := fun j =>
            P.expect (StoppingTime.stoppedValue X (oneStepProbe F t (fun ω => part t ω = j) (hpart t j))) -
              P.expect (X 0)
          have hd : ∀ j : Fin M,
              P.expect (fun ω => ind (fun ω' => part t ω' = j) ω * (X t.succ ω - X t.castSucc ω)) =
              y j - c := by
            intro j
            rw [← expect_oneStepProbe_sub P F X t (fun ω => part t ω = j) (hpart t j)]
            simp only [y, c]
            ring
          have hsum : ∑ j : Fin M, (y j - c) = c' - c := by
            have h1 : ∑ j : Fin M, (y j - c) =
                ∑ j : Fin M, P.expect (fun ω => ind (fun ω' => part t ω' = j) ω * (X t.succ ω - X t.castSucc ω)) :=
              Finset.sum_congr rfl fun j _ => (hd j).symm
            rw [h1, ← P.expect_sum]
            have hpt : (fun ω => ∑ j : Fin M, ind (fun ω' => part t ω' = j) ω * (X t.succ ω - X t.castSucc ω)) =
                fun ω => X t.succ ω - X t.castSucc ω := by
              funext ω
              rw [← Finset.sum_mul, sum_ind_part_eq_one part t ω, one_mul]
            rw [hpt, P.expect_sub]
            simp only [c, c']
            ring
          have hc_bd : |c| ≤ ε₀ := hconst t.castSucc
          have hc'_bd : |c'| ≤ ε₀ := hconst t.succ
          have hle := sharp_partition_sum_lemma hM y hc_bd hc'_bd (hprobe t) hsum
          simpa only [hd] using hle
    _ = (n : ℝ) * (M : ℝ) * ε₀ := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring

/-- **Theorem 2.3 (Part 2 — Exact Sharp `((n M + 1) / 2) * ε₀` Bound & `n M ε₀` Oscillation Bound)**:
Under the `O(n M)` one-step probe checklist (`M ≥ 2`) with error `≤ ε₀`, EVERY partition-measurable
stopping time `τ` satisfies:
  `|E[X_τ] - E[X_0]| ≤ ((n * M + 1) / 2) * ε₀`
(improving the naive `2 n M ε₀` bound by ~4× down to the exact optimal constant!), and any two
partition-measurable stopping times `τ₁, τ₂` satisfy `E[X_{τ₁}] - E[X_{τ₂}] ≤ n * M * ε₀`. -/
theorem sharp_partition_checklist_gamma (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) (part : Fin n → Ω → Fin M)
    (hpart : ∀ (t : Fin n) (j : Fin M), F.IsMeasurableEvent t.castSucc (fun ω => part t ω = j))
    (hM : 2 ≤ M) {ε₀ : ℝ}
    (hconst : ∀ t : Fin (n + 1),
      |P.expect (StoppingTime.stoppedValue X (StoppingTime.const F t)) - P.expect (X 0)| ≤ ε₀)
    (hprobe : ∀ (t : Fin n) (j : Fin M),
      |P.expect (StoppingTime.stoppedValue X (oneStepProbe F t (fun ω => part t ω = j) (hpart t j))) -
        P.expect (X 0)| ≤ ε₀)
    (τ : StoppingTime F) (hτ : IsPartitionMeasurable part τ) :
    |P.expect (StoppingTime.stoppedValue X τ) - P.expect (X 0)| ≤
      (((n : ℝ) * (M : ℝ) + 1) / 2) * ε₀ := by
  let d : Fin n → Fin M → ℝ := fun t j =>
    P.expect (fun ω => ind (fun ω' => part t ω' = j) ω * (X t.succ ω - X t.castSucc ω))
  let Pt : Fin n → ℝ := fun t => ∑ j : Fin M, max (d t j) 0
  let Nt : Fin n → ℝ := fun t => ∑ j : Fin M, max (-d t j) 0
  have hadd : ∀ t : Fin n, Pt t + Nt t = ∑ j : Fin M, |d t j| := by
    intro t
    unfold Pt Nt
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : 0 ≤ d t j
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith), add_zero]
    · rw [abs_of_neg (lt_of_not_ge h), max_eq_right (le_of_not_ge h), max_eq_left (by linarith), zero_add]
  have hsub : ∀ t : Fin n, Pt t - Nt t = P.expect (X t.succ) - P.expect (X t.castSucc) := by
    intro t
    unfold Pt Nt
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ j : Fin M, max (d t j) 0 - max (-d t j) 0 = d t j := by
      intro j
      by_cases h : 0 ≤ d t j
      · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith)]; ring
    simp_rw [hpt]
    unfold d
    rw [← P.expect_sum]
    have hfun : (fun ω => ∑ j : Fin M, ind (fun ω' => part t ω' = j) ω * (X t.succ ω - X t.castSucc ω)) =
        fun ω => X t.succ ω - X t.castSucc ω := by
      funext ω
      rw [← Finset.sum_mul, sum_ind_part_eq_one part t ω, one_mul]
    rw [hfun, P.expect_sub]
  have htele : ∑ t : Fin n, (Pt t - Nt t) = P.expect (X (Fin.last n)) - P.expect (X 0) := by
    simp_rw [hsub]
    have h := fin_telescoping (fun s : Fin (n + 1) => P.expect (X s)) (Fin.last n)
    have hall : ∀ t : Fin n, t.castSucc < Fin.last n := fun t => by
      change t.val < n; exact t.isLt
    simpa [hall] using h.symm
  have htot : ∑ t : Fin n, (Pt t + Nt t) ≤ (n : ℝ) * (M : ℝ) * ε₀ := by
    simp_rw [hadd]
    exact sharp_partition_total_drift P F X part hpart hM hconst hprobe
  have hstep_bounds : ∀ t : Fin n,
      -Nt t ≤ P.expect (fun ω => ind (fun ω' => t.castSucc < τ.val ω') ω * (X t.succ ω - X t.castSucc ω)) ∧
      P.expect (fun ω => ind (fun ω' => t.castSucc < τ.val ω') ω * (X t.succ ω - X t.castSucc ω)) ≤ Pt t := by
    intro t
    let active : Finset (Fin M) :=
      Finset.univ.filter (fun j : Fin M => ∃ ω' : Ω, part t ω' = j ∧ t.castSucc < τ.val ω')
    have hstep :
        P.expect (fun ω => ind (fun ω' => t.castSucc < τ.val ω') ω * (X t.succ ω - X t.castSucc ω)) =
        ∑ j ∈ active, d t j := by
      unfold d
      rw [← P.expect_sum]
      congr 1; funext ω
      rw [ind_continuation_eq_sum_cells part τ hτ t ω, Finset.sum_mul]
    rw [hstep]
    constructor
    · unfold Nt
      have hneg : -(∑ j : Fin M, max (-d t j) 0) = ∑ j : Fin M, -max (-d t j) 0 := by
        rw [Finset.sum_neg_distrib]
      rw [hneg]
      have hle1 : ∑ j : Fin M, -max (-d t j) 0 ≤ ∑ j ∈ active, -max (-d t j) 0 := by
        rw [← Finset.sum_sdiff (Finset.subset_univ active)]
        have hnonpos : ∑ j ∈ Finset.univ \ active, -max (-d t j) 0 ≤ 0 :=
          Finset.sum_nonpos fun j _ => neg_nonpos.mpr (le_max_right _ _)
        linarith
      have hle2 : ∑ j ∈ active, -max (-d t j) 0 ≤ ∑ j ∈ active, d t j :=
        Finset.sum_le_sum fun j _ => by linarith [le_max_left (-d t j) 0]
      linarith
    · unfold Pt
      have hle1 : ∑ j ∈ active, d t j ≤ ∑ j ∈ active, max (d t j) 0 :=
        Finset.sum_le_sum fun j _ => le_max_left _ _
      have hle2 : ∑ j ∈ active, max (d t j) 0 ≤ ∑ j : Fin M, max (d t j) 0 :=
        Finset.sum_le_univ_sum_of_nonneg fun j => le_max_right _ _
      linarith
  have hval_hi : P.expect (StoppingTime.stoppedValue X τ) - P.expect (X 0) ≤ ∑ t : Fin n, Pt t := by
    rw [expect_stoppedValue_sub_initial P X τ]
    exact Finset.sum_le_sum fun t _ => (hstep_bounds t).2
  have hval_lo : -(∑ t : Fin n, Nt t) ≤ P.expect (StoppingTime.stoppedValue X τ) - P.expect (X 0) := by
    rw [expect_stoppedValue_sub_initial P X τ, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun t _ => (hstep_bounds t).1
  have hcn : |P.expect (X (Fin.last n)) - P.expect (X 0)| ≤ ε₀ := hconst (Fin.last n)
  have hcn_le := abs_le.mp hcn
  have hsum_add : (∑ t : Fin n, Pt t) + (∑ t : Fin n, Nt t) ≤ (n : ℝ) * (M : ℝ) * ε₀ := by
    rw [← Finset.sum_add_distrib]; exact htot
  have hsum_sub : (∑ t : Fin n, Pt t) - (∑ t : Fin n, Nt t) =
      P.expect (X (Fin.last n)) - P.expect (X 0) := by
    rw [← Finset.sum_sub_distrib]; exact htele
  rw [abs_le]
  constructor <;> linarith

/-- **Theorem 2.3 (Part 2 — Exact Oscillation Bound `n M ε₀`)**:
For any two partition-measurable stopping times `τ₁, τ₂`,
`E[X_{τ₁}] - E[X_{τ₂}] ≤ n * M * ε₀`. -/
theorem sharp_partition_checklist_osc (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) (part : Fin n → Ω → Fin M)
    (hpart : ∀ (t : Fin n) (j : Fin M), F.IsMeasurableEvent t.castSucc (fun ω => part t ω = j))
    (hM : 2 ≤ M) {ε₀ : ℝ}
    (hconst : ∀ t : Fin (n + 1),
      |P.expect (StoppingTime.stoppedValue X (StoppingTime.const F t)) - P.expect (X 0)| ≤ ε₀)
    (hprobe : ∀ (t : Fin n) (j : Fin M),
      |P.expect (StoppingTime.stoppedValue X (oneStepProbe F t (fun ω => part t ω = j) (hpart t j))) -
        P.expect (X 0)| ≤ ε₀)
    (τ₁ τ₂ : StoppingTime F)
    (hτ₁ : IsPartitionMeasurable part τ₁) (hτ₂ : IsPartitionMeasurable part τ₂) :
    P.expect (StoppingTime.stoppedValue X τ₁) - P.expect (StoppingTime.stoppedValue X τ₂) ≤
      (n : ℝ) * (M : ℝ) * ε₀ := by
  let d : Fin n → Fin M → ℝ := fun t j =>
    P.expect (fun ω => ind (fun ω' => part t ω' = j) ω * (X t.succ ω - X t.castSucc ω))
  have hdiff : P.expect (StoppingTime.stoppedValue X τ₁) - P.expect (StoppingTime.stoppedValue X τ₂) =
      (P.expect (StoppingTime.stoppedValue X τ₁) - P.expect (X 0)) -
      (P.expect (StoppingTime.stoppedValue X τ₂) - P.expect (X 0)) := by ring
  rw [hdiff, expect_stoppedValue_sub_initial P X τ₁, expect_stoppedValue_sub_initial P X τ₂,
    ← Finset.sum_sub_distrib]
  calc
    ∑ t : Fin n,
        (P.expect (fun ω => ind (fun ω' => t.castSucc < τ₁.val ω') ω * (X t.succ ω - X t.castSucc ω)) -
         P.expect (fun ω => ind (fun ω' => t.castSucc < τ₂.val ω') ω * (X t.succ ω - X t.castSucc ω)))
        ≤ ∑ t : Fin n, ∑ j : Fin M, |d t j| := by
          refine Finset.sum_le_sum fun t _ => ?_
          let A₁ : Finset (Fin M) :=
            Finset.univ.filter (fun j : Fin M => ∃ ω' : Ω, part t ω' = j ∧ t.castSucc < τ₁.val ω')
          let A₂ : Finset (Fin M) :=
            Finset.univ.filter (fun j : Fin M => ∃ ω' : Ω, part t ω' = j ∧ t.castSucc < τ₂.val ω')
          have h1 : P.expect (fun ω => ind (fun ω' => t.castSucc < τ₁.val ω') ω * (X t.succ ω - X t.castSucc ω)) =
              ∑ j ∈ A₁, d t j := by
            unfold d; rw [← P.expect_sum]; congr 1; funext ω
            rw [ind_continuation_eq_sum_cells part τ₁ hτ₁ t ω, Finset.sum_mul]
          have h2 : P.expect (fun ω => ind (fun ω' => t.castSucc < τ₂.val ω') ω * (X t.succ ω - X t.castSucc ω)) =
              ∑ j ∈ A₂, d t j := by
            unfold d; rw [← P.expect_sum]; congr 1; funext ω
            rw [ind_continuation_eq_sum_cells part τ₂ hτ₂ t ω, Finset.sum_mul]
          rw [h1, h2]
          have hrew : (∑ j ∈ A₁, d t j) - (∑ j ∈ A₂, d t j) =
              ∑ j : Fin M, ((if j ∈ A₁ then (1 : ℝ) else 0) - (if j ∈ A₂ then 1 else 0)) * d t j := by
            simp_rw [sub_mul, ite_mul, one_mul, zero_mul]
            rw [Finset.sum_sub_distrib]
            simp [Finset.sum_ite_mem]
          rw [hrew]
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases h1j : j ∈ A₁ <;> by_cases h2j : j ∈ A₂
          · simp [h1j, h2j, abs_nonneg]
          · simp [h1j, h2j, le_abs_self]
          · simp [h1j, h2j, neg_le_abs]
          · simp [h1j, h2j, abs_nonneg]
    _ ≤ (n : ℝ) * (M : ℝ) * ε₀ :=
          sharp_partition_total_drift P F X part hpart hM hconst hprobe

/-- **Theorem 2.3 (Part 4 — Markov / Sufficient-Statistic Certification of ALL `F`-Stopping Times)**:
If the one-step conditional drift `doobDriftStep P F X t` is `part t`-measurable (e.g., `X` is
a Markov chain with `part t = state t`), then the `O(n M)` probe checklist certifies:
1. `totalPredictableDrift P F X ≤ n * M * ε₀`, and
2. **EVERY** `F`-stopping time `τ` (including arbitrary path-dependent stopping times!) satisfies
   `|E[X_τ] - E[X_0]| ≤ ((n * M + 1) / 2) * ε₀`. -/
theorem sharp_markov_checklist_all_stopping (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) (part : Fin n → Ω → Fin M)
    (hpart : ∀ (t : Fin n) (j : Fin M), F.IsMeasurableEvent t.castSucc (fun ω => part t ω = j))
    (hmarkov : ∀ (t : Fin n) (ω₁ ω₂ : Ω), part t ω₁ = part t ω₂ →
      doobDriftStep P F X t ω₁ = doobDriftStep P F X t ω₂)
    (hM : 2 ≤ M) {ε₀ : ℝ}
    (hconst : ∀ t : Fin (n + 1),
      |P.expect (StoppingTime.stoppedValue X (StoppingTime.const F t)) - P.expect (X 0)| ≤ ε₀)
    (hprobe : ∀ (t : Fin n) (j : Fin M),
      |P.expect (StoppingTime.stoppedValue X (oneStepProbe F t (fun ω => part t ω = j) (hpart t j))) -
        P.expect (X 0)| ≤ ε₀) :
    totalPredictableDrift P F X ≤ (n : ℝ) * (M : ℝ) * ε₀ ∧
    ∀ τ : StoppingTime F,
      |P.expect (StoppingTime.stoppedValue X τ) - P.expect (X 0)| ≤
        (((n : ℝ) * (M : ℝ) + 1) / 2) * ε₀ := by
  let d : Fin n → Fin M → ℝ := fun t j =>
    P.expect (fun ω => ind (fun ω' => part t ω' = j) ω * (X t.succ ω - X t.castSucc ω))
  have hd_eq_mu : ∀ (t : Fin n) (j : Fin M),
      d t j = P.expect (fun ω => ind (fun ω' => part t ω' = j) ω * doobDriftStep P F X t ω) := by
    intro t j
    exact (expect_mul_condExp P F (F.isMeasurableEvent_ind (hpart t j))
      (fun ω => X t.succ ω - X t.castSucc ω)).symm
  have habs_cell : ∀ (t : Fin n) (j : Fin M),
      P.expect (fun ω => ind (fun ω' => part t ω' = j) ω * |doobDriftStep P F X t ω|) = |d t j| := by
    intro t j
    rw [hd_eq_mu t j]
    by_cases hex : ∃ ω₀ : Ω, part t ω₀ = j
    · rcases hex with ⟨ω₀, hω₀⟩
      have hconst_mu : ∀ ω, ind (fun ω' => part t ω' = j) ω * doobDriftStep P F X t ω =
          ind (fun ω' => part t ω' = j) ω * doobDriftStep P F X t ω₀ := by
        intro ω
        by_cases h : part t ω = j
        · simp only [ind, h, ↓reduceIte, one_mul, hmarkov t ω ω₀ (h.trans hω₀.symm)]
        · simp only [ind, h, ↓reduceIte, zero_mul]
      have hconst_abs : ∀ ω, ind (fun ω' => part t ω' = j) ω * |doobDriftStep P F X t ω| =
          ind (fun ω' => part t ω' = j) ω * |doobDriftStep P F X t ω₀| := by
        intro ω
        by_cases h : part t ω = j
        · simp only [ind, h, ↓reduceIte, one_mul, hmarkov t ω ω₀ (h.trans hω₀.symm)]
        · simp only [ind, h, ↓reduceIte, zero_mul]
      simp_rw [hconst_mu, hconst_abs, P.expect_mul_const, abs_mul]
      rw [abs_of_nonneg (P.expect_nonneg fun ω => ind_nonneg _ ω)]
    · push Not at hex
      have h0 : ∀ ω, ind (fun ω' => part t ω' = j) ω = 0 := fun ω => ind_of_neg (hex ω)
      simp [h0]
  have hD1_eq : totalPredictableDrift P F X = ∑ t : Fin n, ∑ j : Fin M, |d t j| := by
    unfold totalPredictableDrift
    refine Finset.sum_congr rfl fun t _ => ?_
    simp_rw [← habs_cell t, ← P.expect_sum]
    congr 1; funext ω
    rw [← Finset.sum_mul, sum_ind_part_eq_one part t ω, one_mul]
  have hD1_bd : totalPredictableDrift P F X ≤ (n : ℝ) * (M : ℝ) * ε₀ := by
    rw [hD1_eq]
    exact sharp_partition_total_drift P F X part hpart hM hconst hprobe
  refine ⟨hD1_bd, fun τ => ?_⟩
  let Pt : Fin n → ℝ := fun t => ∑ j : Fin M, max (d t j) 0
  let Nt : Fin n → ℝ := fun t => ∑ j : Fin M, max (-d t j) 0
  have hadd : ∀ t : Fin n, Pt t + Nt t = ∑ j : Fin M, |d t j| := by
    intro t
    unfold Pt Nt
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : 0 ≤ d t j
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith), add_zero]
    · rw [abs_of_neg (lt_of_not_ge h), max_eq_right (le_of_not_ge h), max_eq_left (by linarith), zero_add]
  have hsub : ∀ t : Fin n, Pt t - Nt t = P.expect (X t.succ) - P.expect (X t.castSucc) := by
    intro t
    unfold Pt Nt
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ j : Fin M, max (d t j) 0 - max (-d t j) 0 = d t j := by
      intro j
      by_cases h : 0 ≤ d t j
      · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith)]; ring
    simp_rw [hpt]
    unfold d
    rw [← P.expect_sum]
    have hfun : (fun ω => ∑ j : Fin M, ind (fun ω' => part t ω' = j) ω * (X t.succ ω - X t.castSucc ω)) =
        fun ω => X t.succ ω - X t.castSucc ω := by
      funext ω
      rw [← Finset.sum_mul, sum_ind_part_eq_one part t ω, one_mul]
    rw [hfun, P.expect_sub]
  have htele : ∑ t : Fin n, (Pt t - Nt t) = P.expect (X (Fin.last n)) - P.expect (X 0) := by
    simp_rw [hsub]
    have h := fin_telescoping (fun s : Fin (n + 1) => P.expect (X s)) (Fin.last n)
    have hall : ∀ t : Fin n, t.castSucc < Fin.last n := fun t => by
      change t.val < n; exact t.isLt
    simpa [hall] using h.symm
  have hstep_bounds : ∀ t : Fin n,
      -Nt t ≤ P.expect (fun ω => ind (fun ω' => t.castSucc < τ.val ω') ω * (X t.succ ω - X t.castSucc ω)) ∧
      P.expect (fun ω => ind (fun ω' => t.castSucc < τ.val ω') ω * (X t.succ ω - X t.castSucc ω)) ≤ Pt t := by
    intro t
    rw [← expect_mul_condExp P F (F.isMeasurableEvent_ind (τ.measurable_gt t.castSucc))
      (fun ω => X t.succ ω - X t.castSucc ω)]
    change -Nt t ≤ P.expect (fun ω => ind (fun ω' => t.castSucc < τ.val ω') ω * doobDriftStep P F X t ω) ∧
      P.expect (fun ω => ind (fun ω' => t.castSucc < τ.val ω') ω * doobDriftStep P F X t ω) ≤ Pt t
    have hdecomp :
        P.expect (fun ω => ind (fun ω' => t.castSucc < τ.val ω') ω * doobDriftStep P F X t ω) =
        ∑ j : Fin M,
          P.expect (fun ω => ind (fun ω' => part t ω' = j) ω *
            (ind (fun ω' => t.castSucc < τ.val ω') ω * doobDriftStep P F X t ω)) := by
      rw [← P.expect_sum]
      congr 1; funext ω
      rw [← Finset.sum_mul, sum_ind_part_eq_one part t ω, one_mul]
    rw [hdecomp]
    have hcell_bd : ∀ j : Fin M,
        -max (-d t j) 0 ≤
          P.expect (fun ω => ind (fun ω' => part t ω' = j) ω *
            (ind (fun ω' => t.castSucc < τ.val ω') ω * doobDriftStep P F X t ω)) ∧
        P.expect (fun ω => ind (fun ω' => part t ω' = j) ω *
          (ind (fun ω' => t.castSucc < τ.val ω') ω * doobDriftStep P F X t ω)) ≤ max (d t j) 0 := by
      intro j
      by_cases hex : ∃ ω₀ : Ω, part t ω₀ = j
      · rcases hex with ⟨ω₀, hω₀⟩
        let μ₀ := doobDriftStep P F X t ω₀
        have h1 : P.expect (fun ω => ind (fun ω' => part t ω' = j) ω *
              (ind (fun ω' => t.castSucc < τ.val ω') ω * doobDriftStep P F X t ω)) =
            P.expect (fun ω => ind (fun ω' => part t ω' = j) ω *
              ind (fun ω' => t.castSucc < τ.val ω') ω) * μ₀ := by
          rw [← P.expect_mul_const]
          congr 1; funext ω
          by_cases h : part t ω = j
          · simp only [ind, h, ↓reduceIte, one_mul, μ₀, hmarkov t ω ω₀ (h.trans hω₀.symm)]
          · simp only [ind, h, ↓reduceIte, zero_mul]
        have h2 : d t j = P.expect (fun ω => ind (fun ω' => part t ω' = j) ω) * μ₀ := by
          rw [hd_eq_mu t j, ← P.expect_mul_const]
          congr 1; funext ω
          by_cases h : part t ω = j
          · simp only [ind, h, ↓reduceIte, one_mul, μ₀, hmarkov t ω ω₀ (h.trans hω₀.symm)]
          · simp only [ind, h, ↓reduceIte, zero_mul]
        have hp_le : P.expect (fun ω => ind (fun ω' => part t ω' = j) ω *
              ind (fun ω' => t.castSucc < τ.val ω') ω) ≤
            P.expect (fun ω => ind (fun ω' => part t ω' = j) ω) := by
          refine P.expect_mono fun ω => ?_
          exact mul_le_of_le_one_right (ind_nonneg _ ω) (ind_le_one _ ω)
        have hp_nonneg : 0 ≤ P.expect (fun ω => ind (fun ω' => part t ω' = j) ω *
            ind (fun ω' => t.castSucc < τ.val ω') ω) :=
          P.expect_nonneg fun ω => mul_nonneg (ind_nonneg _ ω) (ind_nonneg _ ω)
        rw [h1]
        by_cases hμ : 0 ≤ μ₀
        · have hd_nonneg : 0 ≤ d t j := by
            rw [h2]; exact mul_nonneg (P.expect_nonneg fun ω => ind_nonneg _ ω) hμ
          constructor
          · have hge0 : 0 ≤ P.expect (fun ω => ind (fun ω' => part t ω' = j) ω *
                ind (fun ω' => t.castSucc < τ.val ω') ω) * μ₀ := mul_nonneg hp_nonneg hμ
            linarith [le_max_right (-d t j) 0]
          · calc P.expect (fun ω => ind (fun ω' => part t ω' = j) ω *
                    ind (fun ω' => t.castSucc < τ.val ω') ω) * μ₀
                ≤ P.expect (fun ω => ind (fun ω' => part t ω' = j) ω) * μ₀ :=
                  mul_le_mul_of_nonneg_right hp_le hμ
              _ = d t j := h2.symm
              _ ≤ max (d t j) 0 := le_max_left _ _
        · have hμ_neg : μ₀ ≤ 0 := le_of_not_ge hμ
          constructor
          · have hmul : P.expect (fun ω => ind (fun ω' => part t ω' = j) ω) * μ₀ ≤
                P.expect (fun ω => ind (fun ω' => part t ω' = j) ω *
                  ind (fun ω' => t.castSucc < τ.val ω') ω) * μ₀ :=
              mul_le_mul_of_nonpos_right hp_le hμ_neg
            have hmax : d t j ≥ -max (-d t j) 0 := by linarith [le_max_left (-d t j) 0]
            linarith
          · have hle0 : P.expect (fun ω => ind (fun ω' => part t ω' = j) ω *
                ind (fun ω' => t.castSucc < τ.val ω') ω) * μ₀ ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hp_nonneg hμ_neg
            linarith [le_max_right (d t j) 0]
      · push Not at hex
        have h0 : ∀ ω, ind (fun ω' => part t ω' = j) ω = 0 := fun ω => ind_of_neg (hex ω)
        have hd0 : d t j = 0 := by unfold d; simp [h0]
        simp [h0, hd0]
    constructor
    · unfold Nt
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun j _ => (hcell_bd j).1
    · unfold Pt
      exact Finset.sum_le_sum fun j _ => (hcell_bd j).2
  have hval_hi : P.expect (StoppingTime.stoppedValue X τ) - P.expect (X 0) ≤ ∑ t : Fin n, Pt t := by
    rw [expect_stoppedValue_sub_initial P X τ]
    exact Finset.sum_le_sum fun t _ => (hstep_bounds t).2
  have hval_lo : -(∑ t : Fin n, Nt t) ≤ P.expect (StoppingTime.stoppedValue X τ) - P.expect (X 0) := by
    rw [expect_stoppedValue_sub_initial P X τ, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun t _ => (hstep_bounds t).1
  have hcn_le : -ε₀ ≤ P.expect (X (Fin.last n)) - P.expect (X 0) ∧
      P.expect (X (Fin.last n)) - P.expect (X 0) ≤ ε₀ := abs_le.mp (hconst (Fin.last n))
  have hsum_add : (∑ t : Fin n, Pt t) + (∑ t : Fin n, Nt t) ≤ (n : ℝ) * (M : ℝ) * ε₀ := by
    rw [← Finset.sum_add_distrib]
    simp_rw [hadd]
    rw [← hD1_eq]
    exact hD1_bd
  have hsum_sub : (∑ t : Fin n, Pt t) - (∑ t : Fin n, Nt t) =
      P.expect (X (Fin.last n)) - P.expect (X 0) := by
    rw [← Finset.sum_sub_distrib]; exact htele
  rw [abs_le]
  constructor <;> linarith

end SharpPartitionChecklist

section SharpDriftRefinements

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- **Theorem 3.3 (Part 2 — Trivial `F_0` Tightening)**:
When `F_0` is trivial (`∀ ω₁ ω₂, F.rel 0 ω₁ ω₂`) and `n ≥ 1`, if every stopping time satisfies
`|E[X_τ] - E[X_0]| ≤ ε`, then `D_1(X) ≤ (2 * n - 1) * ε`. -/
theorem totalPredictableDrift_le_two_n_sub_one_mul_eps (P : FiniteProbSpace Ω)
    (F : FiniteFiltration Ω n) (X : Fin (n + 1) → Ω → ℝ) (hn : 1 ≤ n)
    (htriv : ∀ ω₁ ω₂ : Ω, F.rel 0 ω₁ ω₂) {ε : ℝ}
    (hgap : ∀ τ : StoppingTime F, |P.expect (StoppingTime.stoppedValue X τ) - P.expect (X 0)| ≤ ε) :
    totalPredictableDrift P F X ≤ (2 * (n : ℝ) - 1) * ε := by
  let t0 : Fin n := ⟨0, by omega⟩
  unfold totalPredictableDrift
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0)]
  have h0_const : ∀ ω₁ ω₂ : Ω, doobDriftStep P F X t0 ω₁ = doobDriftStep P F X t0 ω₂ :=
    fun ω₁ ω₂ => doobDriftStep_measurable P F X t0 ω₁ ω₂ (htriv ω₁ ω₂)
  have ht0_bd : P.expect (fun ω => |doobDriftStep P F X t0 ω|) ≤ ε := by
    have hne : Nonempty Ω := by
      by_contra h
      have : IsEmpty Ω := not_nonempty_iff.mp h
      have h1 := P.prob_sum
      simp at h1
    rcases hne with ⟨ω₀⟩
    have habs_eq : P.expect (fun ω => |doobDriftStep P F X t0 ω|) = |P.expect (doobDriftStep P F X t0)| := by
      have h1 : (fun ω => |doobDriftStep P F X t0 ω|) = fun _ => |doobDriftStep P F X t0 ω₀| := by
        funext ω; rw [h0_const ω ω₀]
      have h2 : doobDriftStep P F X t0 = fun _ => doobDriftStep P F X t0 ω₀ := by
        funext ω; rw [h0_const ω ω₀]
      rw [h1, h2, P.expect_const, P.expect_const]
    rw [habs_eq]
    have hce : P.expect (doobDriftStep P F X t0) = P.expect (X t0.succ) - P.expect (X 0) := by
      unfold doobDriftStep
      rw [expect_condExp, P.expect_sub]
      rfl
    rw [hce]
    exact hgap (StoppingTime.const F t0.succ)
  have hrest_bd : ∑ t ∈ Finset.univ.erase t0, P.expect (fun ω => |doobDriftStep P F X t ω|) ≤
      ((n : ℝ) - 1) * (2 * ε) := by
    calc
      ∑ t ∈ Finset.univ.erase t0, P.expect (fun ω => |doobDriftStep P F X t ω|)
          ≤ ∑ _t ∈ Finset.univ.erase t0, (2 * ε) := by
            refine Finset.sum_le_sum fun t _ => ?_
            rw [expect_abs_doobDriftStep_eq_probe_diff P F X t]
            have hpos : F.IsMeasurableEvent t.castSucc (fun ω => 0 ≤ doobDriftStep P F X t ω) :=
              F.isMeasurableEvent_le (F.isMeasurable_const t.castSucc 0) (doobDriftStep_measurable P F X t)
            have hneg : F.IsMeasurableEvent t.castSucc (fun ω => doobDriftStep P F X t ω < 0) :=
              F.isMeasurableEvent_lt (doobDriftStep_measurable P F X t) (F.isMeasurable_const t.castSucc 0)
            have h1 := (abs_le.mp (hgap (oneStepProbe F t _ hpos))).2
            have h2 := (abs_le.mp (hgap (oneStepProbe F t _ hneg))).1
            linarith
      _ = ((Finset.univ.erase t0).card : ℝ) * (2 * ε) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((n : ℝ) - 1) * (2 * ε) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ t0), Finset.card_univ, Fintype.card_fin]
            have hn' : (1 : ℕ) ≤ n := hn
            rw [Nat.cast_sub hn', Nat.cast_one]
  linarith

/-- Helper: adjacent-pair sum bound for any real sequences `p_t` satisfying
`p_t ≤ ε₁ - c_t`, `p_t ≤ ε₁ + c_{t+1}`, and `c_0 = 0`. -/
private lemma sum_adjacent_pair_bound :
    ∀ (m : ℕ) (p : Fin m → ℝ) (c : Fin (m + 1) → ℝ) (ε₁ : ℝ),
      c 0 = 0 →
      (∀ t : Fin m, p t ≤ ε₁ - c t.castSucc) →
      (∀ t : Fin m, p t ≤ ε₁ + c t.succ) →
      ∑ t : Fin m, p t ≤ (m : ℝ) * ε₁ := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro p c ε₁ hc0 hlo hhi
    match m with
    | 0 => simp
    | 1 =>
      rw [Fin.sum_univ_one, Nat.cast_one, one_mul]
      have h := hlo 0
      have h0 : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
      rw [h0, hc0, sub_zero] at h
      exact h
    | k + 2 =>
      -- Split off the last two indices `k` and `k+1` (or first two: `0` and `1`!).
      -- Splitting off the LAST two indices preserves `c 0 = 0` directly for the induction hypothesis!
      have hsplit : ∑ t : Fin (k + 2), p t =
          (∑ t : Fin k, p ⟨t.val, by omega⟩) +
          (p ⟨k, by omega⟩ + p ⟨k + 1, by omega⟩) := by
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have hsum_eq : (∑ i : Fin k, p i.castSucc.castSucc) = ∑ t : Fin k, p ⟨t.val, by omega⟩ := rfl
        rw [hsum_eq]
        have hlast1 : (Fin.last (k + 1) : Fin (k + 2)) = ⟨k + 1, by omega⟩ := Fin.ext rfl
        have hlast0 : (Fin.last k : Fin (k + 1)).castSucc = ⟨k, by omega⟩ := Fin.ext rfl
        rw [hlast1, hlast0]
        ring
      rw [hsplit]
      have hpair : p ⟨k, by omega⟩ + p ⟨k + 1, by omega⟩ ≤ 2 * ε₁ := by
        have h1 := hhi ⟨k, by omega⟩
        have h2 := hlo ⟨k + 1, by omega⟩
        have heq : (⟨k, by omega⟩ : Fin (k + 2)).succ = (⟨k + 1, by omega⟩ : Fin (k + 2)).castSucc := by
          apply Fin.ext; simp
        rw [heq] at h1
        linarith
      have hrec := ih k (by omega)
        (fun t => p ⟨t.val, by omega⟩)
        (fun s => c ⟨s.val, by omega⟩)
        ε₁ hc0
        (fun t => hlo ⟨t.val, by omega⟩)
        (fun t => hhi ⟨t.val, by omega⟩)
      push_cast
      linarith

/-- **Theorem 3.3 (Part 3 — Exact Factor-`n` One-Step Reduction)**:
If all constant stopping times `const_t` and all one-step probe stopping times `τ_{t, A}` satisfy
`|E[X_T] - E[X_0]| ≤ ε₁`, then EVERY stopping time `τ` satisfies `|E[X_τ] - E[X_0]| ≤ n * ε₁`! -/
theorem abs_expect_stoppedValue_le_n_mul_oneStep (P : FiniteProbSpace Ω)
    (F : FiniteFiltration Ω n) (X : Fin (n + 1) → Ω → ℝ) {ε₁ : ℝ}
    (hprobe : ∀ (t : Fin n) (A : Ω → Prop) (hA : F.IsMeasurableEvent t.castSucc A),
      |P.expect (StoppingTime.stoppedValue X (oneStepProbe F t A hA)) - P.expect (X 0)| ≤ ε₁)
    (τ : StoppingTime F) :
    |P.expect (StoppingTime.stoppedValue X τ) - P.expect (X 0)| ≤ (n : ℝ) * ε₁ := by
  let c : Fin (n + 1) → ℝ := fun t => P.expect (X t) - P.expect (X 0)
  let p : Fin n → ℝ := fun t => P.expect (fun ω => max (doobDriftStep P F X t ω) 0)
  let q : Fin n → ℝ := fun t => P.expect (fun ω => max (-doobDriftStep P F X t ω) 0)
  have hc0 : c 0 = 0 := sub_self _
  have hpq_diff : ∀ t : Fin n, p t - q t = c t.succ - c t.castSucc := by
    intro t
    unfold p q
    rw [← P.expect_sub]
    have hpt : (fun ω => max (doobDriftStep P F X t ω) 0 - max (-doobDriftStep P F X t ω) 0) =
        doobDriftStep P F X t := by
      funext ω
      by_cases h : 0 ≤ doobDriftStep P F X t ω
      · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith)]; ring
    rw [hpt]
    unfold doobDriftStep
    rw [expect_condExp, P.expect_sub]
    simp only [c]
    ring
  have hp_probe : ∀ t : Fin n, p t ≤ ε₁ - c t.castSucc := by
    intro t
    have hpos : F.IsMeasurableEvent t.castSucc (fun ω => 0 ≤ doobDriftStep P F X t ω) :=
      F.isMeasurableEvent_le (F.isMeasurable_const t.castSucc 0) (doobDriftStep_measurable P F X t)
    have hpeq : p t = P.expect (StoppingTime.stoppedValue X (oneStepProbe F t _ hpos)) - P.expect (X t.castSucc) := by
      rw [expect_oneStepProbe_sub P F X t _ hpos,
        ← expect_mul_condExp P F (F.isMeasurableEvent_ind hpos) (fun ω => X t.succ ω - X t.castSucc ω)]
      unfold p
      congr 1; funext ω
      change max (doobDriftStep P F X t ω) 0 =
        ind (fun ω' => 0 ≤ doobDriftStep P F X t ω') ω * doobDriftStep P F X t ω
      by_cases h : 0 ≤ doobDriftStep P F X t ω
      · simp only [ind, h, ↓reduceIte, one_mul, max_eq_left h]
      · simp only [ind, h, ↓reduceIte, zero_mul, max_eq_right (le_of_not_ge h)]
    have hbd := (abs_le.mp (hprobe t _ hpos)).2
    simp only [c]
    linarith
  have hq_probe : ∀ t : Fin n, q t ≤ ε₁ + c t.castSucc := by
    intro t
    have hneg : F.IsMeasurableEvent t.castSucc (fun ω => doobDriftStep P F X t ω < 0) :=
      F.isMeasurableEvent_lt (doobDriftStep_measurable P F X t) (F.isMeasurable_const t.castSucc 0)
    have hqeq : q t = P.expect (X t.castSucc) - P.expect (StoppingTime.stoppedValue X (oneStepProbe F t _ hneg)) := by
      rw [← neg_sub, expect_oneStepProbe_sub P F X t _ hneg,
        ← expect_mul_condExp P F (F.isMeasurableEvent_ind hneg) (fun ω => X t.succ ω - X t.castSucc ω),
        ← P.expect_neg]
      unfold q
      congr 1; funext ω
      change max (-doobDriftStep P F X t ω) 0 =
        -(ind (fun ω' => doobDriftStep P F X t ω' < 0) ω * doobDriftStep P F X t ω)
      by_cases h : doobDriftStep P F X t ω < 0
      · simp only [ind, h, ↓reduceIte, one_mul, max_eq_left (show 0 ≤ -doobDriftStep P F X t ω by linarith)]
      · simp only [ind, h, ↓reduceIte, zero_mul, neg_zero, max_eq_right (show -doobDriftStep P F X t ω ≤ 0 by linarith)]
    have hbd := (abs_le.mp (hprobe t _ hneg)).1
    simp only [c]
    linarith
  have hp_hi : ∀ t : Fin n, p t ≤ ε₁ + c t.succ := fun t => by linarith [hpq_diff t, hq_probe t]
  have hq_hi : ∀ t : Fin n, q t ≤ ε₁ - c t.succ := fun t => by linarith [hpq_diff t, hp_probe t]
  have hsum_p : ∑ t : Fin n, p t ≤ (n : ℝ) * ε₁ :=
    sum_adjacent_pair_bound n p c ε₁ hc0 hp_probe hp_hi
  have hsum_q : ∑ t : Fin n, q t ≤ (n : ℝ) * ε₁ :=
    sum_adjacent_pair_bound n q (fun t => -c t) ε₁ (by simp [hc0])
      (fun t => by linarith [hq_probe t])
      (fun t => by linarith [hq_hi t])
  have hstep_hi : ∀ t : Fin n,
      P.expect (fun ω => ind (fun ω' => t.castSucc < τ.val ω') ω * (X t.succ ω - X t.castSucc ω)) ≤ p t := by
    intro t
    rw [← expect_mul_condExp P F (F.isMeasurableEvent_ind (τ.measurable_gt t.castSucc))
      (fun ω => X t.succ ω - X t.castSucc ω)]
    refine P.expect_mono fun ω => ?_
    change ind (fun ω' => t.castSucc < τ.val ω') ω * doobDriftStep P F X t ω ≤ max (doobDriftStep P F X t ω) 0
    by_cases h : t.castSucc < τ.val ω
    · simp only [ind, h, ↓reduceIte, one_mul]; exact le_max_left _ _
    · simp only [ind, h, ↓reduceIte, zero_mul]; exact le_max_right _ _
  have hstep_lo : ∀ t : Fin n,
      -q t ≤ P.expect (fun ω => ind (fun ω' => t.castSucc < τ.val ω') ω * (X t.succ ω - X t.castSucc ω)) := by
    intro t
    rw [← expect_mul_condExp P F (F.isMeasurableEvent_ind (τ.measurable_gt t.castSucc))
      (fun ω => X t.succ ω - X t.castSucc ω)]
    unfold q
    rw [← P.expect_neg]
    refine P.expect_mono fun ω => ?_
    change -max (-doobDriftStep P F X t ω) 0 ≤ ind (fun ω' => t.castSucc < τ.val ω') ω * doobDriftStep P F X t ω
    by_cases h : t.castSucc < τ.val ω
    · simp only [ind, h, ↓reduceIte, one_mul]; linarith [le_max_left (-doobDriftStep P F X t ω) 0]
    · simp only [ind, h, ↓reduceIte, zero_mul]; linarith [le_max_right (-doobDriftStep P F X t ω) 0]
  rw [expect_stoppedValue_sub_initial P X τ, abs_le]
  constructor
  · have h1 : -(∑ t : Fin n, q t) ≤
        ∑ t : Fin n, P.expect (fun ω => ind (fun ω' => t.castSucc < τ.val ω') ω * (X t.succ ω - X t.castSucc ω)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun t _ => hstep_lo t
    linarith
  · have h2 : ∑ t : Fin n, P.expect (fun ω => ind (fun ω' => t.castSucc < τ.val ω') ω * (X t.succ ω - X t.castSucc ω)) ≤
        ∑ t : Fin n, p t :=
      Finset.sum_le_sum fun t _ => hstep_hi t
    linarith

end SharpDriftRefinements

section SnellMidpointDistance

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- The **Snell-midpoint martingale** `M*_t = (M^U_t + M^L_t) / 2`, where `M^U` and `M^L` are
the Doob martingales of the upper and lower Snell envelopes `S` and `L`. -/
noncomputable def snellMidpointMartingale (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) (t : Fin (n + 1)) (ω : Ω) : ℝ :=
  (doobMartingale P F (snell P F X) t ω + doobMartingale P F (lowerSnell P F X) t ω) / 2

lemma lowerSnell_adapted (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {X : Fin (n + 1) → Ω → ℝ} (hadapt : F.IsAdapted X) :
    F.IsAdapted (lowerSnell P F X) := by
  intro t ω₁ ω₂ hrel
  unfold lowerSnell
  exact congrArg Neg.neg (snell_adapted P F (isAdapted_neg hadapt) t ω₁ ω₂ hrel)

lemma lowerSnell_le (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) (t : Fin (n + 1)) (ω : Ω) :
    lowerSnell P F X t ω ≤ X t ω := by
  unfold lowerSnell
  linarith [snell_ge P F (fun s ω' => -X s ω') t ω]

lemma doobMartingale_snell_ge (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {X : Fin (n + 1) → Ω → ℝ} (hadapt : F.IsAdapted X) (t : Fin (n + 1)) (ω : Ω)
    (hp : P.prob ω ≠ 0) :
    X t ω ≤ doobMartingale P F (snell P F X) t ω := by
  have hS := snell_adapted P F hadapt
  have hA_nonpos : doobPredictable P F (snell P F X) t ω ≤ 0 := by
    unfold doobPredictable
    refine Finset.sum_nonpos fun s _ => ?_
    split_ifs
    · unfold doobDriftStep
      rw [condExp_sub, condExp_of_measurable_ae P F (hS s.castSucc) hp]
      linarith [snell_ge_condExp P F X s ω]
    · exact le_rfl
  unfold doobMartingale
  linarith [snell_ge P F X t ω]

lemma doobMartingale_lowerSnell_le (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {X : Fin (n + 1) → Ω → ℝ} (hadapt : F.IsAdapted X) (t : Fin (n + 1)) (ω : Ω)
    (hp : P.prob ω ≠ 0) :
    doobMartingale P F (lowerSnell P F X) t ω ≤ X t ω := by
  have hL := lowerSnell_adapted P F hadapt
  have hA_nonneg : 0 ≤ doobPredictable P F (lowerSnell P F X) t ω := by
    unfold doobPredictable
    refine Finset.sum_nonneg fun s _ => ?_
    split_ifs
    · unfold doobDriftStep
      rw [condExp_sub, condExp_of_measurable_ae P F (hL s.castSucc) hp]
      unfold lowerSnell
      rw [condExp_neg]
      linarith [snell_ge_condExp P F (fun u ω' => -X u ω') s ω]
    · exact le_rfl
  unfold doobMartingale
  linarith [lowerSnell_le P F X t ω]

/-- The Snell-midpoint process `M*` is a true martingale! -/
theorem snellMidpointMartingale_isMartingale (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {X : Fin (n + 1) → Ω → ℝ} (hadapt : F.IsAdapted X) :
    IsMartingale P F (snellMidpointMartingale P F X) := by
  have hMU := doobMartingale_isMartingale P F (snell_adapted P F hadapt)
  have hML := doobMartingale_isMartingale P F (lowerSnell_adapted P F hadapt)
  refine ⟨fun t ω₁ ω₂ hrel => ?_, fun t A hA => ?_⟩
  · unfold snellMidpointMartingale
    rw [hMU.1 t ω₁ ω₂ hrel, hML.1 t ω₁ ω₂ hrel]
  · have hsplit :
        P.expect (fun ω => ind A ω *
          (snellMidpointMartingale P F X t.succ ω - snellMidpointMartingale P F X t.castSucc ω)) =
        (1 / 2 : ℝ) * P.expect (fun ω => ind A ω *
          (doobMartingale P F (snell P F X) t.succ ω - doobMartingale P F (snell P F X) t.castSucc ω)) +
        (1 / 2 : ℝ) * P.expect (fun ω => ind A ω *
          (doobMartingale P F (lowerSnell P F X) t.succ ω - doobMartingale P F (lowerSnell P F X) t.castSucc ω)) := by
      rw [← P.expect_const_mul, ← P.expect_const_mul, ← P.expect_add]
      congr 1; funext ω
      unfold snellMidpointMartingale
      ring
    rw [hsplit, hMU.2 t A hA, hML.2 t A hA]
    ring

/-- **Theorem 3.4 (Part 1a — Exact Upper Bound Attained by Snell-Midpoint Martingale)**:
For EVERY stopping time `τ`,
`E[|X_τ - M*_τ|] ≤ (1 / 2) * (E[S_0] - E[L_0]) = (1 / 2) * Osc(X)`. -/
theorem snell_midpoint_martingale_upper (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {X : Fin (n + 1) → Ω → ℝ} (hadapt : F.IsAdapted X) (τ : StoppingTime F) :
    P.expect (fun ω => |StoppingTime.stoppedValue X τ ω -
        StoppingTime.stoppedValue (snellMidpointMartingale P F X) τ ω|) ≤
      (P.expect (snell P F X 0) - P.expect (lowerSnell P F X 0)) / 2 := by
  have hMU := doobMartingale_isMartingale P F (snell_adapted P F hadapt)
  have hML := doobMartingale_isMartingale P F (lowerSnell_adapted P F hadapt)
  have hpt : ∀ ω, P.prob ω ≠ 0 →
      |StoppingTime.stoppedValue X τ ω - StoppingTime.stoppedValue (snellMidpointMartingale P F X) τ ω| ≤
      (StoppingTime.stoppedValue (doobMartingale P F (snell P F X)) τ ω -
        StoppingTime.stoppedValue (doobMartingale P F (lowerSnell P F X)) τ ω) / 2 := by
    intro ω hp
    unfold StoppingTime.stoppedValue snellMidpointMartingale
    have hhi := doobMartingale_snell_ge P F hadapt (τ.val ω) ω hp
    have hlo := doobMartingale_lowerSnell_le P F hadapt (τ.val ω) ω hp
    rw [abs_le]
    constructor <;> linarith
  calc
    P.expect (fun ω => |StoppingTime.stoppedValue X τ ω -
        StoppingTime.stoppedValue (snellMidpointMartingale P F X) τ ω|)
        ≤ P.expect (fun ω =>
            (StoppingTime.stoppedValue (doobMartingale P F (snell P F X)) τ ω -
              StoppingTime.stoppedValue (doobMartingale P F (lowerSnell P F X)) τ ω) / 2) :=
          P.expect_mono_ae hpt
    _ = (P.expect (StoppingTime.stoppedValue (doobMartingale P F (snell P F X)) τ) -
          P.expect (StoppingTime.stoppedValue (doobMartingale P F (lowerSnell P F X)) τ)) / 2 := by
          have h : (fun ω =>
              (StoppingTime.stoppedValue (doobMartingale P F (snell P F X)) τ ω -
                StoppingTime.stoppedValue (doobMartingale P F (lowerSnell P F X)) τ ω) / 2) =
              fun ω => (1 / 2 : ℝ) * (StoppingTime.stoppedValue (doobMartingale P F (snell P F X)) τ ω -
                StoppingTime.stoppedValue (doobMartingale P F (lowerSnell P F X)) τ ω) := by
            funext ω; ring
          rw [h, P.expect_const_mul, P.expect_sub]
          ring
    _ = (P.expect (snell P F X 0) - P.expect (lowerSnell P F X 0)) / 2 := by
          rw [optional_stopping_martingale P hMU τ, optional_stopping_martingale P hML τ]
          have h0U : doobMartingale P F (snell P F X) 0 = snell P F X 0 :=
            funext (doobMartingale_zero P F (snell P F X))
          have h0L : doobMartingale P F (lowerSnell P F X) 0 = lowerSnell P F X 0 :=
            funext (doobMartingale_zero P F (lowerSnell P F X))
          rw [h0U, h0L]

/-- **Theorem 3.4 (Part 1b — Exact Matching Lower Bound for EVERY Martingale)**:
For EVERY martingale `M`, there exists a stopping time `τ` (either the upper or lower Snell
optimal stopping time) such that
`(1 / 2) * (E[S_0] - E[L_0]) ≤ E[|X_τ - M_τ|]`.
Combined with `snell_midpoint_martingale_upper`, this establishes the exact identity
`d_opt(X, M_n) = (1 / 2) * Osc(X)`. -/
theorem snell_midpoint_martingale_lower (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {X M : Fin (n + 1) → Ω → ℝ} (hadapt : F.IsAdapted X) (hM : IsMartingale P F M) :
    ∃ τ : StoppingTime F,
      (P.expect (snell P F X 0) - P.expect (lowerSnell P F X 0)) / 2 ≤
        P.expect (fun ω => |StoppingTime.stoppedValue X τ ω - StoppingTime.stoppedValue M τ ω|) := by
  let τ₁ := optimalStoppingTime P F hadapt
  rcases exists_minimizing_stoppingTime P F hadapt with ⟨τ₂, hτ₂⟩
  have hτ₁ : P.expect (StoppingTime.stoppedValue X τ₁) = P.expect (snell P F X 0) :=
    expect_stoppedValue_optimalStoppingTime P F hadapt
  have hM1 := optional_stopping_martingale P hM τ₁
  have hM2 := optional_stopping_martingale P hM τ₂
  have hsum :
      P.expect (snell P F X 0) - P.expect (lowerSnell P F X 0) ≤
      P.expect (fun ω => |StoppingTime.stoppedValue X τ₁ ω - StoppingTime.stoppedValue M τ₁ ω|) +
      P.expect (fun ω => |StoppingTime.stoppedValue X τ₂ ω - StoppingTime.stoppedValue M τ₂ ω|) := by
    have heq : P.expect (snell P F X 0) - P.expect (lowerSnell P F X 0) =
        P.expect (fun ω => StoppingTime.stoppedValue X τ₁ ω - StoppingTime.stoppedValue M τ₁ ω) +
        P.expect (fun ω => StoppingTime.stoppedValue M τ₂ ω - StoppingTime.stoppedValue X τ₂ ω) := by
      rw [P.expect_sub, P.expect_sub, hτ₁, hτ₂, hM1, hM2]
      ring
    rw [heq]
    have h1 := le_trans (le_abs_self _) (P.abs_expect_le_expect_abs
      (fun ω => StoppingTime.stoppedValue X τ₁ ω - StoppingTime.stoppedValue M τ₁ ω))
    have h2 : P.expect (fun ω => StoppingTime.stoppedValue M τ₂ ω - StoppingTime.stoppedValue X τ₂ ω) ≤
        P.expect (fun ω => |StoppingTime.stoppedValue X τ₂ ω - StoppingTime.stoppedValue M τ₂ ω|) := by
      have ha := le_trans (le_abs_self _) (P.abs_expect_le_expect_abs
        (fun ω => StoppingTime.stoppedValue M τ₂ ω - StoppingTime.stoppedValue X τ₂ ω))
      have hsymm : (fun ω => |StoppingTime.stoppedValue M τ₂ ω - StoppingTime.stoppedValue X τ₂ ω|) =
          fun ω => |StoppingTime.stoppedValue X τ₂ ω - StoppingTime.stoppedValue M τ₂ ω| := by
        funext ω; exact abs_sub_comm _ _
      rw [hsymm] at ha
      exact ha
    linarith
  by_cases hcmp :
      (P.expect (snell P F X 0) - P.expect (lowerSnell P F X 0)) / 2 ≤
        P.expect (fun ω => |StoppingTime.stoppedValue X τ₁ ω - StoppingTime.stoppedValue M τ₁ ω|)
  · exact ⟨τ₁, hcmp⟩
  · exact ⟨τ₂, by linarith⟩

end SnellMidpointDistance

section ClippedL2Patching

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- Pointwise non-expansiveness of Euclidean clipping `clip_R(z) = max (-R) (min R z)`
toward any point `μ ∈ [-R, R]`. -/
lemma clip_nonexpansive {R μ z : ℝ} (hμ : |μ| ≤ R) :
    (μ - max (-R) (min R z)) ^ 2 ≤ (μ - z) ^ 2 := by
  have hμ' := abs_le.mp hμ
  have habs : |μ - max (-R) (min R z)| ≤ |μ - z| := by
    by_cases hhi : R ≤ z
    · have hclip : max (-R) (min R z) = R := by
        rw [min_eq_left hhi, max_eq_right (by linarith)]
      rw [hclip, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · by_cases hlo : z ≤ -R
      · have hclip : max (-R) (min R z) = -R := by
          rw [min_eq_right (by linarith), max_eq_left hlo]
        rw [hclip, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · have hclip : max (-R) (min R z) = z := by
          rw [min_eq_right (le_of_not_ge hhi), max_eq_right (le_of_not_ge hlo)]
        rw [hclip]
  nlinarith [sq_abs (μ - max (-R) (min R z)), sq_abs (μ - z), abs_nonneg (μ - max (-R) (min R z)),
    abs_nonneg (μ - z)]

/-- **Theorem 4.1 (Clipped `L²` Martingale Patching Potential Descent Lemma)**:
Given an increment `Δ` with `|Δ| ≤ R`, its conditional drift `μ = E[Δ | F_t]`,
an `F_t`-measurable drift estimate `f`, an `F_t`-measurable auditing witness `h ∈ [0, 1]`,
exact correlation `η* = E[h * (Δ - f)]`, and approximate step size `η` with `|η - η*| ≤ β |η*|`:
the clipped update `f' = clip_R(f + η * h)` is `F_t`-measurable, bounded in `[-R, R]`, and
decreases the `L²` drift potential `Ψ(f) = E[(μ - f)^2]` by at least `(1 - β^2) * (η*)^2`! -/
theorem clipped_l2_patching_descent (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (t : Fin (n + 1)) (Δ f h : Ω → ℝ) {R η β : ℝ} (hR : 0 ≤ R)
    (hΔ : ∀ ω, |Δ ω| ≤ R)
    (hf : F.IsMeasurable t f) (hh : F.IsMeasurable t h)
    (hh_range : ∀ ω, 0 ≤ h ω ∧ h ω ≤ 1)
    (hη : |η - P.expect (fun ω => h ω * (Δ ω - f ω))| ≤
      β * |P.expect (fun ω => h ω * (Δ ω - f ω))|) :
    let μ := condExp P F t Δ
    let ηstar := P.expect (fun ω => h ω * (Δ ω - f ω))
    let f' := fun ω => max (-R) (min R (f ω + η * h ω))
    F.IsMeasurable t f' ∧
    (∀ ω, |f' ω| ≤ R) ∧
    (1 - β ^ 2) * ηstar ^ 2 ≤
      P.expect (fun ω => (μ ω - f ω) ^ 2) - P.expect (fun ω => (μ ω - f' ω) ^ 2) := by
  intro μ ηstar f'
  have hμ_meas : F.IsMeasurable t μ := condExp_measurable P F t Δ
  have hμ_bdd : ∀ ω, |μ ω| ≤ R := by
    intro ω
    calc
      |condExp P F t Δ ω| ≤ condExp P F t (fun ω' => |Δ ω'|) ω := abs_condExp_le_condExp_abs P F t Δ ω
      _ ≤ condExp P F t (fun _ => R) ω := condExp_mono P F t hΔ ω
      _ ≤ R := by
            by_cases ha : atomProb P F t ω = 0
            · unfold condExp; rw [ha, div_zero]; exact hR
            · rw [condExp_of_measurable P F (F.isMeasurable_const t R) ha]
  -- Measurability of `f'`
  have hf'_meas : F.IsMeasurable t f' := by
    intro ω₁ ω₂ hrel
    dsimp only [f']
    rw [hf ω₁ ω₂ hrel, hh ω₁ ω₂ hrel]
  -- Pointwise boundedness of `f'`
  have hf'_bdd : ∀ ω, |f' ω| ≤ R := by
    intro ω
    dsimp only [f']
    rw [abs_le]
    constructor
    · exact le_max_left (-R) _
    · exact max_le (by linarith) (min_le_left R _)
  -- Orthogonal decomposition: `E[(Δ - u)^2] = E[(Δ - μ)^2] + E[(μ - u)^2]` for any `F_t`-measurable `u`.
  have horth : ∀ u : Ω → ℝ, F.IsMeasurable t u →
      P.expect (fun ω => (Δ ω - u ω) ^ 2) =
        P.expect (fun ω => (Δ ω - μ ω) ^ 2) + P.expect (fun ω => (μ ω - u ω) ^ 2) := by
    intro u hu
    have hexpand : P.expect (fun ω => (Δ ω - u ω) ^ 2) =
        P.expect (fun ω => (Δ ω - μ ω) ^ 2) + P.expect (fun ω => (μ ω - u ω) ^ 2) +
        2 * P.expect (fun ω => (μ ω - u ω) * (Δ ω - μ ω)) := by
      rw [← P.expect_const_mul, ← P.expect_add, ← P.expect_add]
      congr 1; funext ω; ring
    rw [hexpand]
    have hcross : P.expect (fun ω => (μ ω - u ω) * (Δ ω - μ ω)) = 0 := by
      have h1 : P.expect (fun ω => (μ ω - u ω) * (Δ ω - μ ω)) =
          P.expect (fun ω => (μ ω - u ω) * Δ ω) - P.expect (fun ω => (μ ω - u ω) * μ ω) := by
        rw [← P.expect_sub]; congr 1; funext ω; ring
      rw [h1, ← expect_mul_condExp P F (F.isMeasurable_sub hμ_meas hu) Δ, sub_self]
    rw [hcross, mul_zero, add_zero]
  let g : Ω → ℝ := fun ω => f ω + η * h ω
  have hg_meas : F.IsMeasurable t g :=
    F.isMeasurable_add hf (F.isMeasurable_mul (F.isMeasurable_const t η) hh)
  have hclip_le : P.expect (fun ω => (μ ω - f' ω) ^ 2) ≤ P.expect (fun ω => (μ ω - g ω) ^ 2) :=
    P.expect_mono fun ω => clip_nonexpansive (hμ_bdd ω)
  have hdrop_eq : P.expect (fun ω => (μ ω - f ω) ^ 2) - P.expect (fun ω => (μ ω - g ω) ^ 2) =
      P.expect (fun ω => (Δ ω - f ω) ^ 2) - P.expect (fun ω => (Δ ω - g ω) ^ 2) := by
    rw [horth f hf, horth g hg_meas]
    ring
  have hquad : P.expect (fun ω => (Δ ω - f ω) ^ 2) - P.expect (fun ω => (Δ ω - g ω) ^ 2) =
      2 * η * ηstar - η ^ 2 * P.expect (fun ω => h ω ^ 2) := by
    rw [← P.expect_sub]
    have hpt : (fun ω => (Δ ω - f ω) ^ 2 - (Δ ω - g ω) ^ 2) =
        fun ω => (2 * η) * (h ω * (Δ ω - f ω)) - η ^ 2 * (h ω ^ 2) := by
      funext ω; dsimp only [g]; ring
    rw [hpt, P.expect_sub, P.expect_const_mul, P.expect_const_mul]
  have hh2_le : P.expect (fun ω => h ω ^ 2) ≤ 1 := by
    calc
      P.expect (fun ω => h ω ^ 2) ≤ P.expect (fun _ => 1) := by
        refine P.expect_mono fun ω => ?_
        have ⟨h0, h1⟩ := hh_range ω
        nlinarith
      _ = 1 := P.expect_const 1
  have hsq_err : (η - ηstar) ^ 2 ≤ β ^ 2 * ηstar ^ 2 := by
    have h1 : |η - ηstar| ^ 2 ≤ (β * |ηstar|) ^ 2 := by
      have ha : 0 ≤ |η - ηstar| := abs_nonneg _
      nlinarith
    rw [sq_abs, mul_pow, sq_abs] at h1
    exact h1
  refine ⟨hf'_meas, hf'_bdd, ?_⟩
  nlinarith [sq_nonneg η]

end ClippedL2Patching

end PracticalMartingales
