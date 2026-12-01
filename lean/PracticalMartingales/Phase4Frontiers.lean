import PracticalMartingales.Phase3OP1Prime
import Mathlib.Analysis.Real.Sqrt

/-!
# Phase 4 ("Push Until It Breaks"): Exact Breaking-Point Theorems in Lean 4

This file machine-checks the core discrete breaking-point theorems from Phase 4
(`notes/phase4_online_friction.md` and `notes/phase4_lp_multidim.md`):

1. **Frontier C1 (Friction-Adjusted Stopping & Bounded-TV Multi-Switching Trading)**:
   - **Theorem P4.4(1)** (`frictionMidpoint_isMartingale`, `friction_snell_midpoint_upper`,
     `friction_snell_midpoint_lower`): For ANY adapted friction process `φ`, the shifted
     Snell-midpoint martingale `M*(φ) = (1/2)(M^{U,φ} + M^{L,φ})` attains the exact identity
     `inf_M sup_T E[|X_T - M_T| - φ_T] = (1 / 2) * Osc^{(φ)}(X)`.
   - **Theorem P4.5(1)** (`pathwise_tv_trading_upper`, `pathwise_tv_trading_lower`):
     Exact horizon-independent Pathwise-TV Trading Identity
     `sup_{‖H‖_TV ≤ L} E[∑ H_t Δ_t] = (L / 2) * Osc(X)`, attained by two-stopping-time differences.
   - **Theorem P4.5(3)** (`three_norm_trinity_n2_unbounded`):
     Explicit 2-path `n = 2` process in its natural filtration with `Osc(X) = η` yet
     `max_t ‖X_t - M_t‖_∞ ≥ (1 - η) / 2` for EVERY martingale `M`, yielding
     `d_{∞,∞} / Osc ≥ (1 - η) / (2 η) → ∞` as `η ↓ 0`.

2. **Frontier B (Online / Adversarial Practical Martingales Breaking Points)**:
   - **Theorem P4.2(1)** (`online_endogenous_det_breakdown`):
     For EVERY `T ≥ 1` and EVERY deterministic forecaster at `n = 1, M = 2`, an adaptive adversary
     forces `max(|gap(τ_+)|, |gap(τ_-)|) ≥ 1 / 4`.
   - **Theorem P4.3(2)** (`online_value_stopping_ece_identity`):
     Exact Value-Stopping ↔ Online ECE equivalence `(1 / 2) * ECE ≤ Γ_{S_val} ≤ ECE = Osc_{S_val}`
     for EVERY realization `(x_0, x_1) : Fin T → ℝ × ℝ`.

3. **Frontier C2 (Multi-Asset `ℝ^d` Geometric Breaking Points)**:
   - **Theorem P4-4(2)** (`multidim_l1_tetrahedron_three_quarters`):
     4-vertex `ℓ_1^3` tetrahedron shattering the 1D constant `1 / 2` to exact ratio `3 / 4`.
   - **Theorem P4-4(1)** (`multidim_l2_triangle_jung`):
     2D equilateral triangle shattering the 1D constant `1 / 2` to exact Jung ratio `1 / √3`.
   - **Theorem P4-5(1, 3)** (`multidim_linf_coord_upper`, `multidim_linf_exact_d_over_2`):
     Stochastic multi-asset `ℓ_∞^d` Banach `1`-summing explosion at `n = 2`, establishing the exact
     dimensional constant `Ψ_{ℓ_∞}(d, 2) = d / 2` for EVERY `d ≥ 1`!
-/

namespace PracticalMartingales

open scoped BigOperators
open Classical

/-! ## Section 1: Frontier C1 — Friction-Adjusted Stopping & Pathwise-TV Trading (Thms P4.4 & P4.5) -/

section FrontierC1FrictionAndTV

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- Shifted upper process `X^+_t = X_t - φ_t` for friction-`φ` stopping. -/
def frictionUpperProc (X φ : Fin (n + 1) → Ω → ℝ) (t : Fin (n + 1)) (ω : Ω) : ℝ :=
  X t ω - φ t ω

/-- Shifted lower process `X^-_t = X_t + φ_t` for friction-`φ` stopping. -/
def frictionLowerProc (X φ : Fin (n + 1) → Ω → ℝ) (t : Fin (n + 1)) (ω : Ω) : ℝ :=
  X t ω + φ t ω

/-- Friction-`φ` Snell-midpoint martingale `M*(φ) = (1/2)(M^{U,φ} + M^{L,φ})`. -/
noncomputable def frictionMidpoint (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X φ : Fin (n + 1) → Ω → ℝ) (t : Fin (n + 1)) (ω : Ω) : ℝ :=
  (1 / 2 : ℝ) * (doobMartingale P F (snell P F (frictionUpperProc X φ)) t ω +
    doobMartingale P F (lowerSnell P F (frictionLowerProc X φ)) t ω)

theorem frictionMidpoint_isMartingale (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {X φ : Fin (n + 1) → Ω → ℝ} (hX : F.IsAdapted X) (hφ : F.IsAdapted φ) :
    IsMartingale P F (frictionMidpoint P F X φ) := by
  have hXp : F.IsAdapted (frictionUpperProc X φ) := fun t ω₁ ω₂ hr => by
    unfold frictionUpperProc; rw [hX t ω₁ ω₂ hr, hφ t ω₁ ω₂ hr]
  have hXm : F.IsAdapted (frictionLowerProc X φ) := fun t ω₁ ω₂ hr => by
    unfold frictionLowerProc; rw [hX t ω₁ ω₂ hr, hφ t ω₁ ω₂ hr]
  have hMU := doobMartingale_isMartingale P F (snell_adapted P F hXp)
  have hML := doobMartingale_isMartingale P F (lowerSnell_adapted P F hXm)
  refine ⟨fun t ω₁ ω₂ hr => ?_, fun t A hA => ?_⟩
  · unfold frictionMidpoint; rw [hMU.1 t ω₁ ω₂ hr, hML.1 t ω₁ ω₂ hr]
  · have hsplit :
        P.expect (fun ω => ind A ω *
          (frictionMidpoint P F X φ t.succ ω - frictionMidpoint P F X φ t.castSucc ω)) =
        (1 / 2 : ℝ) * P.expect (fun ω => ind A ω *
          (doobMartingale P F (snell P F (frictionUpperProc X φ)) t.succ ω -
            doobMartingale P F (snell P F (frictionUpperProc X φ)) t.castSucc ω)) +
        (1 / 2 : ℝ) * P.expect (fun ω => ind A ω *
          (doobMartingale P F (lowerSnell P F (frictionLowerProc X φ)) t.succ ω -
            doobMartingale P F (lowerSnell P F (frictionLowerProc X φ)) t.castSucc ω)) := by
      rw [← P.expect_const_mul, ← P.expect_const_mul, ← P.expect_add]
      congr 1; funext ω; unfold frictionMidpoint; ring
    rw [hsplit, hMU.2 t A hA, hML.2 t A hA]; ring

/-- **Frontier C1 — Theorem P4.4(1a) (Friction-`φ` Snell-Midpoint Exact Upper Bound)**:
For EVERY adapted process `X`, adapted friction `φ`, and stopping time `τ`:
`E[|X_τ - M*(φ)_τ| - φ_τ] ≤ (1 / 2) * (E[U^(φ)_0] - E[L^(φ)_0]) = (1 / 2) * Osc^(φ)(X)`. -/
theorem friction_snell_midpoint_upper (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {X φ : Fin (n + 1) → Ω → ℝ} (hX : F.IsAdapted X) (hφ : F.IsAdapted φ) (τ : StoppingTime F) :
    P.expect (fun ω => |τ.stoppedValue X ω - τ.stoppedValue (frictionMidpoint P F X φ) ω| -
        τ.stoppedValue φ ω) ≤
      (P.expect (snell P F (frictionUpperProc X φ) 0) -
        P.expect (lowerSnell P F (frictionLowerProc X φ) 0)) / 2 := by
  have hXp : F.IsAdapted (frictionUpperProc X φ) := fun t ω₁ ω₂ hr => by
    unfold frictionUpperProc; rw [hX t ω₁ ω₂ hr, hφ t ω₁ ω₂ hr]
  have hXm : F.IsAdapted (frictionLowerProc X φ) := fun t ω₁ ω₂ hr => by
    unfold frictionLowerProc; rw [hX t ω₁ ω₂ hr, hφ t ω₁ ω₂ hr]
  have hMU := doobMartingale_isMartingale P F (snell_adapted P F hXp)
  have hML := doobMartingale_isMartingale P F (lowerSnell_adapted P F hXm)
  have hpt : ∀ ω, P.prob ω ≠ 0 →
      |τ.stoppedValue X ω - τ.stoppedValue (frictionMidpoint P F X φ) ω| - τ.stoppedValue φ ω ≤
      (τ.stoppedValue (doobMartingale P F (snell P F (frictionUpperProc X φ))) ω -
        τ.stoppedValue (doobMartingale P F (lowerSnell P F (frictionLowerProc X φ))) ω) / 2 := by
    intro ω hp
    unfold StoppingTime.stoppedValue frictionMidpoint
    have hhi := doobMartingale_snell_ge P F hXp (τ.val ω) ω hp
    have hlo := doobMartingale_lowerSnell_le P F hXm (τ.val ω) ω hp
    change X (τ.val ω) ω - φ (τ.val ω) ω ≤
      doobMartingale P F (snell P F (frictionUpperProc X φ)) (τ.val ω) ω at hhi
    change doobMartingale P F (lowerSnell P F (frictionLowerProc X φ)) (τ.val ω) ω ≤
      X (τ.val ω) ω + φ (τ.val ω) ω at hlo
    have habs : |X (τ.val ω) ω - (1 / 2 : ℝ) *
        (doobMartingale P F (snell P F (frictionUpperProc X φ)) (τ.val ω) ω +
          doobMartingale P F (lowerSnell P F (frictionLowerProc X φ)) (τ.val ω) ω)| ≤
        (doobMartingale P F (snell P F (frictionUpperProc X φ)) (τ.val ω) ω -
          doobMartingale P F (lowerSnell P F (frictionLowerProc X φ)) (τ.val ω) ω) / 2 +
          φ (τ.val ω) ω := by
      rw [abs_le]; constructor <;> linarith
    linarith
  calc
    P.expect (fun ω => |τ.stoppedValue X ω - τ.stoppedValue (frictionMidpoint P F X φ) ω| -
        τ.stoppedValue φ ω)
        ≤ P.expect (fun ω =>
            (τ.stoppedValue (doobMartingale P F (snell P F (frictionUpperProc X φ))) ω -
              τ.stoppedValue (doobMartingale P F (lowerSnell P F (frictionLowerProc X φ))) ω) / 2) :=
          P.expect_mono_ae hpt
    _ = (P.expect (τ.stoppedValue (doobMartingale P F (snell P F (frictionUpperProc X φ)))) -
          P.expect (τ.stoppedValue (doobMartingale P F (lowerSnell P F (frictionLowerProc X φ))))) / 2 := by
          have hfn : (fun ω =>
              (τ.stoppedValue (doobMartingale P F (snell P F (frictionUpperProc X φ))) ω -
                τ.stoppedValue (doobMartingale P F (lowerSnell P F (frictionLowerProc X φ))) ω) / 2) =
              fun ω => (1 / 2 : ℝ) *
                (τ.stoppedValue (doobMartingale P F (snell P F (frictionUpperProc X φ))) ω -
                  τ.stoppedValue (doobMartingale P F (lowerSnell P F (frictionLowerProc X φ))) ω) := by
            funext ω; ring
          rw [hfn, P.expect_const_mul, P.expect_sub]; ring
    _ = (P.expect (snell P F (frictionUpperProc X φ) 0) -
          P.expect (lowerSnell P F (frictionLowerProc X φ) 0)) / 2 := by
          rw [optional_stopping_martingale P hMU τ, optional_stopping_martingale P hML τ]
          have h0U : doobMartingale P F (snell P F (frictionUpperProc X φ)) 0 =
              snell P F (frictionUpperProc X φ) 0 := funext (doobMartingale_zero P F _)
          have h0L : doobMartingale P F (lowerSnell P F (frictionLowerProc X φ)) 0 =
              lowerSnell P F (frictionLowerProc X φ) 0 := funext (doobMartingale_zero P F _)
          rw [h0U, h0L]

/-- **Frontier C1 — Theorem P4.4(1b) (Friction-`φ` Matching Lower Bound for EVERY Martingale `M`)**:
For EVERY martingale `M`, there exists a stopping time `τ` such that
`(1 / 2) * Osc^(φ)(X) ≤ E[|X_τ - M_τ| - φ_τ]`.
Together with `friction_snell_midpoint_upper`, this establishes the exact identity
`d_opt^(φ)(X, M_n) = (1 / 2) * Osc^(φ)(X)`! -/
theorem friction_snell_midpoint_lower (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {X φ M : Fin (n + 1) → Ω → ℝ} (hX : F.IsAdapted X) (hφ : F.IsAdapted φ)
    (hM : IsMartingale P F M) :
    ∃ τ : StoppingTime F,
      (P.expect (snell P F (frictionUpperProc X φ) 0) -
        P.expect (lowerSnell P F (frictionLowerProc X φ) 0)) / 2 ≤
      P.expect (fun ω => |τ.stoppedValue X ω - τ.stoppedValue M ω| - τ.stoppedValue φ ω) := by
  have hXp : F.IsAdapted (frictionUpperProc X φ) := fun t ω₁ ω₂ hr => by
    unfold frictionUpperProc; rw [hX t ω₁ ω₂ hr, hφ t ω₁ ω₂ hr]
  have hXm : F.IsAdapted (frictionLowerProc X φ) := fun t ω₁ ω₂ hr => by
    unfold frictionLowerProc; rw [hX t ω₁ ω₂ hr, hφ t ω₁ ω₂ hr]
  let τ₁ := optimalStoppingTime P F hXp
  rcases exists_minimizing_stoppingTime P F hXm with ⟨τ₂, hτ₂⟩
  have hτ₁ := expect_stoppedValue_optimalStoppingTime P F hXp
  have hM1 := optional_stopping_martingale P hM τ₁
  have hM2 := optional_stopping_martingale P hM τ₂
  have hsum :
      P.expect (snell P F (frictionUpperProc X φ) 0) -
        P.expect (lowerSnell P F (frictionLowerProc X φ) 0) ≤
      P.expect (fun ω => |τ₁.stoppedValue X ω - τ₁.stoppedValue M ω| - τ₁.stoppedValue φ ω) +
      P.expect (fun ω => |τ₂.stoppedValue X ω - τ₂.stoppedValue M ω| - τ₂.stoppedValue φ ω) := by
    have heq :
        P.expect (snell P F (frictionUpperProc X φ) 0) -
          P.expect (lowerSnell P F (frictionLowerProc X φ) 0) =
        P.expect (fun ω => (τ₁.stoppedValue X ω - τ₁.stoppedValue M ω) - τ₁.stoppedValue φ ω) +
        P.expect (fun ω => (τ₂.stoppedValue M ω - τ₂.stoppedValue X ω) - τ₂.stoppedValue φ ω) := by
      rw [← hτ₁, ← hτ₂]
      have h1 : τ₁.stoppedValue (frictionUpperProc X φ) =
          fun ω => τ₁.stoppedValue X ω - τ₁.stoppedValue φ ω := rfl
      have h2 : τ₂.stoppedValue (frictionLowerProc X φ) =
          fun ω => τ₂.stoppedValue X ω + τ₂.stoppedValue φ ω := rfl
      rw [h1, h2, P.expect_sub, P.expect_add, P.expect_sub, P.expect_sub, P.expect_sub,
        P.expect_sub, hM1, hM2]
      ring
    rw [heq]
    refine add_le_add (P.expect_mono fun ω => ?_) (P.expect_mono fun ω => ?_)
    · linarith [le_abs_self (τ₁.stoppedValue X ω - τ₁.stoppedValue M ω)]
    · have := le_abs_self (τ₂.stoppedValue M ω - τ₂.stoppedValue X ω)
      rw [abs_sub_comm] at this
      linarith
  by_cases hcmp :
      (P.expect (snell P F (frictionUpperProc X φ) 0) -
        P.expect (lowerSnell P F (frictionLowerProc X φ) 0)) / 2 ≤
      P.expect (fun ω => |τ₁.stoppedValue X ω - τ₁.stoppedValue M ω| - τ₁.stoppedValue φ ω)
  · exact ⟨τ₁, hcmp⟩
  · exact ⟨τ₂, by linarith⟩

/-- Boundary-extended position change `w_t = H_{t-1} - H_t` (with `H_{-1} = H_n = 0`). -/
def stratWeight (H : Fin n → Ω → ℝ) (t : Fin (n + 1)) (ω : Ω) : ℝ :=
  (if h : 0 < t.val then H ⟨t.val - 1, by omega⟩ ω else 0) -
  (if h : t.val < n then H ⟨t.val, h⟩ ω else 0)

/-- Round-trip pathwise total variation `‖H‖_TV = ∑_{t=0}^n |H_{t-1} - H_t|`. -/
def pathwiseTV (H : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ t : Fin (n + 1), |stratWeight H t ω|

omit [Fintype Ω] in
/-- Exact summation by parts: `∑_{t < n} H_t (Y_{t+1} - Y_t) = ∑_{t ≤ n} (H_{t-1} - H_t) Y_t`. -/
lemma stratWeight_sum_by_parts (H : Fin n → Ω → ℝ) (Y : Fin (n + 1) → Ω → ℝ) (ω : Ω) :
    ∑ t : Fin n, H t ω * (Y t.succ ω - Y t.castSucc ω) =
      ∑ t : Fin (n + 1), stratWeight H t ω * Y t ω := by
  have h1 : ∑ t : Fin n, H t ω * (Y t.succ ω - Y t.castSucc ω) =
      (∑ t : Fin n, H t ω * Y t.succ ω) - ∑ t : Fin n, H t ω * Y t.castSucc ω := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => by ring
  have hA : ∑ t : Fin (n + 1), (if h : 0 < t.val then H ⟨t.val - 1, by omega⟩ ω else 0) * Y t ω =
      ∑ t : Fin n, H t ω * Y t.succ ω := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
  have hB : ∑ t : Fin (n + 1), (if h : t.val < n then H ⟨t.val, h⟩ ω else 0) * Y t ω =
      ∑ t : Fin n, H t ω * Y t.castSucc ω := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hlt : t.castSucc.val < n := t.isLt
    simp only [hlt, ↓reduceDIte]
    rfl
  rw [h1, ← hA, ← hB, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold stratWeight; ring

/-- **Frontier C1 — Theorem P4.5(1a) (Exact Pathwise-TV Trading Upper Bound — Horizon-Independent)**:
For EVERY predictable strategy `H` (`∀ t, F.IsMeasurable t.castSucc (H t)`) with pathwise
total variation `‖H‖_TV ≤ L` a.s.,
`E[∑_{t < n} H_t (X_{t+1} - X_t)] ≤ (L / 2) * (E[S_0] - E[L_0]) = (L / 2) * Osc(X)`. -/
theorem pathwise_tv_trading_upper (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {X : Fin (n + 1) → Ω → ℝ} (hadapt : F.IsAdapted X)
    {H : Fin n → Ω → ℝ} (hpred : ∀ t : Fin n, F.IsMeasurable t.castSucc (H t))
    {L : ℝ} (hTV : ∀ ω, P.prob ω ≠ 0 → pathwiseTV H ω ≤ L) :
    P.expect (fun ω => ∑ t : Fin n, H t ω * (X t.succ ω - X t.castSucc ω)) ≤
      (L / 2) * (P.expect (snell P F X 0) - P.expect (lowerSnell P F X 0)) := by
  let Mstar := snellMidpointMartingale P F X
  have hMstar := snellMidpointMartingale_isMartingale P F hadapt
  have hM_zero : P.expect (fun ω => ∑ t : Fin n, H t ω * (Mstar t.succ ω - Mstar t.castSucc ω)) = 0 := by
    rw [P.expect_sum]
    have hterm : ∀ t : Fin n, P.expect (fun ω => H t ω * (Mstar t.succ ω - Mstar t.castSucc ω)) = 0 := by
      intro t
      have hcond := (isMartingale_iff_condExp P F Mstar).mp hMstar
      rw [← expect_mul_condExp P F (hpred t)]
      have h0 : P.expect (fun ω => H t ω * condExp P F t.castSucc
          (fun ω' => Mstar t.succ ω' - Mstar t.castSucc ω') ω) = P.expect (fun _ => (0 : ℝ)) := by
        refine P.expect_congr_ae fun ω hp => ?_
        rw [condExp_sub, hcond.2 t ω hp,
          condExp_of_measurable_ae P F (hMstar.1 t.castSucc) hp, sub_self, mul_zero]
      rw [h0, P.expect_const]
    simp [hterm]
  have hsub : P.expect (fun ω => ∑ t : Fin n, H t ω * (X t.succ ω - X t.castSucc ω)) =
      P.expect (fun ω => ∑ t : Fin n, H t ω *
        ((X t.succ ω - Mstar t.succ ω) - (X t.castSucc ω - Mstar t.castSucc ω))) := by
    have hfn : (fun ω => ∑ t : Fin n, H t ω *
          ((X t.succ ω - Mstar t.succ ω) - (X t.castSucc ω - Mstar t.castSucc ω))) =
        fun ω => (∑ t : Fin n, H t ω * (X t.succ ω - X t.castSucc ω)) -
          ∑ t : Fin n, H t ω * (Mstar t.succ ω - Mstar t.castSucc ω) := by
      funext ω; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hfn, P.expect_sub, hM_zero, sub_zero]
  rw [hsub]
  simp_rw [stratWeight_sum_by_parts H (fun t ω => X t ω - Mstar t ω)]
  let N := snellSpreadMartingale P F X
  have hN_mart : IsMartingale P F N := snellSpreadMartingale_isMartingale P F hadapt
  have hN_cond := (isMartingale_iff_condExp P F N).mp hN_mart
  have htower : ∀ k : ℕ, k ≤ n → ∀ g : Ω → ℝ,
      F.IsMeasurable ⟨n - k, by omega⟩ g →
      P.expect (fun ω => g ω * N ⟨n - k, by omega⟩ ω) =
        P.expect (fun ω => g ω * N (Fin.last n) ω) := by
    intro k
    induction k with
    | zero => intro _ g _; rfl
    | succ m ih =>
      intro hmn g hg
      let t : Fin n := ⟨n - (m + 1), by omega⟩
      have htc : t.castSucc = ⟨n - (m + 1), by omega⟩ := Fin.ext rfl
      have hts : t.succ = ⟨n - m, by omega⟩ := by apply Fin.ext; change n - (m + 1) + 1 = n - m; omega
      have h1 : P.expect (fun ω => g ω * N t.castSucc ω) =
          P.expect (fun ω => g ω * condExp P F t.castSucc (N t.succ) ω) := by
        refine P.expect_congr_ae fun ω hp => ?_; rw [hN_cond.2 t ω hp]
      rw [← htc, h1, expect_mul_condExp P F (htc ▸ hg) (N t.succ), hts]
      exact ih (by omega) g (F.isMeasurable_mono (by show n - (m + 1) ≤ n - m; omega) hg)
  have hw_meas : ∀ t : Fin (n + 1), F.IsMeasurable t (fun ω => |stratWeight H t ω|) := by
    intro t ω₁ ω₂ hrel
    dsimp only; congr 1; unfold stratWeight
    congr 1
    · by_cases h : 0 < t.val
      · simp only [h, ↓reduceDIte]
        have hle : (⟨t.val - 1, by omega⟩ : Fin n).castSucc ≤ t := by
          change t.val - 1 ≤ t.val; omega
        exact hpred ⟨t.val - 1, by omega⟩ ω₁ ω₂ (F.refines hle hrel)
      · simp only [h, ↓reduceDIte]
    · by_cases h : t.val < n
      · simp only [h, ↓reduceDIte]
        have hle : (⟨t.val, h⟩ : Fin n).castSucc ≤ t := le_rfl
        exact hpred ⟨t.val, h⟩ ω₁ ω₂ (F.refines hle hrel)
      · simp only [h, ↓reduceDIte]
  calc
    P.expect (fun ω => ∑ t : Fin (n + 1), stratWeight H t ω * (X t ω - Mstar t ω))
        ≤ P.expect (fun ω => ∑ t : Fin (n + 1), (1 / 2 : ℝ) * (|stratWeight H t ω| * N t ω)) := by
          refine P.expect_mono_ae fun ω hp => Finset.sum_le_sum fun t _ => ?_
          have habs : |X t ω - Mstar t ω| ≤ (1 / 2 : ℝ) * N t ω := by
            unfold Mstar snellMidpointMartingale N snellSpreadMartingale
            rw [abs_le]
            constructor <;> linarith [doobMartingale_snell_ge P F hadapt t ω hp,
              doobMartingale_lowerSnell_le P F hadapt t ω hp]
          have h1 := le_abs_self (stratWeight H t ω * (X t ω - Mstar t ω))
          rw [abs_mul] at h1
          have h2 := mul_le_mul_of_nonneg_left habs (abs_nonneg (stratWeight H t ω))
          linarith
    _ = (1 / 2 : ℝ) * ∑ t : Fin (n + 1), P.expect (fun ω => |stratWeight H t ω| * N t ω) := by
          rw [P.expect_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => P.expect_const_mul _ _
    _ = (1 / 2 : ℝ) * ∑ t : Fin (n + 1), P.expect (fun ω => |stratWeight H t ω| * N (Fin.last n) ω) := by
          congr 1; refine Finset.sum_congr rfl fun t _ => ?_
          have ht_eq : (⟨n - (n - t.val), by omega⟩ : Fin (n + 1)) = t :=
            Fin.ext (by simp; omega)
          have hmeas : F.IsMeasurable ⟨n - (n - t.val), by omega⟩ (fun ω => |stratWeight H t ω|) := by
            rw [ht_eq]; exact hw_meas t
          have h := htower (n - t.val) (Nat.sub_le n t.val) (fun ω => |stratWeight H t ω|) hmeas
          simpa only [ht_eq] using h
    _ = (1 / 2 : ℝ) * P.expect (fun ω => pathwiseTV H ω * N (Fin.last n) ω) := by
          rw [← P.expect_sum]
          congr 2; funext ω; unfold pathwiseTV; rw [Finset.sum_mul]
    _ ≤ (1 / 2 : ℝ) * P.expect (fun ω => L * N (Fin.last n) ω) := by
          refine mul_le_mul_of_nonneg_left (P.expect_mono_ae fun ω hp => ?_) (by norm_num)
          exact mul_le_mul_of_nonneg_right (hTV ω hp) (snellSpreadMartingale_nonneg P F hadapt (Fin.last n) hp)
    _ = (L / 2) * (P.expect (snell P F X 0) - P.expect (lowerSnell P F X 0)) := by
          rw [P.expect_const_mul, snellSpreadMartingale_expect P F hadapt (Fin.last n)]; ring

/-- **Frontier C1 — Theorem P4.5(1b) (Exact Attainment by Two-Stopping-Time Difference)**:
For EVERY `L ≥ 0`, there exists a predictable strategy `H` with `‖H‖_TV ≤ L` EVERYWHERE
attaining `E[∑_{t < n} H_t (X_{t+1} - X_t)] = (L / 2) * (E[S_0] - E[L_0])`! -/
theorem pathwise_tv_trading_lower (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {X : Fin (n + 1) → Ω → ℝ} (hadapt : F.IsAdapted X) {L : ℝ} (hL : 0 ≤ L) :
    ∃ H : Fin n → Ω → ℝ,
      (∀ t : Fin n, F.IsMeasurable t.castSucc (H t)) ∧
      (∀ ω, pathwiseTV H ω ≤ L) ∧
      P.expect (fun ω => ∑ t : Fin n, H t ω * (X t.succ ω - X t.castSucc ω)) =
        (L / 2) * (P.expect (snell P F X 0) - P.expect (lowerSnell P F X 0)) := by
  let τ₁ := optimalStoppingTime P F hadapt
  rcases exists_minimizing_stoppingTime P F hadapt with ⟨τ₂, hτ₂⟩
  have hτ₁ := expect_stoppedValue_optimalStoppingTime P F hadapt
  let H : Fin n → Ω → ℝ := fun t ω =>
    (L / 2) * (ind (fun ω' => t.castSucc < τ₁.val ω') ω - ind (fun ω' => t.castSucc < τ₂.val ω') ω)
  have hpred : ∀ t : Fin n, F.IsMeasurable t.castSucc (H t) := by
    intro t ω₁ ω₂ hrel
    dsimp only [H]; congr 1; congr 1
    · have hiff := τ₁.measurable_gt t.castSucc ω₁ ω₂ hrel
      unfold ind
      by_cases hc : t.castSucc < τ₁.val ω₁
      · have hc2 : t.castSucc < τ₁.val ω₂ := hiff.mp hc
        simp only [hc, hc2, ↓reduceIte]
      · have hc2 : ¬ (t.castSucc < τ₁.val ω₂) := mt hiff.mpr hc
        simp only [hc, hc2, ↓reduceIte]
    · have hiff := τ₂.measurable_gt t.castSucc ω₁ ω₂ hrel
      unfold ind
      by_cases hc : t.castSucc < τ₂.val ω₁
      · have hc2 : t.castSucc < τ₂.val ω₂ := hiff.mp hc
        simp only [hc, hc2, ↓reduceIte]
      · have hc2 : ¬ (t.castSucc < τ₂.val ω₂) := mt hiff.mpr hc
        simp only [hc, hc2, ↓reduceIte]
  -- For any stopping time `τ`, `stratWeight (ind {τ > ·}) t ω = (if τ = t then 1 else 0) - (if t = 0 then 1 else 0)`!
  have hsw_single : ∀ (τ : StoppingTime F) (t : Fin (n + 1)) (ω : Ω),
      (if h : 0 < t.val then ind (fun ω' => (⟨t.val - 1, by omega⟩ : Fin n).castSucc < τ.val ω') ω else 0) -
      (if h : t.val < n then ind (fun ω' => (⟨t.val, h⟩ : Fin n).castSucc < τ.val ω') ω else 0) =
      (if τ.val ω = t then (1 : ℝ) else 0) - (if t.val = 0 then (1 : ℝ) else 0) := by
    intro τ t ω
    have hA : (if h : 0 < t.val then ind (fun ω' => (⟨t.val - 1, by omega⟩ : Fin n).castSucc < τ.val ω') ω else 0) =
        if (0 < t.val ∧ t.val ≤ (τ.val ω).val) then (1 : ℝ) else 0 := by
      by_cases h0 : 0 < t.val
      · simp only [h0, true_and, ↓reduceDIte, ind]
        have hiff : (⟨t.val - 1, by omega⟩ : Fin n).castSucc < τ.val ω ↔ t.val ≤ (τ.val ω).val := by
          change t.val - 1 < (τ.val ω).val ↔ t.val ≤ (τ.val ω).val; omega
        by_cases hle : t.val ≤ (τ.val ω).val
        · have hlt' := hiff.mpr hle
          simp only [hle, hlt', ↓reduceIte]
        · have hlt' := mt hiff.mp hle
          simp only [hle, hlt', ↓reduceIte]
      · simp only [h0, false_and, ↓reduceDIte, ↓reduceIte]
    have hB : (if h : t.val < n then ind (fun ω' => (⟨t.val, h⟩ : Fin n).castSucc < τ.val ω') ω else 0) =
        if t.val < (τ.val ω).val then (1 : ℝ) else 0 := by
      by_cases hn : t.val < n
      · simp only [hn, ↓reduceDIte, ind]
        have hiff : (⟨t.val, hn⟩ : Fin n).castSucc < τ.val ω ↔ t.val < (τ.val ω).val := Iff.rfl
        by_cases hlt : t.val < (τ.val ω).val
        · have hlt' := hiff.mpr hlt
          simp only [hlt, hlt', ↓reduceIte]
        · have hlt' := mt hiff.mp hlt
          simp only [hlt, hlt', ↓reduceIte]
      · have hnot : ¬ (t.val < (τ.val ω).val) := by
          have : (τ.val ω).val ≤ n := Nat.le_of_lt_succ (τ.val ω).isLt; omega
        simp only [hn, hnot, ↓reduceDIte, ↓reduceIte]
    rw [hA, hB]
    have heq_iff : τ.val ω = t ↔ (τ.val ω).val = t.val :=
      ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
    by_cases ht0 : t.val = 0
    · by_cases hτ0 : (τ.val ω).val = 0
      · have h1 : τ.val ω = t := heq_iff.mpr (by omega)
        have h2 : ¬ (t.val < (τ.val ω).val) := by omega
        have h3 : ¬ (0 < t.val ∧ t.val ≤ (τ.val ω).val) := by omega
        simp only [h3, ↓reduceIte]; simp only [h2, ↓reduceIte]
        simp only [h1, ↓reduceIte]; simp only [ht0, ↓reduceIte]; ring
      · have h1 : ¬ (τ.val ω = t) := fun h => hτ0 (by have := heq_iff.mp h; omega)
        have h2 : t.val < (τ.val ω).val := by omega
        have h3 : ¬ (0 < t.val ∧ t.val ≤ (τ.val ω).val) := by omega
        simp only [h3, ↓reduceIte]; simp only [h2, ↓reduceIte]
        simp only [h1, ↓reduceIte]; simp only [ht0, ↓reduceIte]
    · have hpos : 0 < t.val := by omega
      by_cases hlt : t.val < (τ.val ω).val
      · have h3 : 0 < t.val ∧ t.val ≤ (τ.val ω).val := ⟨hpos, le_of_lt hlt⟩
        have hne : ¬ (τ.val ω = t) := fun h => by have := heq_iff.mp h; omega
        simp only [h3, and_self, ↓reduceIte]; simp only [hlt, ↓reduceIte]
        simp only [hne, ↓reduceIte]; simp only [ht0, ↓reduceIte]; ring
      · by_cases heq : (τ.val ω).val = t.val
        · have h3 : 0 < t.val ∧ t.val ≤ (τ.val ω).val := ⟨hpos, le_of_eq heq.symm⟩
          have h1 : τ.val ω = t := heq_iff.mpr heq
          simp only [h3, and_self, ↓reduceIte]; simp only [hlt, ↓reduceIte]
          simp only [h1, ↓reduceIte]; simp only [ht0, ↓reduceIte]
        · have h3 : ¬ (0 < t.val ∧ t.val ≤ (τ.val ω).val) := by omega
          have hne : ¬ (τ.val ω = t) := fun h => heq (heq_iff.mp h)
          simp only [h3, ↓reduceIte]; simp only [hlt, ↓reduceIte]
          simp only [hne, ↓reduceIte]; simp only [ht0, ↓reduceIte]
  have hsw_H : ∀ t : Fin (n + 1), ∀ ω : Ω,
      stratWeight H t ω = (L / 2) * ((if τ₁.val ω = t then (1 : ℝ) else 0) -
        (if τ₂.val ω = t then (1 : ℝ) else 0)) := by
    intro t ω
    unfold stratWeight H
    have h1 := hsw_single τ₁ t ω
    have h2 := hsw_single τ₂ t ω
    by_cases hpos : 0 < t.val <;> by_cases hlt : t.val < n <;>
      simp only [hpos, hlt, ↓reduceDIte] at h1 h2 ⊢ <;> nlinarith
  have hTV : ∀ ω, pathwiseTV H ω ≤ L := by
    intro ω
    unfold pathwiseTV
    calc
      ∑ t : Fin (n + 1), |stratWeight H t ω|
          = ∑ t : Fin (n + 1), (L / 2) * |(if τ₁.val ω = t then (1 : ℝ) else 0) -
              (if τ₂.val ω = t then (1 : ℝ) else 0)| := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [hsw_H t ω, abs_mul, abs_of_nonneg (by linarith : 0 ≤ L / 2)]
      _ ≤ ∑ t : Fin (n + 1), (L / 2) * ((if τ₁.val ω = t then (1 : ℝ) else 0) +
              (if τ₂.val ω = t then (1 : ℝ) else 0)) := by
            refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (by linarith)
            have htri := abs_sub (if τ₁.val ω = t then (1 : ℝ) else 0) (if τ₂.val ω = t then (1 : ℝ) else 0)
            have ha1 : |(if τ₁.val ω = t then (1 : ℝ) else 0)| = if τ₁.val ω = t then (1 : ℝ) else 0 := by
              split_ifs <;> norm_num
            have ha2 : |(if τ₂.val ω = t then (1 : ℝ) else 0)| = if τ₂.val ω = t then (1 : ℝ) else 0 := by
              split_ifs <;> norm_num
            linarith
      _ = (L / 2) * ((∑ t : Fin (n + 1), if τ₁.val ω = t then (1 : ℝ) else 0) +
            ∑ t : Fin (n + 1), if τ₂.val ω = t then (1 : ℝ) else 0) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = (L / 2) * (1 + 1) := by simp
      _ = L := by ring
  have hval : P.expect (fun ω => ∑ t : Fin n, H t ω * (X t.succ ω - X t.castSucc ω)) =
      (L / 2) * (P.expect (snell P F X 0) - P.expect (lowerSnell P F X 0)) := by
    have hsplit : (fun ω => ∑ t : Fin n, H t ω * (X t.succ ω - X t.castSucc ω)) =
        fun ω => (L / 2) * ((τ₁.stoppedValue X ω - X 0 ω) - (τ₂.stoppedValue X ω - X 0 ω)) := by
      funext ω
      rw [stoppedValue_sub_initial X τ₁ ω, stoppedValue_sub_initial X τ₂ ω,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by dsimp only [H]; ring
    rw [hsplit, P.expect_const_mul, P.expect_sub, P.expect_sub, P.expect_sub, hτ₁, hτ₂]
    ring
  exact ⟨H, hpred, hTV, hval⟩

/-- Two-state `n = 2` space for the Three-Norm Trading Trinity blowup (`P(true) = η`, `P(false) = 1 - η`). -/
noncomputable def trinityProb (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1 / 2) : FiniteProbSpace Bool where
  prob b := if b then η else 1 - η
  prob_nonneg b := by cases b <;> simp <;> linarith
  prob_sum := by rw [Fintype.sum_bool]; simp

/-- Natural filtration of `(0, η, 1)` vs `(0, 0, 0)`: `F_0` trivial, `F_1 = F_2` discrete. -/
def trinityFiltration : FiniteFiltration Bool 2 where
  rel t ω₁ ω₂ := if t = 0 then True else ω₁ = ω₂
  refl t _ := by by_cases h : t = 0 <;> simp [h]
  symm t _ _ h := by by_cases ht : t = 0 <;> simp [ht] at h ⊢; exact h.symm
  trans t _ _ _ h₁ h₂ := by by_cases ht : t = 0 <;> simp [ht] at h₁ h₂ ⊢; exact h₁.trans h₂
  refines hle _ _ h := by
    rename_i t₁ t₂ _ _
    fin_cases t₁ <;> fin_cases t₂ <;> simp at hle h ⊢ <;> exact h

/-- Process `(0, η, 1)` on `true` and `(0, 0, 0)` on `false`. -/
def trinityProc (η : ℝ) : Fin 3 → Bool → ℝ
  | 0, _ => 0
  | 1, true => η
  | 1, false => 0
  | 2, true => 1
  | 2, false => 0

/-- **Frontier C1 — Theorem P4.5(3) (`n = 2` Unbounded `d_{∞,∞} / Osc` Blowup)**:
On the 2-path `n = 2` natural-filtration process `(0, η, 1)` w.p. `η`, `(0, 0, 0)` w.p. `1 - η`:
1. Exact oscillation `E[S_0] - E[L_0] = η`;
2. For EVERY martingale `M`, `(1 - η) / 2 ≤ max |X 1 true - M 1 true| |X 2 true - M 2 true|`!
Hence `d_{∞,∞}(X, M_2) / Osc(X) ≥ (1 - η) / (2 η) → ∞` as `η ↓ 0`! -/
theorem three_norm_trinity_n2_unbounded {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    let P := trinityProb η hη0 hη1
    let F := trinityFiltration
    let X := trinityProc η
    F.IsAdapted X ∧
    P.expect (snell P F X 0) - P.expect (lowerSnell P F X 0) = η ∧
    (∀ M : Fin 3 → Bool → ℝ, IsMartingale P F M →
      (1 - η) / 2 ≤ max |X 1 true - M 1 true| |X 2 true - M 2 true|) := by
  intro P F X
  have hadapt : F.IsAdapted X := by
    intro t ω₁ ω₂ hrel
    fin_cases t
    · rfl
    · simp [F, trinityFiltration] at hrel; rw [hrel]
    · simp [F, trinityFiltration] at hrel; rw [hrel]
  -- Exact conditional expectations on `trinityFiltration`
  have hce1 : ∀ (g : Bool → ℝ) (b : Bool), condExp P F 1 g b = g b := by
    intro g b
    have hatom : F.atom 1 b = {b} := by
      ext b'; rw [FiniteFiltration.mem_atom, Finset.mem_singleton]
      simp [F, trinityFiltration, eq_comm]
    unfold condExp atomProb
    rw [hatom, Finset.sum_singleton, Finset.sum_singleton]
    have hp : P.prob b ≠ 0 := by cases b <;> simp [P, trinityProb] <;> linarith
    field_simp [hp]
  have hce0 : ∀ (g : Bool → ℝ) (b : Bool), condExp P F 0 g b = η * g true + (1 - η) * g false := by
    intro g b
    have hatom : F.atom 0 b = Finset.univ := by
      ext b'; rw [FiniteFiltration.mem_atom]; simp [F, trinityFiltration]
    unfold condExp atomProb
    rw [hatom, P.prob_sum, div_one, Fintype.sum_bool]
    simp [P, trinityProb]
  have hS0 : P.expect (snell P F X 0) = η := by
    have hS1_t : snell P F X 1 true = 1 := by
      rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, snell_castSucc,
        show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl, hce1,
        show (1 : Fin 2).succ = Fin.last 2 from rfl, snell_last]
      change max η (1 : ℝ) = 1
      exact max_eq_right (by linarith)
    have hS1_f : snell P F X 1 false = 0 := by
      rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, snell_castSucc,
        show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl, hce1,
        show (1 : Fin 2).succ = Fin.last 2 from rfl, snell_last]
      change max (0 : ℝ) (0 : ℝ) = 0; simp
    have hS0_pt : ∀ b, snell P F X 0 b = η := by
      intro b
      rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, snell_castSucc,
        show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl,
        show (0 : Fin 2).succ = 1 from rfl, hce0, hS1_t, hS1_f]
      change max (0 : ℝ) (η * 1 + (1 - η) * 0) = η
      rw [mul_one, mul_zero, add_zero]
      exact max_eq_right (le_of_lt hη0)
    rw [show snell P F X 0 = fun _ => η from funext hS0_pt, P.expect_const]
  have hL0 : P.expect (lowerSnell P F X 0) = 0 := by
    have hS1_t : snell P F (fun t b => -X t b) 1 true = -η := by
      rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, snell_castSucc,
        show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl, hce1,
        show (1 : Fin 2).succ = Fin.last 2 from rfl, snell_last]
      change max (-η) (-1 : ℝ) = -η
      exact max_eq_left (by linarith)
    have hS1_f : snell P F (fun t b => -X t b) 1 false = 0 := by
      rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, snell_castSucc,
        show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl, hce1,
        show (1 : Fin 2).succ = Fin.last 2 from rfl, snell_last]
      change max (-0 : ℝ) (-0 : ℝ) = 0; simp
    have hL0_pt : ∀ b, lowerSnell P F X 0 b = 0 := by
      intro b
      unfold lowerSnell
      rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, snell_castSucc,
        show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl,
        show (0 : Fin 2).succ = 1 from rfl, hce0, hS1_t, hS1_f]
      change -(max (-0 : ℝ) (η * -η + (1 - η) * 0)) = 0
      have hneg : η * -η + (1 - η) * 0 ≤ 0 := by nlinarith
      rw [neg_zero, max_eq_left hneg, neg_zero]
    rw [show lowerSnell P F X 0 = fun _ => (0 : ℝ) from funext hL0_pt, P.expect_const]
  refine ⟨hadapt, by rw [hS0, hL0, sub_zero], ?_⟩
  intro M hM
  have hcond := (isMartingale_iff_condExp P F M).mp hM
  have hp_t : P.prob true ≠ 0 := by simp [P, trinityProb]; linarith
  have hM12 : M 2 true = M 1 true := by
    have h := hcond.2 (1 : Fin 2) true hp_t
    change condExp P F 1 (M 2) true = M 1 true at h
    rw [hce1] at h; exact h
  rw [hM12]
  change (1 - η) / 2 ≤ max |η - M 1 true| |1 - M 1 true|
  have htri : (1 - η) ≤ |η - M 1 true| + |1 - M 1 true| := by
    have h := abs_add_le (1 - M 1 true) (M 1 true - η)
    rw [abs_sub_comm (M 1 true) η] at h
    have heq : 1 - M 1 true + (M 1 true - η) = 1 - η := by ring
    rw [heq, abs_of_pos (by linarith : 0 < 1 - η)] at h
    linarith
  have h1 : |η - M 1 true| ≤ max |η - M 1 true| |1 - M 1 true| := le_max_left _ _
  have h2 : |1 - M 1 true| ≤ max |η - M 1 true| |1 - M 1 true| := le_max_right _ _
  linarith

end FrontierC1FrictionAndTV

/-! ## Section 2: Frontier B — Online / Adversarial MPP Breaking Points (Thms P4.2 & P4.3) -/

section FrontierBOnlineBreakingPoints

/-- **Frontier B — Theorem P4.2(1) (Deterministic Endogenous Breakdown at `n = 1, M = 2`)**:
For EVERY `T ≥ 1` and EVERY deterministic forecaster outputting predictions `x0 : Fin T → ℝ`
in `[0, 1]`, the adaptive adversary `x1 r := if 1 / 2 ≤ x0 r then 0 else 1` (in `[0, 1]`)
forces the empirical stopping gap on `{X_0 ≥ 1/2}` or `{X_0 < 1/2}` to be at least `1 / 4`! -/
theorem online_endogenous_det_breakdown {T : ℕ} (hT : 1 ≤ T)
    (x0 : Fin T → ℝ) (_hx0_lo : ∀ r, 0 ≤ x0 r) (_hx0_hi : ∀ r, x0 r ≤ 1) :
    let x1 : Fin T → ℝ := fun r => if 1 / 2 ≤ x0 r then 0 else 1
    (∀ r, 0 ≤ x1 r ∧ x1 r ≤ 1) ∧
    (1 / 4 : ℝ) ≤
      max |((1 : ℝ) / (T : ℝ)) * ∑ r : Fin T, if 1 / 2 ≤ x0 r then x1 r - x0 r else 0|
          |((1 : ℝ) / (T : ℝ)) * ∑ r : Fin T, if x0 r < 1 / 2 then x1 r - x0 r else 0| := by
  intro x1
  refine ⟨fun r => by dsimp only [x1]; split_ifs <;> norm_num, ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hpos_sum :
      ((1 : ℝ) / (T : ℝ)) * (∑ r : Fin T, if 1 / 2 ≤ x0 r then (1 / 2 : ℝ) else 0) ≤
        |((1 : ℝ) / (T : ℝ)) * ∑ r : Fin T, if 1 / 2 ≤ x0 r then x1 r - x0 r else 0| := by
    have hneg_le : ∑ r : Fin T, (if 1 / 2 ≤ x0 r then x1 r - x0 r else 0) ≤
        -(∑ r : Fin T, if 1 / 2 ≤ x0 r then (1 / 2 : ℝ) else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun r _ => ?_
      by_cases h : 1 / 2 ≤ x0 r
      · simp only [h, ↓reduceIte, x1]; linarith
      · simp only [h, ↓reduceIte, neg_zero, le_rfl]
    have hmul := mul_le_mul_of_nonneg_left hneg_le (by positivity : (0 : ℝ) ≤ 1 / (T : ℝ))
    have habs := neg_le_abs (((1 : ℝ) / (T : ℝ)) * ∑ r : Fin T, if 1 / 2 ≤ x0 r then x1 r - x0 r else 0)
    linarith
  have hneg_sum :
      ((1 : ℝ) / (T : ℝ)) * (∑ r : Fin T, if x0 r < 1 / 2 then (1 / 2 : ℝ) else 0) ≤
        |((1 : ℝ) / (T : ℝ)) * ∑ r : Fin T, if x0 r < 1 / 2 then x1 r - x0 r else 0| := by
    have hge : ∑ r : Fin T, (if x0 r < 1 / 2 then (1 / 2 : ℝ) else 0) ≤
        ∑ r : Fin T, if x0 r < 1 / 2 then x1 r - x0 r else 0 := by
      refine Finset.sum_le_sum fun r _ => ?_
      by_cases h : x0 r < 1 / 2
      · have hnot : ¬ (1 / 2 ≤ x0 r) := not_le_of_gt h
        simp only [h, hnot, ↓reduceIte, x1]; linarith
      · simp only [h, ↓reduceIte, le_rfl]
    have hmul := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ 1 / (T : ℝ))
    have habs := le_abs_self (((1 : ℝ) / (T : ℝ)) * ∑ r : Fin T, if x0 r < 1 / 2 then x1 r - x0 r else 0)
    linarith
  have htot :
      ((1 : ℝ) / (T : ℝ)) * (∑ r : Fin T, if 1 / 2 ≤ x0 r then (1 / 2 : ℝ) else 0) +
      ((1 : ℝ) / (T : ℝ)) * (∑ r : Fin T, if x0 r < 1 / 2 then (1 / 2 : ℝ) else 0) = 1 / 2 := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    have hpt : ∀ r : Fin T,
        (if 1 / 2 ≤ x0 r then (1 / 2 : ℝ) else 0) + (if x0 r < 1 / 2 then (1 / 2 : ℝ) else 0) = 1 / 2 := by
      intro r
      by_cases h : 1 / 2 ≤ x0 r
      · have hnot : ¬ (x0 r < 1 / 2) := not_lt.mpr h
        simp only [h, hnot, ↓reduceIte, add_zero]
      · have hlt : x0 r < 1 / 2 := lt_of_not_ge h
        simp only [h, hlt, ↓reduceIte, zero_add]
    simp_rw [hpt]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hT_pos]
  have h1 := le_max_left
      |((1 : ℝ) / (T : ℝ)) * ∑ r : Fin T, if 1 / 2 ≤ x0 r then x1 r - x0 r else 0|
      |((1 : ℝ) / (T : ℝ)) * ∑ r : Fin T, if x0 r < 1 / 2 then x1 r - x0 r else 0|
  have h2 := le_max_right
      |((1 : ℝ) / (T : ℝ)) * ∑ r : Fin T, if 1 / 2 ≤ x0 r then x1 r - x0 r else 0|
      |((1 : ℝ) / (T : ℝ)) * ∑ r : Fin T, if x0 r < 1 / 2 then x1 r - x0 r else 0|
  linarith

/-- **Frontier B — Theorem P4.3(2) (Exact Value-Stopping ↔ Online ECE Equivalence)**:
For EVERY `T ≥ 1` and EVERY realization `(x0, x1) : Fin T → ℝ × ℝ`, letting
`vals := Finset.univ.image x0`, `d v := (1 / T) ∑_{r : x0 r = v} (x1 r - x0 r)`,
`ECE := ∑_{v ∈ vals} |d v|`, and `gap E := (1 / T) ∑_{r : x0 r ∈ E} (x1 r - x0 r)`:
1. `∀ E : Set ℝ, |gap E| ≤ ECE`;
2. `∃ E_pos E_neg : Set ℝ, gap E_pos - gap E_neg = ECE` (exact `Osc_{S_val} = ECE`);
3. `∃ E_star : Set ℝ, ECE / 2 ≤ |gap E_star|` (`(1 / 2) * ECE ≤ Γ_{S_val} ≤ ECE`). -/
theorem online_value_stopping_ece_identity {T : ℕ} (x0 x1 : Fin T → ℝ) :
    let vals : Finset ℝ := Finset.univ.image x0
    let d : ℝ → ℝ := fun v => ((1 : ℝ) / (T : ℝ)) * ∑ r : Fin T, if x0 r = v then x1 r - x0 r else 0
    let ece : ℝ := ∑ v ∈ vals, |d v|
    let gap : Set ℝ → ℝ := fun E => ((1 : ℝ) / (T : ℝ)) * ∑ r : Fin T, if x0 r ∈ E then x1 r - x0 r else 0
    (∀ E : Set ℝ, |gap E| ≤ ece) ∧
    (∃ E_pos E_neg : Set ℝ, gap E_pos - gap E_neg = ece) ∧
    (∃ E_star : Set ℝ, ece / 2 ≤ |gap E_star|) := by
  intro vals d ece gap
  -- Key fiber decomposition: for EVERY `E : Set ℝ`, `gap E = ∑ v ∈ vals, if v ∈ E then d v else 0`!
  have hfiber : ∀ E : Set ℝ, gap E = ∑ v ∈ vals, if v ∈ E then d v else 0 := by
    intro E
    dsimp only [gap, d]
    have hinner : ∑ r : Fin T, (if x0 r ∈ E then x1 r - x0 r else 0) =
        ∑ v ∈ vals, if v ∈ E then (∑ r : Fin T, if x0 r = v then x1 r - x0 r else 0) else 0 := by
      have hswap :
          ∑ v ∈ vals, (if v ∈ E then ∑ r : Fin T, (if x0 r = v then x1 r - x0 r else 0) else 0) =
          ∑ r : Fin T, ∑ v ∈ vals, (if v ∈ E then (if x0 r = v then x1 r - x0 r else 0) else 0) := by
        calc
          ∑ v ∈ vals, (if v ∈ E then ∑ r : Fin T, (if x0 r = v then x1 r - x0 r else 0) else 0)
              = ∑ v ∈ vals, ∑ r : Fin T, (if v ∈ E then (if x0 r = v then x1 r - x0 r else 0) else 0) := by
                refine Finset.sum_congr rfl fun v _ => ?_
                by_cases h : v ∈ E <;> simp [h]
          _ = ∑ r : Fin T, ∑ v ∈ vals, (if v ∈ E then (if x0 r = v then x1 r - x0 r else 0) else 0) :=
                Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hmem : x0 r ∈ vals := Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      have hrest : ∑ v ∈ vals.erase (x0 r),
          (if v ∈ E then (if x0 r = v then x1 r - x0 r else 0) else 0) = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        have hne : x0 r ≠ v := Ne.symm (Finset.mem_erase.mp hv).1
        simp [hne]
      rw [hrest, add_zero]
      simp
    rw [hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : v ∈ E <;> simp [h]
  -- Part 1: `|gap E| ≤ ece`
  have h1 : ∀ E : Set ℝ, |gap E| ≤ ece := by
    intro E
    rw [hfiber E]
    calc
      |∑ v ∈ vals, if v ∈ E then d v else 0|
          ≤ ∑ v ∈ vals, |if v ∈ E then d v else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ vals, |d v| := by
            refine Finset.sum_le_sum fun v _ => ?_
            split_ifs <;> simp
  -- Part 2: `E_pos = {v | 0 ≤ d v}`, `E_neg = {v | d v < 0}` attain `gap E_pos - gap E_neg = ece`!
  let E_pos : Set ℝ := {v : ℝ | 0 ≤ d v}
  let E_neg : Set ℝ := {v : ℝ | d v < 0}
  have h2 : gap E_pos - gap E_neg = ece := by
    rw [hfiber E_pos, hfiber E_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : 0 ≤ d v
    · have hnot : ¬ (d v < 0) := not_lt.mpr h
      have hmem1 : v ∈ E_pos := h
      have hmem2 : v ∉ E_neg := hnot
      simp only [hmem1, hmem2, ↓reduceIte, sub_zero, abs_of_nonneg h]
    · have hlt : d v < 0 := lt_of_not_ge h
      have hmem1 : v ∉ E_pos := h
      have hmem2 : v ∈ E_neg := hlt
      simp only [hmem1, hmem2, ↓reduceIte, zero_sub, abs_of_neg hlt]
  -- Part 3: `ece / 2 ≤ max |gap E_pos| |gap E_neg|`
  have h3 : ∃ E_star : Set ℝ, ece / 2 ≤ |gap E_star| := by
    have htri : ece ≤ |gap E_pos| + |gap E_neg| := by
      rw [← h2]
      exact le_trans (le_abs_self _) (abs_sub _ _)
    by_cases hcmp : ece / 2 ≤ |gap E_pos|
    · exact ⟨E_pos, hcmp⟩
    · exact ⟨E_neg, by linarith⟩
  exact ⟨h1, ⟨E_pos, E_neg, h2⟩, h3⟩

end FrontierBOnlineBreakingPoints

/-! ## Section 3: Frontier C2 — Multi-Asset `ℝ^d` Geometric Breaking Points (Thms P4-4 & P4-5) -/

section FrontierC2MultiAssetShattering

/-- 4-vertex `ℓ_1^3` tetrahedron `(1,0,0), (0,1,0), (0,0,1), (1,1,1)`. -/
def tetrahedronVerts : Fin 4 → Fin 3 → ℝ
  | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0
  | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1
  | 3, _ => 1

/-- **Frontier C2 — Theorem P4-4(2) (Deterministic `ℓ_1^3` Tetrahedron Shattering — Exact `3 / 4 > 1 / 2`)**:
The 4 vertices `v_0, v_1, v_2, v_3 ∈ ℝ^3` have exact pairwise `ℓ_1` diameter `2`, yet for EVERY
center `m : Fin 3 → ℝ`, `max_i ‖v_i - m‖_1 ≥ 3 / 2` (attained at `m = (1/2, 1/2, 1/2)`),
shattering the 1D Snell-midpoint ratio `1 / 2` to exact `3 / 4`! -/
theorem multidim_l1_tetrahedron_three_quarters :
    (∀ i j : Fin 4, i ≠ j → ∑ k : Fin 3, |tetrahedronVerts i k - tetrahedronVerts j k| = 2) ∧
    (∀ m : Fin 3 → ℝ, ∃ i : Fin 4, (3 / 2 : ℝ) ≤ ∑ k : Fin 3, |tetrahedronVerts i k - m k|) ∧
    (∀ i : Fin 4, ∑ k : Fin 3, |tetrahedronVerts i k - (1 / 2 : ℝ)| = 3 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hne
    fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_three, tetrahedronVerts] <;> norm_num
  · intro m
    have hsum : (6 : ℝ) ≤ ∑ i : Fin 4, ∑ k : Fin 3, |tetrahedronVerts i k - m k| := by
      rw [Fin.sum_univ_four]
      simp only [Fin.sum_univ_three, tetrahedronVerts]
      have h0 : (1 : ℝ) ≤ |1 - m 0| + |0 - m 0| := by
        have := abs_add_le (1 - m 0) (m 0)
        rw [zero_sub, abs_neg]; simpa using this
      have h1 : (1 : ℝ) ≤ |1 - m 1| + |0 - m 1| := by
        have := abs_add_le (1 - m 1) (m 1)
        rw [zero_sub, abs_neg]; simpa using this
      have h2 : (1 : ℝ) ≤ |1 - m 2| + |0 - m 2| := by
        have := abs_add_le (1 - m 2) (m 2)
        rw [zero_sub, abs_neg]; simpa using this
      linarith
    by_contra hall
    push Not at hall
    have hlt : ∑ i : Fin 4, ∑ k : Fin 3, |tetrahedronVerts i k - m k| < ∑ _i : Fin 4, (3 / 2 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hall i
    norm_num at hlt
    linarith
  · intro i
    fin_cases i <;> simp [Fin.sum_univ_three, tetrahedronVerts] <;> norm_num

/-- Standard basis vertices of the regular 2-simplex (equilateral triangle of diameter `√2`). -/
def simplex2Verts : Fin 3 → Fin 3 → ℝ := fun i k => if i = k then 1 else 0

/-- **Frontier C2 — Theorem P4-4(1) (Deterministic 2D Equilateral Triangle Jung Shattering — Exact `1 / √3 > 1 / 2`)**:
The 3 vertices `e_0, e_1, e_2` of the regular 2-simplex have exact Euclidean diameter `√2`
(squared distance `2`), yet for EVERY center `m : Fin 3 → ℝ`,
`∃ i, 2 / 3 ≤ ∑_k (e_i k - m k)^2` (attained with equality `2 / 3` at `m = (1/3, 1/3, 1/3)`),
so `max_i ‖e_i - m‖_2 ≥ √(2/3) = (1 / √3) * √2`, shattering `1 / 2` to exact Jung constant `1 / √3`! -/
theorem multidim_l2_triangle_jung :
    (∀ i j : Fin 3, i ≠ j → Real.sqrt (∑ k : Fin 3, (simplex2Verts i k - simplex2Verts j k) ^ 2) = Real.sqrt 2) ∧
    (∀ m : Fin 3 → ℝ, ∃ i : Fin 3,
      (1 / Real.sqrt 3) * Real.sqrt 2 ≤ Real.sqrt (∑ k : Fin 3, (simplex2Verts i k - m k) ^ 2)) ∧
    (∀ i : Fin 3,
      Real.sqrt (∑ k : Fin 3, (simplex2Verts i k - (1 / 3 : ℝ)) ^ 2) = (1 / Real.sqrt 3) * Real.sqrt 2) := by
  have hsqrt_eq : (1 / Real.sqrt 3) * Real.sqrt 2 = Real.sqrt (2 / 3) := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro i j hne
    congr 1
    fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_three, simplex2Verts] <;> norm_num
  · intro m
    have hsum : (2 : ℝ) ≤ ∑ i : Fin 3, ∑ k : Fin 3, (simplex2Verts i k - m k) ^ 2 := by
      simp only [Fin.sum_univ_three, simplex2Verts]
      norm_num
      nlinarith [sq_nonneg (m 0 - 1 / 3), sq_nonneg (m 1 - 1 / 3), sq_nonneg (m 2 - 1 / 3)]
    have hex_sq : ∃ i : Fin 3, (2 / 3 : ℝ) ≤ ∑ k : Fin 3, (simplex2Verts i k - m k) ^ 2 := by
      by_contra hall
      push Not at hall
      have hlt : ∑ i : Fin 3, ∑ k : Fin 3, (simplex2Verts i k - m k) ^ 2 < ∑ _i : Fin 3, (2 / 3 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hall i
      norm_num at hlt
      linarith
    rcases hex_sq with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [hsqrt_eq]
    exact Real.sqrt_le_sqrt hi
  · intro i
    rw [hsqrt_eq]
    congr 1
    fin_cases i <;> simp [Fin.sum_univ_three, simplex2Verts] <;> norm_num

/-- **Frontier C2 — Theorem P4-5(1) (Universal Coordinatewise `ℓ_∞^d` Upper Bound `Ψ_{ℓ_∞}(d, n) ≤ d / 2`)**:
For EVERY dimension `d ≥ 1`, EVERY horizon `n`, EVERY adapted `ℝ^d`-valued process `X` whose
coordinate oscillations are bounded by `osc`, the coordinatewise Snell-midpoint martingale
`M i := snellMidpointMartingale P F (X i)` satisfies, for EVERY stopping time `τ`:
`E[max_{i < d} |X_{i, τ} - M_{i, τ}|] ≤ (d / 2) * osc`! -/
theorem multidim_linf_coord_upper {Ω : Type*} [Fintype Ω] {n d : ℕ} (hd : 1 ≤ d)
    (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin d → Fin (n + 1) → Ω → ℝ) (hadapt : ∀ i, F.IsAdapted (X i))
    {osc : ℝ} (hosc : ∀ i : Fin d, P.expect (snell P F (X i) 0) - P.expect (lowerSnell P F (X i) 0) ≤ osc)
    (τ : StoppingTime F) :
    have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)
    P.expect (fun ω => Finset.univ.sup' hne
      (fun i : Fin d => |τ.stoppedValue (X i) ω - τ.stoppedValue (snellMidpointMartingale P F (X i)) ω|)) ≤
      ((d : ℝ) / 2) * osc := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)
  calc
    P.expect (fun ω => Finset.univ.sup' hne
        (fun i : Fin d => |τ.stoppedValue (X i) ω - τ.stoppedValue (snellMidpointMartingale P F (X i)) ω|))
        ≤ P.expect (fun ω => ∑ i : Fin d,
            |τ.stoppedValue (X i) ω - τ.stoppedValue (snellMidpointMartingale P F (X i)) ω|) := by
          refine P.expect_mono fun ω => Finset.sup'_le _ _ fun i _ => ?_
          exact Finset.single_le_sum (f := fun j : Fin d =>
            |τ.stoppedValue (X j) ω - τ.stoppedValue (snellMidpointMartingale P F (X j)) ω|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    _ = ∑ i : Fin d, P.expect (fun ω =>
          |τ.stoppedValue (X i) ω - τ.stoppedValue (snellMidpointMartingale P F (X i)) ω|) :=
          P.expect_sum Finset.univ _
    _ ≤ ∑ i : Fin d, (P.expect (snell P F (X i) 0) - P.expect (lowerSnell P F (X i) 0)) / 2 :=
          Finset.sum_le_sum fun i _ => snell_midpoint_martingale_upper P F (hadapt i) τ
    _ ≤ ∑ _i : Fin d, osc / 2 := Finset.sum_le_sum fun i _ => by linarith [hosc i]
    _ = ((d : ℝ) / 2) * osc := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Uniform probability space on `Fin d × Bool` (`2d` outcomes, `d ≥ 1`). -/
noncomputable def impulseProb (d : ℕ) (hd : 1 ≤ d) : FiniteProbSpace (Fin d × Bool) where
  prob _ := (1 : ℝ) / (2 * (d : ℝ))
  prob_nonneg _ := by positivity
  prob_sum := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul]
    push_cast
    field_simp [ne_of_gt hd_pos]

/-- Horizon-2 impulse filtration on `Fin d × Bool`: `F_0` trivial, `F_1 = F_2` discrete. -/
def impulseFiltration (d : ℕ) : FiniteFiltration (Fin d × Bool) 2 where
  rel t ω₁ ω₂ := if t = 0 then True else ω₁ = ω₂
  refl t _ := by by_cases h : t = 0 <;> simp [h]
  symm t _ _ h := by by_cases ht : t = 0 <;> simp [ht] at h ⊢; exact h.symm
  trans t _ _ _ h₁ h₂ := by by_cases ht : t = 0 <;> simp [ht] at h₁ h₂ ⊢; exact h₁.trans h₂
  refines hle _ _ h := by
    rename_i t₁ t₂ _ _
    fin_cases t₁ <;> fin_cases t₂ <;> simp at hle h ⊢ <;> exact h

/-- Symmetric impulse process `X_0 = 0`, `X_1(i, b) = ±e_i`, `X_2 = 0` in `ℝ^d`. -/
def impulseProc (d : ℕ) (coord : Fin d) : Fin 3 → Fin d × Bool → ℝ
  | 0, _ => 0
  | 1, ω => if ω.1 = coord then (if ω.2 then 1 else -1) else 0
  | 2, _ => 0

/-- **Frontier C2 — Theorem P4-5(3) (Exact Stochastic Multi-Asset `ℓ_∞^d` Explosion `Ψ_{ℓ_∞}(d, 2) = d / 2`)**:
For EVERY dimension `d ≥ 1`, on the `2d`-path horizon-`2` trivial-`F_0` symmetric impulse process
`X = (0, σ e_I, 0)` in the unit `ℓ_∞^d`-ball:
1. Every coordinate `X i` is adapted and `|X i t ω| ≤ 1`;
2. **Weak `ℓ_∞`-oscillation is `≤ 1 / d`** (for EVERY unit `ℓ_1`-vector `u` with `∑ |u_i| ≤ 1`,
   the 1D projection `Y_u = ∑ u_i X_i` has exact oscillation `E[S_0(Y_u)] - E[L_0(Y_u)] ≤ 1 / d`);
3. **Optimal `ℓ_∞^d`-distance is `≥ 1 / 2` for EVERY `ℝ^d`-valued martingale `M`**:
   `1 / 2 ≤ max (E[‖X_1 - M_1‖_∞]) (E[‖X_2 - M_2‖_∞])`!
Together with `multidim_linf_coord_upper`, this proves the **EXACT EQUALITY `Ψ_{ℓ_∞}(d, 2) = d / 2`**
for EVERY `d ≥ 1` (contrasting with deterministic `1 / 2` in `ℓ_∞^d`)! -/
theorem multidim_linf_exact_d_over_2 {d : ℕ} (hd : 1 ≤ d) :
    let P := impulseProb d hd
    let F := impulseFiltration d
    let X := impulseProc d
    have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)
    (∀ i, F.IsAdapted (X i)) ∧
    (∀ i t ω, |X i t ω| ≤ 1) ∧
    (∀ u : Fin d → ℝ, (∑ i : Fin d, |u i|) ≤ 1 →
      let Yu : Fin 3 → Fin d × Bool → ℝ := fun t ω => ∑ i : Fin d, u i * X i t ω
      P.expect (snell P F Yu 0) - P.expect (lowerSnell P F Yu 0) ≤ 1 / (d : ℝ)) ∧
    (∀ M : Fin d → Fin 3 → Fin d × Bool → ℝ, (∀ i, IsMartingale P F (M i)) →
      (1 / 2 : ℝ) ≤
        max (P.expect (fun ω => Finset.univ.sup' hne (fun i : Fin d => |X i 1 ω - M i 1 ω|)))
            (P.expect (fun ω => Finset.univ.sup' hne (fun i : Fin d => |X i 2 ω - M i 2 ω|)))) := by
  intro P F X
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hadapt : ∀ i, F.IsAdapted (X i) := by
    intro i t ω₁ ω₂ hrel
    fin_cases t
    · rfl
    · simp [F, impulseFiltration] at hrel; rw [hrel]
    · simp [F, impulseFiltration] at hrel; rw [hrel]
  have hbdd : ∀ i t ω, |X i t ω| ≤ 1 := by
    intro i t ω
    fin_cases t
    · simp [X, impulseProc]
    · dsimp only [X, impulseProc]
      split_ifs <;> norm_num
    · simp [X, impulseProc]
  -- Exact conditional expectations on `impulseFiltration`
  have hce1 : ∀ (g : Fin d × Bool → ℝ) (ω : Fin d × Bool), condExp P F 1 g ω = g ω := by
    intro g ω
    have hatom : F.atom 1 ω = {ω} := by
      ext ω'; rw [FiniteFiltration.mem_atom, Finset.mem_singleton]
      simp [F, impulseFiltration, eq_comm]
    unfold condExp atomProb
    rw [hatom, Finset.sum_singleton, Finset.sum_singleton]
    have hp : P.prob ω ≠ 0 := by simp [P, impulseProb]; positivity
    field_simp [hp]
  have hce0 : ∀ (g : Fin d × Bool → ℝ) (ω : Fin d × Bool), condExp P F 0 g ω = P.expect g := by
    intro g ω
    have hatom : F.atom 0 ω = Finset.univ := by
      ext ω'; rw [FiniteFiltration.mem_atom]; simp [F, impulseFiltration]
    unfold condExp atomProb FiniteProbSpace.expect
    rw [hatom, P.prob_sum, div_one]
  refine ⟨hadapt, hbdd, ?_, ?_⟩
  · -- Part 3: Weak oscillation `≤ 1 / d` for every `u` with `∑ |u_i| ≤ 1`
    intro u hu Yu
    have hYu_val : ∀ (s : ℝ) (ω : Fin d × Bool),
        s * Yu 1 ω = s * (if ω.2 then u ω.1 else -u ω.1) := by
      intro s ω
      dsimp only [Yu, X, impulseProc]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ω.1)]
      have hrest : ∑ i ∈ Finset.univ.erase ω.1, u i * (if ω.1 = i then (if ω.2 then (1 : ℝ) else -1) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hne_i : ω.1 ≠ i := Ne.symm (Finset.mem_erase.mp hi).1
        simp [hne_i]
      rw [hrest, add_zero]
      cases ω.2 <;> simp
    have hsnell_sgn : ∀ s : ℝ, |s| = 1 →
        P.expect (snell P F (fun t ω => s * Yu t ω) 0) = (∑ i : Fin d, |u i|) / (2 * (d : ℝ)) := by
      intro s hs
      have hS1 : ∀ ω, snell P F (fun t ω' => s * Yu t ω') 1 ω = max (s * (if ω.2 then u ω.1 else -u ω.1)) 0 := by
        intro ω
        rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, snell_castSucc,
          show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl, hce1,
          show (1 : Fin 2).succ = Fin.last 2 from rfl, snell_last]
        have h2 : Yu (Fin.last 2) ω = 0 := by simp [Yu, X, impulseProc]
        rw [h2, mul_zero, hYu_val s ω]
      have hE1 : P.expect (snell P F (fun t ω' => s * Yu t ω') 1) = (∑ i : Fin d, |u i|) / (2 * (d : ℝ)) := by
        unfold FiniteProbSpace.expect
        simp_rw [hS1]
        change ∑ ω : Fin d × Bool, (1 / (2 * (d : ℝ))) * max (s * (if ω.2 then u ω.1 else -u ω.1)) 0 = _
        rw [← Finset.mul_sum, Fintype.sum_prod_type]
        simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
        have hpair : ∀ i : Fin d,
            max (s * u i) 0 + max (s * -u i) 0 = |u i| := by
          intro i
          have h1 : max (s * u i) 0 = (|s * u i| + s * u i) / 2 := by
            by_cases h : 0 ≤ s * u i
            · rw [max_eq_left h, abs_of_nonneg h]; ring
            · rw [max_eq_right (le_of_lt (lt_of_not_ge h)), abs_of_neg (lt_of_not_ge h)]; ring
          have h2 : max (s * -u i) 0 = (|s * u i| - s * u i) / 2 := by
            have heq : s * -u i = -(s * u i) := by ring
            rw [heq]
            by_cases h : 0 ≤ -(s * u i)
            · rw [max_eq_left h, abs_of_nonpos (by linarith : s * u i ≤ 0)]; ring
            · rw [max_eq_right (le_of_lt (lt_of_not_ge h)), abs_of_pos (by linarith : 0 < s * u i)]; ring
          rw [h1, h2, abs_mul, hs, one_mul]; ring
        simp_rw [hpair]
        ring
      have hS0_pt : ∀ ω, snell P F (fun t ω' => s * Yu t ω') 0 ω = (∑ i : Fin d, |u i|) / (2 * (d : ℝ)) := by
        intro ω
        rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, snell_castSucc,
          show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl,
          show (0 : Fin 2).succ = 1 from rfl, hce0, hE1]
        have h0 : Yu 0 ω = 0 := by simp [Yu, X, impulseProc]
        rw [h0, mul_zero]
        have hnonneg : 0 ≤ (∑ i : Fin d, |u i|) / (2 * (d : ℝ)) :=
          div_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) (by positivity)
        exact max_eq_right hnonneg
      rw [show snell P F (fun t ω' => s * Yu t ω') 0 = fun _ => (∑ i : Fin d, |u i|) / (2 * (d : ℝ)) from
        funext hS0_pt, P.expect_const]
    have hS0 : P.expect (snell P F Yu 0) = (∑ i : Fin d, |u i|) / (2 * (d : ℝ)) := by
      have h := hsnell_sgn 1 (by norm_num)
      have hfn : (fun t ω => (1 : ℝ) * Yu t ω) = Yu := by funext t ω; simp
      rwa [hfn] at h
    have hL0 : P.expect (lowerSnell P F Yu 0) = -((∑ i : Fin d, |u i|) / (2 * (d : ℝ))) := by
      unfold lowerSnell
      rw [P.expect_neg]
      have h := hsnell_sgn (-1) (by norm_num)
      have hfn : (fun t ω => (-1 : ℝ) * Yu t ω) = fun t ω => -Yu t ω := by funext t ω; simp
      rw [hfn] at h
      linarith
    rw [hS0, hL0]
    have hsum_div : (∑ i : Fin d, |u i|) / (2 * (d : ℝ)) - -((∑ i : Fin d, |u i|) / (2 * (d : ℝ))) =
        (∑ i : Fin d, |u i|) / (d : ℝ) := by field_simp [ne_of_gt hd_pos]; ring
    rw [hsum_div]
    exact div_le_div_of_nonneg_right hu (le_of_lt hd_pos)
  · -- Part 4: Every `ℝ^d`-martingale `M` has `M_2 = M_1`, so `max(E[‖X_1 - M_1‖_∞], E[‖M_1‖_∞]) ≥ 1 / 2`!
    intro M hM
    have hM12 : ∀ i ω, M i 2 ω = M i 1 ω := by
      intro i ω
      have hcond := (isMartingale_iff_condExp P F (M i)).mp (hM i)
      have hp : P.prob ω ≠ 0 := by simp [P, impulseProb]; positivity
      have h := hcond.2 (1 : Fin 2) ω hp
      change condExp P F 1 (M i 2) ω = M i 1 ω at h
      rw [hce1] at h; exact h
    have hsum_ge1 : (1 : ℝ) ≤
        P.expect (fun ω => Finset.univ.sup' hne (fun i : Fin d => |X i 1 ω - M i 1 ω|)) +
        P.expect (fun ω => Finset.univ.sup' hne (fun i : Fin d => |X i 2 ω - M i 2 ω|)) := by
      rw [← P.expect_add, ← P.expect_const (1 : ℝ)]
      refine P.expect_mono fun ω => ?_
      have h1 : |X ω.1 1 ω - M ω.1 1 ω| ≤ Finset.univ.sup' hne (fun i : Fin d => |X i 1 ω - M i 1 ω|) :=
        Finset.le_sup' (fun i : Fin d => |X i 1 ω - M i 1 ω|) (Finset.mem_univ ω.1)
      have h2 : |X ω.1 2 ω - M ω.1 2 ω| ≤ Finset.univ.sup' hne (fun i : Fin d => |X i 2 ω - M i 2 ω|) :=
        Finset.le_sup' (fun i : Fin d => |X i 2 ω - M i 2 ω|) (Finset.mem_univ ω.1)
      have hX2 : X ω.1 2 ω = 0 := rfl
      have hX1_abs : |X ω.1 1 ω| = 1 := by
        dsimp only [X, impulseProc]; cases ω.2 <;> simp
      rw [hX2, zero_sub, abs_neg, hM12 ω.1 ω] at h2
      have htri : |X ω.1 1 ω| ≤ |X ω.1 1 ω - M ω.1 1 ω| + |M ω.1 1 ω| := by
        have := abs_add_le (X ω.1 1 ω - M ω.1 1 ω) (M ω.1 1 ω)
        simpa using this
      linarith
    have h1 := le_max_left
        (P.expect (fun ω => Finset.univ.sup' hne (fun i : Fin d => |X i 1 ω - M i 1 ω|)))
        (P.expect (fun ω => Finset.univ.sup' hne (fun i : Fin d => |X i 2 ω - M i 2 ω|)))
    have h2 := le_max_right
        (P.expect (fun ω => Finset.univ.sup' hne (fun i : Fin d => |X i 1 ω - M i 1 ω|)))
        (P.expect (fun ω => Finset.univ.sup' hne (fun i : Fin d => |X i 2 ω - M i 2 ω|)))
    linarith

end FrontierC2MultiAssetShattering

end PracticalMartingales
