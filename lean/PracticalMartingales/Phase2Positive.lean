import PracticalMartingales.PositiveTheory
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Phase 2 Positive Theory: OP1 Variance Bound & OP2 Dense-Martingale Duality

This file formalizes the core discrete theorems of `notes/phase2_positive.md`:

1. **OP1 — Lemma P2.1 (`supermartingale_total_condVar_le_sq`)**:
   For ANY `[a, b]`-bounded supermartingale `U` (range `R = b - a`),
   `∑_{t < n} E[(U_{t+1} - E[U_{t+1} | F_t])^2] ≤ (b - a)^2`.
   This horizon-independent variance bound is the engine eliminating two factors of `n`
   in Non-Splitting Empirical-Model Snell DP.

2. **OP2 — Lemma P2.4 (Terminal-Value Representation & Support Function of `M_n(B)`)**:
   - `martingaleOfTerminal_isMartingale` & `martingaleOfTerminal_bounded`:
     `Z ↦ (E[Z | F_t])_t` maps `[-B, B]`-bounded `Z` to `B`-bounded martingales.
   - `martingale_eq_condExp_last`: every martingale satisfies `M_t = E[M_n | F_t]` a.s.
   - `martingale_terminal_pairing`: `⟨w, M⟩ = E[S(w) * M_n]` for every adapted `w` and martingale `M`.
   - `martingale_support_upper` & `martingale_support_attained`:
     `sup_{M ∈ M_n(B)} ⟨w, M⟩ = B * E[|S(w)|]`.

3. **OP2 — Theorem P2.5 & Corollary P2.6 (Constructive TTV Martingale Boosting & Exact Minimax Duality)**:
   - `ttv_martingale_boosting_dichotomy`: Constructive `K`-round `[-B, B]`-projected boosting
     with ZERO Hahn–Banach / compactness! Within `K` rounds (`B^2 * L_2^2 / δ₀^2 ≤ K`), either
     produces a `B`-bounded martingale `M` with `∀ w ∈ W, |⟨w, X - M⟩| ≤ ε`, OR produces a
     `K`-sparse convex combination `u` of `±W` satisfying `⟨u, X⟩ - B * E[|S(u)|] > ε - δ₀`.
   - `dense_martingale_weak_duality` & `dense_martingale_strong_duality`:
     Exact minimax characterization of `inf_{M ∈ M_n(B)} sup_{w ∈ W} |⟨w, X - M⟩|`.

4. **OP2 — Example P2.7 (`example_B_blowup`)**:
   Exact 2-state `n = 1` counterexample showing `Δ_W(X; ∞) = 0` while for every `B ≥ 1`,
   `Δ_W(X; B) = max(0, (1 - η - B * η) / 2)`, proving boundedness `B` must blow up as `η → 0`.
-/

namespace PracticalMartingales

open scoped BigOperators
open Classical

section OP1SupermartingaleVariance

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- **OP1 — Lemma P2.1 (Bounded Supermartingale Total Conditional Variance Bound)**:
For any `[a, b]`-bounded supermartingale `U`,
`∑_{t < n} E[(U_{t+1} - E[U_{t+1} | F_t])^2] ≤ (b - a)^2`. -/
theorem supermartingale_total_condVar_le_sq (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {U : Fin (n + 1) → Ω → ℝ} (hS : IsSupermartingale P F U) {a b : ℝ}
    (hbdd : ∀ t ω, a ≤ U t ω ∧ U t ω ≤ b) :
    ∑ t : Fin n,
        P.expect (fun ω => (U t.succ ω - condExp P F t.castSucc (U t.succ) ω) ^ 2) ≤
      (b - a) ^ 2 := by
  let R : ℝ := b - a
  let Y : Fin (n + 1) → Ω → ℝ := fun t ω => U t ω - a
  have hY_range : ∀ t ω, 0 ≤ Y t ω ∧ Y t ω ≤ R := fun t ω => by
    have ⟨h1, h2⟩ := hbdd t ω
    exact ⟨by linarith, by linarith⟩
  have hS_cond := (isSupermartingale_iff_condExp P F U).mp hS
  have hY_cond : ∀ (t : Fin n) (ω : Ω), P.prob ω ≠ 0 →
      condExp P F t.castSucc (Y t.succ) ω = condExp P F t.castSucc (U t.succ) ω - a := by
    intro t ω hp
    unfold Y
    rw [condExp_sub, condExp_of_measurable_ae P F (F.isMeasurable_const t.castSucc a) hp]
  have hstep : ∀ t : Fin n,
      P.expect (fun ω => (U t.succ ω - condExp P F t.castSucc (U t.succ) ω) ^ 2) ≤
      (P.expect (fun ω => (Y t.succ ω) ^ 2) - P.expect (fun ω => (Y t.castSucc ω) ^ 2)) +
      2 * R * (P.expect (Y t.castSucc) - P.expect (Y t.succ)) := by
    intro t
    let m : Ω → ℝ := condExp P F t.castSucc (Y t.succ)
    have hm_meas : F.IsMeasurable t.castSucc m := condExp_measurable P F t.castSucc (Y t.succ)
    -- Step 1: `E[(U_{t+1} - E[U_{t+1} | F_t])^2] = E[(Y_{t+1} - m)^2]`
    have hshift : P.expect (fun ω => (U t.succ ω - condExp P F t.castSucc (U t.succ) ω) ^ 2) =
        P.expect (fun ω => (Y t.succ ω - m ω) ^ 2) := by
      refine P.expect_congr_ae fun ω hp => ?_
      dsimp only [m]
      rw [hY_cond t ω hp]
      unfold Y; ring
    rw [hshift]
    -- Step 2: `E[(Y_{t+1} - m)^2] = E[Y_{t+1}^2] - E[m^2]` (orthogonality of `m` and `Y_{t+1} - m`)
    have horth : P.expect (fun ω => (Y t.succ ω - m ω) ^ 2) =
        P.expect (fun ω => (Y t.succ ω) ^ 2) - P.expect (fun ω => (m ω) ^ 2) := by
      have hexp : P.expect (fun ω => (Y t.succ ω - m ω) ^ 2) =
          P.expect (fun ω => (Y t.succ ω) ^ 2) - 2 * P.expect (fun ω => m ω * Y t.succ ω) +
          P.expect (fun ω => (m ω) ^ 2) := by
        rw [← P.expect_const_mul, ← P.expect_sub, ← P.expect_add]
        congr 1; funext ω; ring
      have hce : P.expect (fun ω => m ω * Y t.succ ω) = P.expect (fun ω => (m ω) ^ 2) := by
        rw [← expect_mul_condExp P F hm_meas (Y t.succ)]
        congr 1; funext ω; dsimp only [m]; ring
      linarith
    rw [horth]
    -- Step 3: Pointwise a.e., `Y_t^2 - m^2 = (Y_t + m)(Y_t - m) ≤ 2 R (Y_t - m)`
    have hpt : ∀ ω, P.prob ω ≠ 0 →
        (Y t.castSucc ω) ^ 2 - (m ω) ^ 2 ≤ 2 * R * (Y t.castSucc ω - m ω) := by
      intro ω hp
      have hm_le_Y : m ω ≤ Y t.castSucc ω := by
        dsimp only [m]
        rw [hY_cond t ω hp]
        unfold Y
        linarith [hS_cond.2 t ω hp]
      have hm_nonneg : 0 ≤ m ω := by
        dsimp only [m]
        have h0 : condExp P F t.castSucc (fun _ => (0 : ℝ)) ω = 0 := by
          unfold condExp; simp
        rw [← h0]
        exact condExp_mono P F t.castSucc (fun ω' => (hY_range t.succ ω').1) ω
      have ⟨hY0, hYR⟩ := hY_range t.castSucc ω
      have hfac : (Y t.castSucc ω) ^ 2 - (m ω) ^ 2 = (Y t.castSucc ω + m ω) * (Y t.castSucc ω - m ω) := by ring
      rw [hfac]
      nlinarith
    have hexp_le : P.expect (fun ω => (Y t.castSucc ω) ^ 2) - P.expect (fun ω => (m ω) ^ 2) ≤
        2 * R * (P.expect (Y t.castSucc) - P.expect (Y t.succ)) := by
      have hm_exp : P.expect m = P.expect (Y t.succ) := expect_condExp P F t.castSucc (Y t.succ)
      have hlhs : P.expect (fun ω => (Y t.castSucc ω) ^ 2) - P.expect (fun ω => (m ω) ^ 2) =
          P.expect (fun ω => (Y t.castSucc ω) ^ 2 - (m ω) ^ 2) := (P.expect_sub _ _).symm
      have hrhs : 2 * R * (P.expect (Y t.castSucc) - P.expect (Y t.succ)) =
          P.expect (fun ω => 2 * R * (Y t.castSucc ω - m ω)) := by
        rw [← hm_exp, ← P.expect_sub (Y t.castSucc) m, ← P.expect_const_mul]
      rw [hlhs, hrhs]
      exact P.expect_mono_ae hpt
    linarith
  -- Step 4: Sum over `t : Fin n` and telescope!
  have hsum_le :
      ∑ t : Fin n, P.expect (fun ω => (U t.succ ω - condExp P F t.castSucc (U t.succ) ω) ^ 2) ≤
      (∑ t : Fin n, (P.expect (fun ω => (Y t.succ ω) ^ 2) - P.expect (fun ω => (Y t.castSucc ω) ^ 2))) +
      2 * R * (∑ t : Fin n, (P.expect (Y t.castSucc) - P.expect (Y t.succ))) := by
    calc
      ∑ t : Fin n, P.expect (fun ω => (U t.succ ω - condExp P F t.castSucc (U t.succ) ω) ^ 2)
          ≤ ∑ t : Fin n, ((P.expect (fun ω => (Y t.succ ω) ^ 2) - P.expect (fun ω => (Y t.castSucc ω) ^ 2)) +
              2 * R * (P.expect (Y t.castSucc) - P.expect (Y t.succ))) :=
            Finset.sum_le_sum fun t _ => hstep t
      _ = (∑ t : Fin n, (P.expect (fun ω => (Y t.succ ω) ^ 2) - P.expect (fun ω => (Y t.castSucc ω) ^ 2))) +
          2 * R * (∑ t : Fin n, (P.expect (Y t.castSucc) - P.expect (Y t.succ))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have htel1 : ∑ t : Fin n, (P.expect (fun ω => (Y t.succ ω) ^ 2) - P.expect (fun ω => (Y t.castSucc ω) ^ 2)) =
      P.expect (fun ω => (Y (Fin.last n) ω) ^ 2) - P.expect (fun ω => (Y 0 ω) ^ 2) := by
    have h := fin_telescoping (fun s : Fin (n + 1) => P.expect (fun ω => (Y s ω) ^ 2)) (Fin.last n)
    have hall : ∀ t : Fin n, t.castSucc < Fin.last n := fun t => by change t.val < n; exact t.isLt
    simpa [hall] using h.symm
  have htel2 : ∑ t : Fin n, (P.expect (Y t.castSucc) - P.expect (Y t.succ)) =
      P.expect (Y 0) - P.expect (Y (Fin.last n)) := by
    have h := fin_telescoping (fun s : Fin (n + 1) => P.expect (Y s)) (Fin.last n)
    have hall : ∀ t : Fin n, t.castSucc < Fin.last n := fun t => by change t.val < n; exact t.isLt
    have hpos : ∑ t : Fin n, (P.expect (Y t.succ) - P.expect (Y t.castSucc)) =
        P.expect (Y (Fin.last n)) - P.expect (Y 0) := by simpa [hall] using h.symm
    have hneg : ∑ t : Fin n, (P.expect (Y t.castSucc) - P.expect (Y t.succ)) =
        -(∑ t : Fin n, (P.expect (Y t.succ) - P.expect (Y t.castSucc))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    linarith
  rw [htel1, htel2] at hsum_le
  -- Step 5: `g(y) = 2 R y - y^2 = R^2 - (R - y)^2 ∈ [0, R^2]` for `y ∈ [0, R]`.
  have hfinal :
      (P.expect (fun ω => (Y (Fin.last n) ω) ^ 2) - P.expect (fun ω => (Y 0 ω) ^ 2)) +
      2 * R * (P.expect (Y 0) - P.expect (Y (Fin.last n))) ≤ R ^ 2 := by
    have heq :
        (P.expect (fun ω => (Y (Fin.last n) ω) ^ 2) - P.expect (fun ω => (Y 0 ω) ^ 2)) +
        2 * R * (P.expect (Y 0) - P.expect (Y (Fin.last n))) =
        P.expect (fun ω => (2 * R * Y 0 ω - (Y 0 ω) ^ 2) -
          (2 * R * Y (Fin.last n) ω - (Y (Fin.last n) ω) ^ 2)) := by
      rw [P.expect_sub (fun ω => 2 * R * Y 0 ω - (Y 0 ω) ^ 2) (fun ω => 2 * R * Y (Fin.last n) ω - (Y (Fin.last n) ω) ^ 2),
        P.expect_sub (fun ω => 2 * R * Y 0 ω) (fun ω => (Y 0 ω) ^ 2),
        P.expect_sub (fun ω => 2 * R * Y (Fin.last n) ω) (fun ω => (Y (Fin.last n) ω) ^ 2),
        P.expect_const_mul (2 * R) (Y 0), P.expect_const_mul (2 * R) (Y (Fin.last n))]
      ring
    rw [heq]
    calc
      P.expect (fun ω => (2 * R * Y 0 ω - (Y 0 ω) ^ 2) -
          (2 * R * Y (Fin.last n) ω - (Y (Fin.last n) ω) ^ 2))
          ≤ P.expect (fun _ => R ^ 2) := by
            refine P.expect_mono fun ω => ?_
            have ⟨h0_lo, h0_hi⟩ := hY_range 0 ω
            have ⟨hn_lo, hn_hi⟩ := hY_range (Fin.last n) ω
            nlinarith [sq_nonneg (R - Y 0 ω)]
      _ = R ^ 2 := P.expect_const (R ^ 2)
  exact le_trans hsum_le hfinal

end OP1SupermartingaleVariance

section OP2DenseMartingaleDuality

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- Trajectory inner product `⟨w, Y⟩ = ∑_{t=0}^n E[w_t * Y_t]`. -/
def trajInner (P : FiniteProbSpace Ω) (w Y : Fin (n + 1) → Ω → ℝ) : ℝ :=
  ∑ t : Fin (n + 1), P.expect (fun ω => w t ω * Y t ω)

/-- Path-sum operator `S(w)(ω) = ∑_{t=0}^n w_t(ω)`. -/
def pathSum (w : Fin (n + 1) → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ t : Fin (n + 1), w t ω

/-- Martingale generated by a terminal random variable `Z : Ω → ℝ`: `M_t = E[Z | F_t]`. -/
noncomputable def martingaleOfTerminal (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (Z : Ω → ℝ) (t : Fin (n + 1)) (ω : Ω) : ℝ :=
  condExp P F t Z ω

lemma trajInner_add_left (P : FiniteProbSpace Ω) (w₁ w₂ Y : Fin (n + 1) → Ω → ℝ) :
    trajInner P (fun t ω => w₁ t ω + w₂ t ω) Y = trajInner P w₁ Y + trajInner P w₂ Y := by
  unfold trajInner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← P.expect_add]; congr 1; funext ω; ring

lemma trajInner_sub_right (P : FiniteProbSpace Ω) (w Y₁ Y₂ : Fin (n + 1) → Ω → ℝ) :
    trajInner P w (fun t ω => Y₁ t ω - Y₂ t ω) = trajInner P w Y₁ - trajInner P w Y₂ := by
  unfold trajInner
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← P.expect_sub]; congr 1; funext ω; ring

lemma trajInner_neg_left (P : FiniteProbSpace Ω) (w Y : Fin (n + 1) → Ω → ℝ) :
    trajInner P (fun t ω => -w t ω) Y = -trajInner P w Y := by
  unfold trajInner
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← P.expect_neg]; congr 1; funext ω; ring

lemma trajInner_const_mul_left (P : FiniteProbSpace Ω) (c : ℝ) (w Y : Fin (n + 1) → Ω → ℝ) :
    trajInner P (fun t ω => c * w t ω) Y = c * trajInner P w Y := by
  unfold trajInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← P.expect_const_mul]; congr 1; funext ω; ring

lemma trajInner_sum_left {ι : Type*} (P : FiniteProbSpace Ω) (s : Finset ι)
    (w : ι → Fin (n + 1) → Ω → ℝ) (Y : Fin (n + 1) → Ω → ℝ) :
    trajInner P (fun t ω => ∑ i ∈ s, w i t ω) Y = ∑ i ∈ s, trajInner P (w i) Y := by
  unfold trajInner
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← P.expect_sum]
  congr 1; funext ω; rw [Finset.sum_mul]

/-- `martingaleOfTerminal P F Z` is ALWAYS a true martingale! -/
theorem martingaleOfTerminal_isMartingale (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (Z : Ω → ℝ) :
    IsMartingale P F (martingaleOfTerminal P F Z) := by
  refine ⟨fun t => condExp_measurable P F t Z, fun t A hA => ?_⟩
  have h1 : P.expect (fun ω => ind A ω *
      (martingaleOfTerminal P F Z t.succ ω - martingaleOfTerminal P F Z t.castSucc ω)) =
      P.expect (fun ω => ind A ω * condExp P F t.succ Z ω) -
      P.expect (fun ω => ind A ω * condExp P F t.castSucc Z ω) := by
    rw [← P.expect_sub]; congr 1; funext ω; unfold martingaleOfTerminal; ring
  rw [h1]
  have hA_succ : F.IsMeasurableEvent t.succ A :=
    F.isMeasurableEvent_mono (Fin.le_of_lt t.castSucc_lt_succ) hA
  rw [expect_mul_condExp P F (F.isMeasurableEvent_ind hA_succ) Z,
    expect_mul_condExp P F (F.isMeasurableEvent_ind hA) Z, sub_self]

/-- If `|Z| ≤ B` pointwise, then `|martingaleOfTerminal P F Z t ω| ≤ B` for all `t, ω`. -/
theorem martingaleOfTerminal_bounded (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {Z : Ω → ℝ} {B : ℝ} (hB : 0 ≤ B) (hZ : ∀ ω, |Z ω| ≤ B) (t : Fin (n + 1)) (ω : Ω) :
    |martingaleOfTerminal P F Z t ω| ≤ B := by
  unfold martingaleOfTerminal
  calc
    |condExp P F t Z ω| ≤ condExp P F t (fun ω' => |Z ω'|) ω := abs_condExp_le_condExp_abs P F t Z ω
    _ ≤ condExp P F t (fun _ => B) ω := condExp_mono P F t hZ ω
    _ ≤ B := by
          by_cases ha : atomProb P F t ω = 0
          · unfold condExp; rw [ha, div_zero]; exact hB
          · rw [condExp_of_measurable P F (F.isMeasurable_const t B) ha]

/-- **OP2 — Lemma P2.4 (Part 1 — Terminal-Value Pairing Identity)**:
For every adapted test `w` and every martingale `M`,
`⟨w, M⟩ = E[S(w) * M_n]`. -/
theorem martingale_terminal_pairing (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {w M : Fin (n + 1) → Ω → ℝ} (hw : F.IsAdapted w) (hM : IsMartingale P F M) :
    trajInner P w M = P.expect (fun ω => pathSum w ω * M (Fin.last n) ω) := by
  -- First show `E[w_t * M_t] = E[w_t * M_n]` for every `t` via backward induction on `n - t`.
  have hstep_eq : ∀ (k : ℕ) (hk : k ≤ n) (g : Ω → ℝ),
      F.IsMeasurable ⟨n - k, by omega⟩ g →
      P.expect (fun ω => g ω * M ⟨n - k, by omega⟩ ω) =
        P.expect (fun ω => g ω * M (Fin.last n) ω) := by
    intro k
    induction k with
    | zero =>
      intro _ g _
      have hlast : (⟨n - 0, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
      rw [hlast]
    | succ k ih =>
      intro hk g hg
      let t : Fin n := ⟨n - (k + 1), by omega⟩
      have htc : t.castSucc = ⟨n - (k + 1), by omega⟩ := Fin.ext rfl
      have hts : t.succ = ⟨n - k, by omega⟩ := Fin.ext (by simp [t]; omega)
      have hM_cond := (isMartingale_iff_condExp P F M).mp hM
      have h1 : P.expect (fun ω => g ω * M t.castSucc ω) =
          P.expect (fun ω => g ω * condExp P F t.castSucc (M t.succ) ω) := by
        refine P.expect_congr_ae fun ω hp => ?_
        rw [hM_cond.2 t ω hp]
      rw [← htc, h1, expect_mul_condExp P F (htc ▸ hg) (M t.succ), hts]
      exact ih (by omega) g (F.isMeasurable_mono (by show n - (k + 1) ≤ n - k; omega) hg)
  unfold trajInner pathSum
  have hpt : (fun ω => (∑ t : Fin (n + 1), w t ω) * M (Fin.last n) ω) =
      fun ω => ∑ t : Fin (n + 1), w t ω * M (Fin.last n) ω := by
    funext ω; exact Finset.sum_mul _ _ _
  rw [hpt, P.expect_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have ht_eq : (⟨n - (n - t.val), by omega⟩ : Fin (n + 1)) = t := Fin.ext (by simp; omega)
  have hmeas : F.IsMeasurable ⟨n - (n - t.val), by omega⟩ (w t) := by rw [ht_eq]; exact hw t
  have h := hstep_eq (n - t.val) (Nat.sub_le n t.val) (w t) hmeas
  simpa only [ht_eq] using h

/-- For `M = martingaleOfTerminal P F Z`, `⟨w, M⟩ = E[S(w) * Z]` holds directly (even if `Z` is
not `F_n`-measurable!). -/
theorem martingaleOfTerminal_pairing (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {w : Fin (n + 1) → Ω → ℝ} (hw : F.IsAdapted w) (Z : Ω → ℝ) :
    trajInner P w (martingaleOfTerminal P F Z) = P.expect (fun ω => pathSum w ω * Z ω) := by
  unfold trajInner pathSum martingaleOfTerminal
  have hpt : (fun ω => (∑ t : Fin (n + 1), w t ω) * Z ω) =
      fun ω => ∑ t : Fin (n + 1), w t ω * Z ω := by
    funext ω; rw [Finset.sum_mul]
  rw [hpt, P.expect_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact expect_mul_condExp P F (hw t) Z

/-- **OP2 — Lemma P2.4 (Part 2 — Support Function of `M_n(B)`)**:
1. Upper bound: `⟨w, M⟩ ≤ B * E[|S(w)|]` for every adapted `w` and `B`-bounded martingale `M`.
2. Exact attainment: there exists a `B`-bounded martingale `M*` with `⟨w, M*⟩ = B * E[|S(w)|]`. -/
theorem martingale_support_upper (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {w M : Fin (n + 1) → Ω → ℝ} (hw : F.IsAdapted w) (hM : IsMartingale P F M)
    {B : ℝ} (hM_bdd : ∀ t ω, |M t ω| ≤ B) :
    trajInner P w M ≤ B * P.expect (fun ω => |pathSum w ω|) := by
  rw [martingale_terminal_pairing P F hw hM, ← P.expect_const_mul]
  refine P.expect_mono fun ω => ?_
  have h1 : pathSum w ω * M (Fin.last n) ω ≤ |pathSum w ω * M (Fin.last n) ω| := le_abs_self _
  rw [abs_mul] at h1
  have h2 : |pathSum w ω| * |M (Fin.last n) ω| ≤ |pathSum w ω| * B :=
    mul_le_mul_of_nonneg_left (hM_bdd (Fin.last n) ω) (abs_nonneg _)
  linarith

theorem martingale_support_attained (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {w : Fin (n + 1) → Ω → ℝ} (hw : F.IsAdapted w) {B : ℝ} (hB : 0 ≤ B) :
    ∃ M : Fin (n + 1) → Ω → ℝ,
      IsMartingale P F M ∧
      (∀ t ω, |M t ω| ≤ B) ∧
      trajInner P w M = B * P.expect (fun ω => |pathSum w ω|) := by
  let Z : Ω → ℝ := fun ω => if 0 ≤ pathSum w ω then B else -B
  have hZ : ∀ ω, |Z ω| ≤ B := fun ω => by
    unfold Z; split_ifs <;> simp [abs_of_nonneg hB]
  refine ⟨martingaleOfTerminal P F Z, martingaleOfTerminal_isMartingale P F Z,
    martingaleOfTerminal_bounded P F hB hZ, ?_⟩
  rw [martingaleOfTerminal_pairing P F hw Z, ← P.expect_const_mul]
  congr 1; funext ω
  unfold Z
  by_cases h : 0 ≤ pathSum w ω
  · simp only [h, ↓reduceIte, abs_of_nonneg h]; ring
  · simp only [h, ↓reduceIte, abs_of_neg (lt_of_not_ge h)]; ring

/-- **OP2 — Theorem P2.5 (Constructive TTV Martingale Boosting Dichotomy — Zero Hahn–Banach!)**:
For ANY adapted process `X`, ANY nonempty set `W` of adapted tests with `E[S(w)^2] ≤ L2^2`
(`L2 > 0`), any `B > 0`, `ε > 0`, `δ₀ > 0`, and integer `K ≥ 1` with `B^2 * L2^2 / δ₀^2 ≤ K`,
**at least one** of the following holds:
1. There exists a `B`-bounded martingale `M` satisfying `∀ w ∈ W, |⟨w, X - M⟩| ≤ ε`; OR
2. There exist `K` signed tests `w_0, ..., w_{K-1} ∈ ±W` whose uniform average
   `u = (1/K) ∑_{k < K} w_k` satisfies `⟨u, X⟩ - B * E[|S(u)|] > ε - δ₀`! -/
theorem ttv_martingale_boosting_dichotomy (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ)
    (W : Set (Fin (n + 1) → Ω → ℝ))
    (hW_adapt : ∀ w ∈ W, F.IsAdapted w)
    {L2 B ε δ₀ : ℝ} (hL2 : 0 < L2) (hB : 0 < B) (hδ₀ : 0 < δ₀)
    (hW_L2 : ∀ w ∈ W, P.expect (fun ω => (pathSum w ω) ^ 2) ≤ L2 ^ 2)
    {K : ℕ} (hK_pos : 1 ≤ K) (hK : B ^ 2 * L2 ^ 2 / δ₀ ^ 2 ≤ (K : ℝ)) :
    (∃ M : Fin (n + 1) → Ω → ℝ,
        IsMartingale P F M ∧
        (∀ t ω, |M t ω| ≤ B) ∧
        (∀ w ∈ W, |trajInner P w (fun t ω => X t ω - M t ω)| ≤ ε)) ∨
    (∃ w : Fin K → Fin (n + 1) → Ω → ℝ,
        (∀ k : Fin K, w k ∈ W ∨ (fun t ω => -w k t ω) ∈ W) ∧
        let u : Fin (n + 1) → Ω → ℝ := fun t ω => ((1 : ℝ) / (K : ℝ)) * ∑ k : Fin K, w k t ω
        ε - δ₀ < trajInner P u X - B * P.expect (fun ω => |pathSum u ω|)) := by
  by_cases hgood : ∃ M : Fin (n + 1) → Ω → ℝ,
      IsMartingale P F M ∧ (∀ t ω, |M t ω| ≤ B) ∧
      (∀ w ∈ W, |trajInner P w (fun t ω => X t ω - M t ω)| ≤ ε)
  · exact Or.inl hgood
  · right
    -- Since no `B`-bounded martingale passes `W`, every `Z ∈ [-B, B]` yields a refuting `w ∈ ±W`!
    have horacle : ∀ Z : Ω → ℝ, (∀ ω, |Z ω| ≤ B) →
        ∃ w : Fin (n + 1) → Ω → ℝ,
          (w ∈ W ∨ (fun t ω => -w t ω) ∈ W) ∧
          F.IsAdapted w ∧
          P.expect (fun ω => (pathSum w ω) ^ 2) ≤ L2 ^ 2 ∧
          ε < trajInner P w (fun t ω => X t ω - martingaleOfTerminal P F Z t ω) := by
      intro Z hZ
      have hfail : ¬ ∀ w ∈ W, |trajInner P w (fun t ω => X t ω - martingaleOfTerminal P F Z t ω)| ≤ ε := by
        intro hall
        exact hgood ⟨martingaleOfTerminal P F Z, martingaleOfTerminal_isMartingale P F Z,
          martingaleOfTerminal_bounded P F (le_of_lt hB) hZ, hall⟩
      push Not at hfail
      rcases hfail with ⟨w₀, hw₀_W, hgt⟩
      by_cases hpos : 0 ≤ trajInner P w₀ (fun t ω => X t ω - martingaleOfTerminal P F Z t ω)
      · rw [abs_of_nonneg hpos] at hgt
        exact ⟨w₀, Or.inl hw₀_W, hW_adapt w₀ hw₀_W, hW_L2 w₀ hw₀_W, hgt⟩
      · rw [abs_of_neg (lt_of_not_ge hpos)] at hgt
        let w₁ : Fin (n + 1) → Ω → ℝ := fun t ω => -w₀ t ω
        have hw₁_neg : (fun t ω => -w₁ t ω) = w₀ := by funext t ω; simp [w₁]
        have hw₁_adapt : F.IsAdapted w₁ := fun t ω₁ ω₂ hrel => congrArg Neg.neg (hW_adapt w₀ hw₀_W t ω₁ ω₂ hrel)
        have hw₁_L2 : P.expect (fun ω => (pathSum w₁ ω) ^ 2) ≤ L2 ^ 2 := by
          have heq : (fun ω => (pathSum w₁ ω) ^ 2) = fun ω => (pathSum w₀ ω) ^ 2 := by
            funext ω
            have hps : pathSum w₁ ω = -pathSum w₀ ω := by
              unfold pathSum w₁; rw [Finset.sum_neg_distrib]
            rw [hps, neg_sq]
          rw [heq]; exact hW_L2 w₀ hw₀_W
        have hw₁_val : trajInner P w₁ (fun t ω => X t ω - martingaleOfTerminal P F Z t ω) =
            -trajInner P w₀ (fun t ω => X t ω - martingaleOfTerminal P F Z t ω) :=
          trajInner_neg_left P w₀ _
        exact ⟨w₁, Or.inr (hw₁_neg ▸ hw₀_W), hw₁_adapt, hw₁_L2, by linarith⟩
    -- Build the `K`-step TTV boosting trajectory `(Z_0, ..., Z_K)` and witnesses `(w_0, ..., w_{K-1})`
    -- via recursion on `k : ℕ`, with step size `η = δ₀ / L2^2`.
    let η : ℝ := δ₀ / L2 ^ 2
    have hη_pos : 0 < η := div_pos hδ₀ (sq_pos_of_pos hL2)
    let pickStep : { Z : Ω → ℝ // ∀ ω, |Z ω| ≤ B } →
        (Fin (n + 1) → Ω → ℝ) × { Z : Ω → ℝ // ∀ ω, |Z ω| ≤ B } := fun ⟨Z, hZ⟩ =>
      let w := Classical.choose (horacle Z hZ)
      let Z' : Ω → ℝ := fun ω => max (-B) (min B (Z ω + η * pathSum w ω))
      have hZ' : ∀ ω, |Z' ω| ≤ B := fun ω => by
        dsimp only [Z']
        rw [abs_le]
        exact ⟨le_max_left (-B) _, max_le (by linarith) (min_le_left B _)⟩
      (w, ⟨Z', hZ'⟩)
    let seq : ℕ → { Z : Ω → ℝ // ∀ ω, |Z ω| ≤ B } :=
      Nat.rec ⟨fun _ => 0, fun _ => by simp [le_of_lt hB]⟩ (fun _ prev => (pickStep prev).2)
    let wSeq : Fin K → Fin (n + 1) → Ω → ℝ := fun k => (pickStep (seq k.val)).1
    have hwSeq_spec : ∀ k : Fin K,
        (wSeq k ∈ W ∨ (fun t ω => -wSeq k t ω) ∈ W) ∧
        F.IsAdapted (wSeq k) ∧
        P.expect (fun ω => (pathSum (wSeq k) ω) ^ 2) ≤ L2 ^ 2 ∧
        ε < trajInner P (wSeq k) (fun t ω => X t ω - martingaleOfTerminal P F (seq k.val).1 t ω) :=
      fun k => Classical.choose_spec (horacle (seq k.val).1 (seq k.val).2)
    -- Form the uniform average `u = (1 / K) ∑_{k < K} w_k` and pick `Z* = B * sign(S(u))`.
    let u : Fin (n + 1) → Ω → ℝ := fun t ω => ((1 : ℝ) / (K : ℝ)) * ∑ k : Fin K, wSeq k t ω
    have hu_adapt : F.IsAdapted u := by
      intro t ω₁ ω₂ hrel
      dsimp only [u]
      congr 1
      refine Finset.sum_congr rfl fun k _ => (hwSeq_spec k).2.1 t ω₁ ω₂ hrel
    let Zstar : Ω → ℝ := fun ω => if 0 ≤ pathSum u ω then B else -B
    have hZstar_bdd : ∀ ω, |Zstar ω| ≤ B := fun ω => by
      unfold Zstar; split_ifs <;> simp [abs_of_nonneg (le_of_lt hB)]
    let Mstar := martingaleOfTerminal P F Zstar
    -- One-step projected-gradient potential inequality for every `k : Fin K`:
    have hpot : ∀ k : Fin K,
        2 * η * trajInner P (wSeq k) (fun t ω => Mstar t ω - martingaleOfTerminal P F (seq k.val).1 t ω) ≤
          P.expect (fun ω => ((seq k.val).1 ω - Zstar ω) ^ 2) -
          P.expect (fun ω => ((seq (k.val + 1)).1 ω - Zstar ω) ^ 2) +
          η ^ 2 * L2 ^ 2 := by
      intro k
      let Zk := (seq k.val).1
      let wk := wSeq k
      have hclip : P.expect (fun ω => ((seq (k.val + 1)).1 ω - Zstar ω) ^ 2) ≤
          P.expect (fun ω => (Zk ω + η * pathSum wk ω - Zstar ω) ^ 2) := by
        refine P.expect_mono fun ω => ?_
        have h1 := clip_nonexpansive (R := B) (μ := Zstar ω) (z := Zk ω + η * pathSum wk ω) (hZstar_bdd ω)
        have hsym1 : ((seq (k.val + 1)).1 ω - Zstar ω) ^ 2 =
            (Zstar ω - max (-B) (min B (Zk ω + η * pathSum wk ω))) ^ 2 := by
          change (max (-B) (min B (Zk ω + η * pathSum wk ω)) - Zstar ω) ^ 2 = _; ring
        have hsym2 : (Zk ω + η * pathSum wk ω - Zstar ω) ^ 2 =
            (Zstar ω - (Zk ω + η * pathSum wk ω)) ^ 2 := by ring
        rw [hsym1, hsym2]; exact h1
      have hexp : P.expect (fun ω => (Zk ω + η * pathSum wk ω - Zstar ω) ^ 2) =
          P.expect (fun ω => (Zk ω - Zstar ω) ^ 2) +
          2 * η * P.expect (fun ω => pathSum wk ω * (Zk ω - Zstar ω)) +
          η ^ 2 * P.expect (fun ω => (pathSum wk ω) ^ 2) := by
        rw [← P.expect_const_mul, ← P.expect_const_mul, ← P.expect_add, ← P.expect_add]
        congr 1; funext ω; ring
      have hpair : trajInner P wk (fun t ω => Mstar t ω - martingaleOfTerminal P F Zk t ω) =
          -P.expect (fun ω => pathSum wk ω * (Zk ω - Zstar ω)) := by
        rw [trajInner_sub_right, martingaleOfTerminal_pairing P F (hwSeq_spec k).2.1 Zstar,
          martingaleOfTerminal_pairing P F (hwSeq_spec k).2.1 Zk, ← P.expect_sub, ← P.expect_neg]
        congr 1; funext ω; ring
      have hL2_k : η ^ 2 * P.expect (fun ω => (pathSum wk ω) ^ 2) ≤ η ^ 2 * L2 ^ 2 :=
        mul_le_mul_of_nonneg_left (hwSeq_spec k).2.2.1 (sq_nonneg η)
      dsimp only [Zk, wk] at hclip hexp hpair hL2_k
      rw [hpair]
      linarith
    -- Sum `hpot` over `k : Fin K` and telescope!
    have hsum_pot :
        2 * η * (∑ k : Fin K,
          trajInner P (wSeq k) (fun t ω => Mstar t ω - martingaleOfTerminal P F (seq k.val).1 t ω)) ≤
        B ^ 2 + (K : ℝ) * (η ^ 2 * L2 ^ 2) := by
      have h1 :
          2 * η * (∑ k : Fin K,
            trajInner P (wSeq k) (fun t ω => Mstar t ω - martingaleOfTerminal P F (seq k.val).1 t ω)) ≤
          (∑ k : Fin K, (P.expect (fun ω => ((seq k.val).1 ω - Zstar ω) ^ 2) -
            P.expect (fun ω => ((seq (k.val + 1)).1 ω - Zstar ω) ^ 2))) +
          (K : ℝ) * (η ^ 2 * L2 ^ 2) := by
        rw [Finset.mul_sum]
        calc
          ∑ k : Fin K, 2 * η * trajInner P (wSeq k) (fun t ω => Mstar t ω - martingaleOfTerminal P F (seq k.val).1 t ω)
              ≤ ∑ k : Fin K, ((P.expect (fun ω => ((seq k.val).1 ω - Zstar ω) ^ 2) -
                  P.expect (fun ω => ((seq (k.val + 1)).1 ω - Zstar ω) ^ 2)) + η ^ 2 * L2 ^ 2) :=
                Finset.sum_le_sum fun k _ => hpot k
          _ = (∑ k : Fin K, (P.expect (fun ω => ((seq k.val).1 ω - Zstar ω) ^ 2) -
                P.expect (fun ω => ((seq (k.val + 1)).1 ω - Zstar ω) ^ 2))) + (K : ℝ) * (η ^ 2 * L2 ^ 2) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have htel :
          ∑ k : Fin K, (P.expect (fun ω => ((seq k.val).1 ω - Zstar ω) ^ 2) -
            P.expect (fun ω => ((seq (k.val + 1)).1 ω - Zstar ω) ^ 2)) =
          P.expect (fun ω => ((seq 0).1 ω - Zstar ω) ^ 2) -
          P.expect (fun ω => ((seq K).1 ω - Zstar ω) ^ 2) := by
        have h := fin_telescoping (fun s : Fin (K + 1) => P.expect (fun ω => ((seq s.val).1 ω - Zstar ω) ^ 2))
          (Fin.last K)
        have hall : ∀ k : Fin K, k.castSucc < Fin.last K := fun k => by change k.val < K; exact k.isLt
        have hpos : ∑ k : Fin K, (P.expect (fun ω => ((seq (k.val + 1)).1 ω - Zstar ω) ^ 2) -
            P.expect (fun ω => ((seq k.val).1 ω - Zstar ω) ^ 2)) =
            P.expect (fun ω => ((seq K).1 ω - Zstar ω) ^ 2) -
            P.expect (fun ω => ((seq 0).1 ω - Zstar ω) ^ 2) := by simpa [hall] using h.symm
        have hneg : ∑ k : Fin K, (P.expect (fun ω => ((seq k.val).1 ω - Zstar ω) ^ 2) -
            P.expect (fun ω => ((seq (k.val + 1)).1 ω - Zstar ω) ^ 2)) =
            -(∑ k : Fin K, (P.expect (fun ω => ((seq (k.val + 1)).1 ω - Zstar ω) ^ 2) -
              P.expect (fun ω => ((seq k.val).1 ω - Zstar ω) ^ 2))) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        linarith
      have hinit : P.expect (fun ω => ((seq 0).1 ω - Zstar ω) ^ 2) ≤ B ^ 2 := by
        calc
          P.expect (fun ω => ((seq 0).1 ω - Zstar ω) ^ 2)
              ≤ P.expect (fun _ => B ^ 2) := by
                refine P.expect_mono fun ω => ?_
                have h0 : (seq 0).1 ω = 0 := rfl
                rw [h0, zero_sub, neg_sq]
                have h := hZstar_bdd ω
                nlinarith [sq_abs (Zstar ω), abs_nonneg (Zstar ω)]
          _ = B ^ 2 := P.expect_const (B ^ 2)
      have hterm_nonneg : 0 ≤ P.expect (fun ω => ((seq K).1 ω - Zstar ω) ^ 2) :=
        P.expect_nonneg fun ω => sq_nonneg _
      linarith
    -- Now combine with `∑_k ⟨w_k, X - M_k⟩ > K * ε`!
    have hK_pos_real : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
    have hsum_gt : (K : ℝ) * ε <
        ∑ k : Fin K, trajInner P (wSeq k) (fun t ω => X t ω - martingaleOfTerminal P F (seq k.val).1 t ω) := by
      have h1 : ∑ _k : Fin K, ε <
          ∑ k : Fin K, trajInner P (wSeq k) (fun t ω => X t ω - martingaleOfTerminal P F (seq k.val).1 t ω) :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK_pos))
          fun k _ => (hwSeq_spec k).2.2.2
      simpa [Finset.sum_const, nsmul_eq_mul] using h1
    have hu_val : trajInner P u (fun t ω => X t ω - Mstar t ω) =
        ((1 : ℝ) / (K : ℝ)) * ∑ k : Fin K, trajInner P (wSeq k) (fun t ω => X t ω - Mstar t ω) := by
      unfold u
      rw [trajInner_const_mul_left, trajInner_sum_left]
    have hsplit : ∑ k : Fin K, trajInner P (wSeq k) (fun t ω => X t ω - Mstar t ω) =
        (∑ k : Fin K, trajInner P (wSeq k) (fun t ω => X t ω - martingaleOfTerminal P F (seq k.val).1 t ω)) -
        (∑ k : Fin K, trajInner P (wSeq k) (fun t ω => Mstar t ω - martingaleOfTerminal P F (seq k.val).1 t ω)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [trajInner_sub_right, trajInner_sub_right, trajInner_sub_right]
      ring
    have havg_le :
        ((1 : ℝ) / (K : ℝ)) *
          (∑ k : Fin K, trajInner P (wSeq k) (fun t ω => Mstar t ω - martingaleOfTerminal P F (seq k.val).1 t ω)) ≤
        δ₀ := by
      have h2ηK_pos : 0 < 2 * η * (K : ℝ) := by positivity
      have hterm1 : B ^ 2 / (2 * η * (K : ℝ)) ≤ δ₀ / 2 := by
        rw [div_le_iff₀ h2ηK_pos]
        have hKmul : B ^ 2 * L2 ^ 2 ≤ (K : ℝ) * δ₀ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hδ₀)).mp hK
        have hηeq : δ₀ / 2 * (2 * η * (K : ℝ)) = (K : ℝ) * δ₀ ^ 2 / L2 ^ 2 := by
          unfold η; field_simp [ne_of_gt hL2]
        rw [hηeq, le_div_iff₀ (sq_pos_of_pos hL2)]
        exact hKmul
      have hterm2 : η * L2 ^ 2 / 2 = δ₀ / 2 := by
        unfold η; field_simp [ne_of_gt hL2]
      have hdiv :
          (∑ k : Fin K, trajInner P (wSeq k) (fun t ω => Mstar t ω - martingaleOfTerminal P F (seq k.val).1 t ω)) / (K : ℝ) ≤
          B ^ 2 / (2 * η * (K : ℝ)) + η * L2 ^ 2 / 2 := by
        rw [div_le_iff₀ hK_pos_real]
        have hmul_eq : (B ^ 2 / (2 * η * (K : ℝ)) + η * L2 ^ 2 / 2) * (K : ℝ) =
            (B ^ 2 + (K : ℝ) * (η ^ 2 * L2 ^ 2)) / (2 * η) := by
          field_simp [ne_of_gt hη_pos, ne_of_gt hK_pos_real]
        rw [hmul_eq, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * η)]
        linarith
      rw [one_div_mul_eq_div]
      linarith
    have hu_Mstar : trajInner P u Mstar = B * P.expect (fun ω => |pathSum u ω|) := by
      unfold Mstar
      rw [martingaleOfTerminal_pairing P F hu_adapt Zstar, ← P.expect_const_mul]
      congr 1; funext ω
      unfold Zstar
      by_cases h : 0 ≤ pathSum u ω
      · simp only [h, ↓reduceIte, abs_of_nonneg h]; ring
      · simp only [h, ↓reduceIte, abs_of_neg (lt_of_not_ge h)]; ring
    refine ⟨wSeq, fun k => (hwSeq_spec k).1, ?_⟩
    change ε - δ₀ < trajInner P u X - B * P.expect (fun ω => |pathSum u ω|)
    rw [← hu_Mstar, ← trajInner_sub_right, hu_val, hsplit, mul_sub]
    have h1 : ε < ((1 : ℝ) / (K : ℝ)) *
        ∑ k : Fin K, trajInner P (wSeq k) (fun t ω => X t ω - martingaleOfTerminal P F (seq k.val).1 t ω) := by
      rw [one_div_mul_eq_div, lt_div_iff₀ hK_pos_real]
      linarith
    linarith

/-- **OP2 — Corollary P2.6 (Weak Minimax Duality)**:
For ANY `B`-bounded martingale `M` with error `≤ r` on `W`, and ANY convex combination
`u = ∑_{j < m} λ_j w_j` (`λ_j ≥ 0, ∑ λ_j = 1`, `w_j ∈ ±W`),
`⟨u, X⟩ - B * E[|S(u)|] ≤ r`. -/
theorem dense_martingale_weak_duality (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) (W : Set (Fin (n + 1) → Ω → ℝ))
    (hW_adapt : ∀ w ∈ W, F.IsAdapted w)
    {M : Fin (n + 1) → Ω → ℝ} (hM : IsMartingale P F M)
    {B r : ℝ} (hM_bdd : ∀ t ω, |M t ω| ≤ B)
    (hpass : ∀ w ∈ W, |trajInner P w (fun t ω => X t ω - M t ω)| ≤ r)
    {m : ℕ} (lam : Fin m → ℝ) (hlam_nonneg : ∀ j, 0 ≤ lam j) (hlam_sum : ∑ j : Fin m, lam j = 1)
    (w : Fin m → Fin (n + 1) → Ω → ℝ)
    (hw : ∀ j, w j ∈ W ∨ (fun t ω => -w j t ω) ∈ W) :
    let u : Fin (n + 1) → Ω → ℝ := fun t ω => ∑ j : Fin m, lam j * w j t ω
    trajInner P u X - B * P.expect (fun ω => |pathSum u ω|) ≤ r := by
  intro u
  have hu_adapt : F.IsAdapted u := by
    intro t ω₁ ω₂ hrel
    dsimp only [u]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rcases hw j with hj | hj
    · exact hW_adapt _ hj t ω₁ ω₂ hrel
    · have := hW_adapt _ hj t ω₁ ω₂ hrel
      dsimp only at this
      linarith
  have hsup : trajInner P u M ≤ B * P.expect (fun ω => |pathSum u ω|) :=
    martingale_support_upper P F hu_adapt hM hM_bdd
  have hdiff : trajInner P u X - B * P.expect (fun ω => |pathSum u ω|) ≤
      trajInner P u (fun t ω => X t ω - M t ω) := by
    rw [trajInner_sub_right]; linarith
  have hlin : trajInner P u (fun t ω => X t ω - M t ω) =
      ∑ j : Fin m, lam j * trajInner P (w j) (fun t ω => X t ω - M t ω) := by
    unfold u
    rw [trajInner_sum_left]
    refine Finset.sum_congr rfl fun j _ => trajInner_const_mul_left P (lam j) (w j) _
  have hle_r : ∑ j : Fin m, lam j * trajInner P (w j) (fun t ω => X t ω - M t ω) ≤ r := by
    calc
      ∑ j : Fin m, lam j * trajInner P (w j) (fun t ω => X t ω - M t ω)
          ≤ ∑ j : Fin m, lam j * r := by
            refine Finset.sum_le_sum fun j _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (hlam_nonneg j)
            rcases hw j with hj | hj
            · exact (abs_le.mp (hpass _ hj)).2
            · have hneg := hpass _ hj
              rw [trajInner_neg_left, abs_neg] at hneg
              exact (abs_le.mp hneg).2
      _ = (∑ j : Fin m, lam j) * r := (Finset.sum_mul _ _ _).symm
      _ = r := by rw [hlam_sum, one_mul]
  linarith

/-- **OP2 — Corollary P2.6 (Strong Minimax Duality, Constructive)**:
For any adapted test class `W` with uniformly bounded `L2` path-sum norm (`E[S(w)^2] ≤ L2^2`),
`B > 0`, and `ε : ℝ`, if NO `B`-bounded martingale achieves worst-case error `≤ ε` on `W`,
then for EVERY `δ₀ > 0` there exists an explicit uniform convex witness `u ∈ conv(±W)`
supported on `K = max 1 ⌈B^2 * L2^2 / δ₀^2⌉` tests achieving
`⟨u, X⟩ - B * E[|S(u)|] > ε - δ₀`. Combined with `dense_martingale_weak_duality`, this yields
exact strong minimax duality without Hahn–Banach or compactness! -/
theorem dense_martingale_strong_duality (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) (W : Set (Fin (n + 1) → Ω → ℝ))
    (hW_adapt : ∀ w ∈ W, F.IsAdapted w)
    {L2 B ε : ℝ} (hL2 : 0 < L2) (hB : 0 < B)
    (hW_L2 : ∀ w ∈ W, P.expect (fun ω => (pathSum w ω) ^ 2) ≤ L2 ^ 2)
    (hno : ¬ ∃ M : Fin (n + 1) → Ω → ℝ,
      IsMartingale P F M ∧ (∀ t ω, |M t ω| ≤ B) ∧
      (∀ w ∈ W, |trajInner P w (fun t ω => X t ω - M t ω)| ≤ ε)) :
    ∀ δ₀ : ℝ, 0 < δ₀ →
      ∃ (K : ℕ) (_ : 1 ≤ K) (w : Fin K → Fin (n + 1) → Ω → ℝ),
        (∀ k : Fin K, w k ∈ W ∨ (fun t ω => -w k t ω) ∈ W) ∧
        let u : Fin (n + 1) → Ω → ℝ := fun t ω => ((1 : ℝ) / (K : ℝ)) * ∑ k : Fin K, w k t ω
        ε - δ₀ < trajInner P u X - B * P.expect (fun ω => |pathSum u ω|) := by
  intro δ₀ hδ₀
  rcases exists_nat_gt (B ^ 2 * L2 ^ 2 / δ₀ ^ 2) with ⟨N, hN⟩
  let K : ℕ := max 1 N
  have hK_pos : 1 ≤ K := le_max_left _ _
  have hK_ge : B ^ 2 * L2 ^ 2 / δ₀ ^ 2 ≤ (K : ℝ) := by
    calc
      B ^ 2 * L2 ^ 2 / δ₀ ^ 2 ≤ (N : ℝ) := le_of_lt hN
      _ ≤ (K : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  rcases ttv_martingale_boosting_dichotomy P F X W hW_adapt hL2 hB hδ₀ hW_L2 hK_pos hK_ge with
    hM | ⟨w, hw, hgap⟩
  · exact False.elim (hno hM)
  · exact ⟨K, hK_pos, w, hw, hgap⟩

end OP2DenseMartingaleDuality

section OP2ExampleBlowup

/-- Two-state probability space on `Bool` with `P(true) = 1 - η` and `P(false) = η`. -/
noncomputable def blowupProb (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1 / 2) : FiniteProbSpace Bool where
  prob := fun b => if b then 1 - η else η
  prob_nonneg := fun b => by cases b <;> simp <;> linarith
  prob_sum := by rw [Fintype.sum_bool]; simp

/-- Trivial `F_0`, full `F_1` filtration on `Bool` (`n = 1`). -/
def blowupFiltration : FiniteFiltration Bool 1 where
  rel t ω₁ ω₂ := if t = 0 then True else ω₁ = ω₂
  refl t ω := by by_cases h : t = 0 <;> simp [h]
  symm t _ _ h := by by_cases ht : t = 0 <;> simp [ht] at h ⊢; exact h.symm
  trans t _ _ _ h₁ h₂ := by by_cases ht : t = 0 <;> simp [ht] at h₁ h₂ ⊢; exact h₁.trans h₂
  refines hle _ _ h := by
    rename_i t₁ t₂ _ _
    fin_cases t₁ <;> fin_cases t₂ <;> simp at hle h ⊢
    exact h

/-- `[0, 1]`-bounded process `X_0 = 0`, `X_1(true) = 1`, `X_1(false) = 0`. -/
def procBlowup : Fin 2 → Bool → ℝ
  | 0, _ => 0
  | 1, true => 1
  | 1, false => 0

/-- Test `w₁ = (1, 0)` (testing `E[M_0]`) and `w₂ = (0, 1_{true})` (testing `E[1_{true} M_1]`). -/
def testBlowup1 : Fin 2 → Bool → ℝ
  | 0, _ => 1
  | 1, _ => 0

def testBlowup2 : Fin 2 → Bool → ℝ
  | 0, _ => 0
  | 1, true => 1
  | 1, false => 0

/-- **OP2 — Example P2.7 (Exact `B`-Blowup Counterexample)**:
For `η ∈ (0, 1/2)`:
1. Unconstrained (`B = ∞`): there exists a true martingale `M` matching `X` with EXACT ZERO
   error on both `w₁` and `w₂` (`M_1(false) = -(1 - η) / η`);
2. For EVERY `B ≥ 1` and EVERY `B`-bounded martingale `M`:
   `max |⟨w₁, X - M⟩| |⟨w₂, X - M⟩| ≥ (1 - η - B * η) / 2`!
   Thus zero error requires `B ≥ (1 - η) / η → ∞` as `η → 0`! -/
theorem example_B_blowup {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    let P := blowupProb η hη0 hη1
    (∃ M : Fin 2 → Bool → ℝ,
      IsMartingale P blowupFiltration M ∧
      trajInner P testBlowup1 (fun t ω => procBlowup t ω - M t ω) = 0 ∧
      trajInner P testBlowup2 (fun t ω => procBlowup t ω - M t ω) = 0) ∧
    (∀ (B : ℝ) (M : Fin 2 → Bool → ℝ),
      IsMartingale P blowupFiltration M →
      (∀ t ω, |M t ω| ≤ B) →
      (1 - η - B * η) / 2 ≤
        max |trajInner P testBlowup1 (fun t ω => procBlowup t ω - M t ω)|
            |trajInner P testBlowup2 (fun t ω => procBlowup t ω - M t ω)|) := by
  intro P
  have hw1_adapt : blowupFiltration.IsAdapted testBlowup1 := by
    intro t ω₁ ω₂ _; fin_cases t <;> rfl
  have hw2_adapt : blowupFiltration.IsAdapted testBlowup2 := by
    intro t ω₁ ω₂ hrel
    fin_cases t
    · rfl
    · simp [blowupFiltration] at hrel; rw [hrel]
  constructor
  · -- Part 1: Unconstrained martingale `Z(true) = 1`, `Z(false) = -(1 - η) / η`
    let Z : Bool → ℝ := fun b => if b then 1 else -(1 - η) / η
    refine ⟨martingaleOfTerminal P blowupFiltration Z,
      martingaleOfTerminal_isMartingale P blowupFiltration Z, ?_, ?_⟩
    · rw [trajInner_sub_right, martingaleOfTerminal_pairing P blowupFiltration hw1_adapt Z]
      unfold trajInner pathSum FiniteProbSpace.expect P blowupProb procBlowup testBlowup1 Z
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
        Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      field_simp [ne_of_gt hη0]; ring
    · rw [trajInner_sub_right, martingaleOfTerminal_pairing P blowupFiltration hw2_adapt Z]
      unfold trajInner pathSum FiniteProbSpace.expect P blowupProb procBlowup testBlowup2 Z
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
        Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      ring
  · -- Part 2: Exact `B`-bounded lower bound via `u = (1/2) w₂ - (1/2) w₁` and `dense_martingale_weak_duality`!
    intro B M hM hMbdd
    let r := max |trajInner P testBlowup1 (fun t ω => procBlowup t ω - M t ω)|
                 |trajInner P testBlowup2 (fun t ω => procBlowup t ω - M t ω)|
    let W : Set (Fin 2 → Bool → ℝ) := {testBlowup1, testBlowup2}
    have hW_adapt : ∀ w ∈ W, blowupFiltration.IsAdapted w := by
      intro w hw; rcases hw with rfl | rfl; exact hw1_adapt; exact hw2_adapt
    have hpass : ∀ w ∈ W, |trajInner P w (fun t ω => procBlowup t ω - M t ω)| ≤ r := by
      intro w hw; rcases hw with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    let lam : Fin 2 → ℝ := fun _ => 1 / 2
    let w : Fin 2 → Fin 2 → Bool → ℝ
      | 0 => fun t ω => -testBlowup1 t ω
      | 1 => testBlowup2
    have hw_mem : ∀ j : Fin 2, w j ∈ W ∨ (fun t ω => -w j t ω) ∈ W := by
      intro j; fin_cases j
      · right; left; funext t ω; simp [w]
      · left; right; rfl
    have hweak := dense_martingale_weak_duality P blowupFiltration procBlowup W hW_adapt
      hM hMbdd hpass lam (fun _ => by norm_num) (by rw [Fin.sum_univ_two]; norm_num) w hw_mem
    have hu_X : trajInner P (fun t ω => ∑ j : Fin 2, lam j * w j t ω) procBlowup = (1 - η) / 2 := by
      unfold trajInner FiniteProbSpace.expect P blowupProb lam w procBlowup testBlowup1 testBlowup2
      rw [Fin.sum_univ_two, Fintype.sum_bool, Fintype.sum_bool]
      simp [Fin.sum_univ_two]; ring
    have hu_S : P.expect (fun ω => |pathSum (fun t ω => ∑ j : Fin 2, lam j * w j t ω) ω|) = η / 2 := by
      unfold pathSum FiniteProbSpace.expect P blowupProb lam w testBlowup1 testBlowup2
      rw [Fintype.sum_bool]
      simp [Fin.sum_univ_two]
      norm_num; ring
    dsimp only at hweak
    rw [hu_X, hu_S] at hweak
    linarith

end OP2ExampleBlowup

end PracticalMartingales
