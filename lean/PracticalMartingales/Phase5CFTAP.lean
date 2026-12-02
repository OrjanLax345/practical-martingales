import PracticalMartingales.Phase3Duality
import PracticalMartingales.Phase4Frontiers

/-!
# Phase 5 (Peak A): Computational Fundamental Theorem of Asset Pricing (Practical FTAP)
# and Practical Martingale Market Making

This module formalizes the finite-horizon discrete core of Phase 5 Peak A
(`notes/phase5_cftap.md`), uniting Dalang–Morton–Willinger (1990) FTAP,
Frittelli (2000) minimal-entropy EMMs, Bernardo–Ledoit (2000) good-deal bounds,
Aldous's practical martingales, and cost-function automated market making (LMSR /
Bregman AMMs) — completely constructively and without Hahn–Banach or compactness:

1. **Gibbs Variational Inequality (`gibbs_variational_inequality`)**:
   Exact elementary proof (via `log u ≤ u - 1`) of `-Λ(W) ≤ KL(Q ‖ P) + E_Q[W]`.
2. **Constructive Entropic / KL Practical FTAP (Theorem P5.1)**:
   - `entropic_practical_ftap_dichotomy`: Exponential-tilt boosting (`η = ε / (2 B^2)`,
     `K = ⌈4 Δ B^2 / (3 ε^2)⌉`) constructively outputs EITHER an explicit `k`-sparse
     `(Hset, ε)`-PEMM `Q*` with `KL(Q* ‖ P) ≤ Δ` and explicit density bounds
     `exp(-4 Δ B / (3 ε)) ≤ dQ*/dP ≤ exp(4 Δ B / (3 ε))`, OR an explicit `k*`-sparse
     CARA exponential-utility arbitrage `E_P[exp(-W_{H*})] < exp(-Δ / 3)`.
   - `entropic_practical_ftap_soundness`: Exact Gibbs soundness converse.
3. **Constructive `κ`-Good-Deal Practical FTAP (Theorem P5.2)**:
   - `good_deal_practical_ftap_dichotomy`: Box-projected boosting onto `[1, κ]`
     (`η = ε / (2 B^2)`, `K = ⌈4 (κ - 1)^2 B^2 / ε^2⌉`) constructively outputs EITHER
     an explicit `κ`-ratio Bernardo–Ledoit `(Hset, ε)`-PEMM `Q* ∈ K_BL(κ)`, OR an
     explicit `K`-sparse Bernardo–Ledoit good-deal arbitrage
     `E_P[(W_{H*})_+] - κ E_P[(W_{H*})_-] > ε / 2`.
   - `good_deal_practical_ftap_soundness`: Exact soundness converse (`∃ h ∈ Hset,
     |E_Q[W_h]| > ε / (2 κ)` for every `Q ∈ K_BL(κ)`).
   - `good_deal_weak_duality`: Weak minimax duality for `K_BL(κ)` vs `conv(±Hset)`.
4. **Unconditional Parity-Noise Density-Ratio Separation (Theorem P5.3(1))**:
   - `parity_noise_unique_emm_separation`: For every `m ≥ 1` and `η ∈ (0, 1/2)`,
     the parity-noise process has unique exact EMM `Q* = Unif` with exact density ratio
     `κ(Q*) = (1 - η) / η` and `KL(Q* ‖ P) = (1/2) log(1 / (4 η (1 - η)))`, while
     `Q = P` (`κ = 1, KL = 0`) is an exact PEMM for every strategy ignoring at least
     one coordinate.
5. **Practical Martingale Market Making — LMSR / Bregman AMM (Theorem P5.4)**:
   - `amm_equilibrium_liquidity_mpp`: Equilibrium Liquidity–MPP law
     `|E[X_T] - E[X_0]| ≤ √(2 β η_eq / b)`.
   - `amm_bounded_loss_self_calibration`: Bounded-loss self-calibration law
     `∑_t (E[h_t (Y - X_t)])^2 ≤ 2 β D_max` and mistake bound `≤ 2 β D_max / ε^2`
     completely independent of `b` and `n`.
-/

namespace PracticalMartingales

open scoped BigOperators
open Classical

/-! ## Section 1: Cumulative Strategy Wealth, Density-Tilted Measures, KL & Gibbs Inequality -/

section DensityAndGibbs

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- Cumulative trading wealth `W_H(ω) = ∑_{t=0}^{n-1} H_t(ω) (X_{t+1}(ω) - X_t(ω))`. -/
def stratWealth (X : Fin (n + 1) → Ω → ℝ) (H : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ t : Fin n, H t ω * (X t.succ ω - X t.castSucc ω)

omit [Fintype Ω] in
lemma stratWealth_smul (X : Fin (n + 1) → Ω → ℝ) (c : ℝ) (H : Fin n → Ω → ℝ) (ω : Ω) :
    stratWealth X (fun t ω' => c * H t ω') ω = c * stratWealth X H ω := by
  unfold stratWealth
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => by ring

omit [Fintype Ω] in
lemma stratWealth_sum {ι : Type*} (s : Finset ι) (X : Fin (n + 1) → Ω → ℝ)
    (H : ι → Fin n → Ω → ℝ) (ω : Ω) :
    stratWealth X (fun t ω' => ∑ i ∈ s, H i t ω') ω = ∑ i ∈ s, stratWealth X (H i) ω := by
  unfold stratWealth
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

omit [Fintype Ω] in
lemma stratWealth_linComb {k : ℕ} (X : Fin (n + 1) → Ω → ℝ) (c : ℝ)
    (sSeq : Fin k → ℝ) (hSeq : Fin k → Fin n → Ω → ℝ) (ω : Ω) :
    stratWealth X (fun t ω' => c * ∑ j : Fin k, sSeq j * hSeq j t ω') ω =
      c * ∑ j : Fin k, sSeq j * stratWealth X (hSeq j) ω := by
  rw [stratWealth_smul, stratWealth_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => stratWealth_smul X (sSeq j) (hSeq j) ω

omit [Fintype Ω] in
lemma isMeasurable_linComb (F : FiniteFiltration Ω n) {k : ℕ} (c : ℝ)
    (sSeq : Fin k → ℝ) (hSeq : Fin k → Fin n → Ω → ℝ)
    (hpred : ∀ j : Fin k, ∀ t : Fin n, F.IsMeasurable t.castSucc (hSeq j t)) :
    ∀ t : Fin n, F.IsMeasurable t.castSucc (fun ω => c * ∑ j : Fin k, sSeq j * hSeq j t ω) := by
  intro t ω₁ ω₂ hrel
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hpred j t ω₁ ω₂ hrel]

lemma exists_pos_prob (P : FiniteProbSpace Ω) : ∃ ω : Ω, 0 < P.prob ω := by
  by_contra hall
  push Not at hall
  have hle : ∑ ω : Ω, P.prob ω ≤ 0 := Finset.sum_nonpos fun ω _ => hall ω
  linarith [P.prob_sum]

/-- Density-tilted probability measure `dQ = Z dP` on `Ω`. -/
def densityProb (P : FiniteProbSpace Ω) (Z : Ω → ℝ)
    (hZ_nn : ∀ ω, 0 ≤ Z ω) (hZ_one : P.expect Z = 1) : FiniteProbSpace Ω where
  prob ω := P.prob ω * Z ω
  prob_nonneg ω := mul_nonneg (P.prob_nonneg ω) (hZ_nn ω)
  prob_sum := hZ_one

lemma densityProb_expect (P : FiniteProbSpace Ω) (Z : Ω → ℝ)
    (hZ_nn : ∀ ω, 0 ≤ Z ω) (hZ_one : P.expect Z = 1) (f : Ω → ℝ) :
    (densityProb P Z hZ_nn hZ_one).expect f = P.expect (fun ω => Z ω * f ω) := by
  unfold FiniteProbSpace.expect densityProb
  refine Finset.sum_congr rfl fun ω _ => by ring

/-- Relative entropy (KL divergence) `KL(Q ‖ P) = E_P[Z log Z]` with `0 log 0 := 0`. -/
noncomputable def klDiv (P : FiniteProbSpace Ω) (Z : Ω → ℝ) : ℝ :=
  P.expect (fun ω => if 0 < Z ω then Z ω * Real.log (Z ω) else 0)

/-- Bernardo–Ledoit `κ`-ratio equivalence class `K_BL(κ)`:
`∃ λ > 0, ∀ ω, λ ≤ Z(ω) ≤ κ λ`. -/
def IsBLRatio (κ : ℝ) (Z : Ω → ℝ) : Prop :=
  ∃ lam : ℝ, 0 < lam ∧ ∀ ω : Ω, lam ≤ Z ω ∧ Z ω ≤ κ * lam

lemma isBLRatio_bounds (P : FiniteProbSpace Ω) {κ : ℝ} {Z : Ω → ℝ}
    (hκ : 1 < κ) (hZ_one : P.expect Z = 1) (hBL : IsBLRatio κ Z) :
    ∀ ω : Ω, 1 / κ ≤ Z ω ∧ Z ω ≤ κ := by
  rcases hBL with ⟨lam, hlam_pos, hZ⟩
  have hlam_le : lam ≤ 1 := by
    have h1 : P.expect (fun _ => lam) ≤ P.expect Z := P.expect_mono fun ω => (hZ ω).1
    rw [P.expect_const, hZ_one] at h1
    exact h1
  have hone_le : 1 ≤ κ * lam := by
    have h2 : P.expect Z ≤ P.expect (fun _ => κ * lam) := P.expect_mono fun ω => (hZ ω).2
    rw [P.expect_const, hZ_one] at h2
    exact h2
  have hκ_pos : 0 < κ := by linarith
  have hinv_le : 1 / κ ≤ lam := by
    rw [div_le_iff₀ hκ_pos]; linarith
  intro ω
  exact ⟨le_trans hinv_le (hZ ω).1, le_trans (hZ ω).2 (by nlinarith)⟩

/-- Exponential-tilt partition function `Z(W) = E_P[exp(-W)]`. -/
noncomputable def expTiltZ (P : FiniteProbSpace Ω) (W : Ω → ℝ) : ℝ :=
  P.expect (fun ω => Real.exp (-W ω))

lemma expTiltZ_pos (P : FiniteProbSpace Ω) (W : Ω → ℝ) : 0 < expTiltZ P W := by
  rcases exists_pos_prob P with ⟨ω₀, hω₀⟩
  unfold expTiltZ FiniteProbSpace.expect
  refine Finset.sum_pos' (fun ω _ => mul_nonneg (P.prob_nonneg ω) (le_of_lt (Real.exp_pos _))) ?_
  exact ⟨ω₀, Finset.mem_univ ω₀, mul_pos hω₀ (Real.exp_pos _)⟩

/-- Log-partition (cumulant) function `Λ(W) = log E_P[exp(-W)]`. -/
noncomputable def logPart (P : FiniteProbSpace Ω) (W : Ω → ℝ) : ℝ :=
  Real.log (expTiltZ P W)

/-- Exponentially tilted density `dQ_W/dP = exp(-W) / E_P[exp(-W)]`. -/
noncomputable def expTiltDensity (P : FiniteProbSpace Ω) (W : Ω → ℝ) (ω : Ω) : ℝ :=
  Real.exp (-W ω) / expTiltZ P W

lemma expTiltDensity_pos (P : FiniteProbSpace Ω) (W : Ω → ℝ) (ω : Ω) :
    0 < expTiltDensity P W ω :=
  div_pos (Real.exp_pos _) (expTiltZ_pos P W)

lemma expTiltDensity_nonneg (P : FiniteProbSpace Ω) (W : Ω → ℝ) (ω : Ω) :
    0 ≤ expTiltDensity P W ω :=
  le_of_lt (expTiltDensity_pos P W ω)

lemma expTiltDensity_expect_one (P : FiniteProbSpace Ω) (W : Ω → ℝ) :
    P.expect (expTiltDensity P W) = 1 := by
  unfold expTiltDensity FiniteProbSpace.expect
  have hmul : ∑ ω : Ω, P.prob ω * (Real.exp (-W ω) / expTiltZ P W) =
      (∑ ω : Ω, P.prob ω * Real.exp (-W ω)) / expTiltZ P W := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ => by ring
  rw [hmul]
  exact div_self (ne_of_gt (expTiltZ_pos P W))

/-- Exponentially tilted probability measure `Q_W`. -/
noncomputable def expTiltProb (P : FiniteProbSpace Ω) (W : Ω → ℝ) : FiniteProbSpace Ω :=
  densityProb P (expTiltDensity P W) (expTiltDensity_nonneg P W) (expTiltDensity_expect_one P W)

/-- Exact KL identity for exponential tilts: `KL(Q_W ‖ P) = -Λ(W) - E_{Q_W}[W]`. -/
lemma klDiv_expTilt (P : FiniteProbSpace Ω) (W : Ω → ℝ) :
    klDiv P (expTiltDensity P W) = -logPart P W - (expTiltProb P W).expect W := by
  unfold klDiv expTiltProb
  rw [densityProb_expect]
  have hpt : ∀ ω : Ω,
      (if 0 < expTiltDensity P W ω then
          expTiltDensity P W ω * Real.log (expTiltDensity P W ω) else 0) =
        (-logPart P W) * expTiltDensity P W ω - expTiltDensity P W ω * W ω := by
    intro ω
    have hpos := expTiltDensity_pos P W ω
    simp only [hpos, ↓reduceIte]
    unfold expTiltDensity logPart
    rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt (expTiltZ_pos P W)), Real.log_exp]
    ring
  simp_rw [hpt]
  rw [P.expect_sub, P.expect_const_mul, expTiltDensity_expect_one, mul_one]

/-- **Peak A — Gibbs Variational Inequality (Exact Soundness Core of Theorem P5.1)**:
For EVERY finite probability space `P`, EVERY random variable `W : Ω → ℝ`, and EVERY
probability density `Z ≥ 0` (`E_P[Z] = 1`, `Q := Z dP`):
`-log E_P[exp(-W)] ≤ KL(Q ‖ P) + E_Q[W]`. -/
theorem gibbs_variational_inequality (P : FiniteProbSpace Ω) (W : Ω → ℝ)
    (Z : Ω → ℝ) (hZ_nn : ∀ ω, 0 ≤ Z ω) (hZ_one : P.expect Z = 1) :
    -logPart P W ≤ klDiv P Z + (densityProb P Z hZ_nn hZ_one).expect W := by
  have hE0 : 0 < expTiltZ P W := expTiltZ_pos P W
  have hpt : ∀ ω : Ω,
      P.prob ω * (-(Z ω * W ω) - (if 0 < Z ω then Z ω * Real.log (Z ω) else 0) -
          Z ω * logPart P W) ≤
        P.prob ω * (Real.exp (-W ω) / expTiltZ P W) - P.prob ω * Z ω := by
    intro ω
    by_cases hpos : 0 < Z ω
    · simp only [hpos, ↓reduceIte]
      have hden : 0 < Z ω * expTiltZ P W := mul_pos hpos hE0
      have hu : 0 < Real.exp (-W ω) / (Z ω * expTiltZ P W) := div_pos (Real.exp_pos _) hden
      have hlog := Real.log_le_sub_one_of_pos hu
      rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hden),
        Real.log_mul (ne_of_gt hpos) (ne_of_gt hE0), Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (mul_nonneg (P.prob_nonneg ω) (hZ_nn ω))
      have hsimp : P.prob ω * Z ω * (Real.exp (-W ω) / (Z ω * expTiltZ P W) - 1) =
          P.prob ω * (Real.exp (-W ω) / expTiltZ P W) - P.prob ω * Z ω := by
        field_simp [ne_of_gt hpos, ne_of_gt hE0]
      have hlhs : P.prob ω * Z ω * (-W ω - (Real.log (Z ω) + Real.log (expTiltZ P W))) =
          P.prob ω * (-(Z ω * W ω) - Z ω * Real.log (Z ω) - Z ω * logPart P W) := by
        unfold logPart; ring
      linarith
    · have hZ0 : Z ω = 0 := le_antisymm (not_lt.mp hpos) (hZ_nn ω)
      simp only [hpos, ↓reduceIte]
      simp only [hZ0, zero_mul, neg_zero, sub_zero, mul_zero]
      exact mul_nonneg (P.prob_nonneg ω) (div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hE0))
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun ω _ => hpt ω
  have hrhs : ∑ ω : Ω, (P.prob ω * (Real.exp (-W ω) / expTiltZ P W) - P.prob ω * Z ω) = 0 := by
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ ω : Ω, P.prob ω * (Real.exp (-W ω) / expTiltZ P W) = 1 :=
      expTiltDensity_expect_one P W
    have h2 : ∑ ω : Ω, P.prob ω * Z ω = 1 := hZ_one
    linarith
  have hlhs : ∑ ω : Ω, P.prob ω * (-(Z ω * W ω) - (if 0 < Z ω then Z ω * Real.log (Z ω) else 0) -
        Z ω * logPart P W) =
      -((densityProb P Z hZ_nn hZ_one).expect W) - klDiv P Z - logPart P W := by
    have hsplit : ∀ ω : Ω,
        P.prob ω * (-(Z ω * W ω) - (if 0 < Z ω then Z ω * Real.log (Z ω) else 0) -
            Z ω * logPart P W) =
          -(P.prob ω * (Z ω * W ω)) -
            P.prob ω * (if 0 < Z ω then Z ω * Real.log (Z ω) else 0) -
            (P.prob ω * Z ω) * logPart P W := fun ω => by ring
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul]
    rw [show (∑ ω : Ω, P.prob ω * Z ω) = 1 from hZ_one, one_mul]
    rw [densityProb_expect]
    rfl
  linarith

end DensityAndGibbs

/-! ## Section 2: Constructive Entropic / KL Practical FTAP (Theorem P5.1) -/

section EntropicPracticalFTAP

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- One-step log-partition drop for exponential-tilt boosting (pure algebra via
`exp_le_one_add_add_sq` and `Real.add_one_le_exp`). -/
lemma logPart_step_drop (P : FiniteProbSpace Ω) (W g : Ω → ℝ) {B η : ℝ}
    (_hB : 0 < B) (hη0 : 0 < η) (hηB : η * B ≤ 1 / 2)
    (hg : ∀ ω, |g ω| ≤ B) :
    logPart P (fun ω => W ω + η * g ω) - logPart P W ≤
      -η * (expTiltProb P W).expect g + η ^ 2 * B ^ 2 := by
  have hZ0 : 0 < expTiltZ P W := expTiltZ_pos P W
  have hZ1 : 0 < expTiltZ P (fun ω => W ω + η * g ω) := expTiltZ_pos P _
  have hratio : expTiltZ P (fun ω => W ω + η * g ω) / expTiltZ P W =
      (expTiltProb P W).expect (fun ω => Real.exp (-η * g ω)) := by
    unfold expTiltProb
    rw [densityProb_expect]
    unfold expTiltZ expTiltDensity FiniteProbSpace.expect
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hexp : Real.exp (-(W ω + η * g ω)) = Real.exp (-W ω) * Real.exp (-η * g ω) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only
    rw [hexp]
    unfold expTiltZ FiniteProbSpace.expect
    ring
  have hle_exp : expTiltZ P (fun ω => W ω + η * g ω) / expTiltZ P W ≤
      Real.exp (-η * (expTiltProb P W).expect g + η ^ 2 * B ^ 2) := by
    rw [hratio]
    have hquad : (expTiltProb P W).expect (fun ω => Real.exp (-η * g ω)) ≤
        (expTiltProb P W).expect (fun ω => 1 - η * g ω + η ^ 2 * B ^ 2) := by
      refine (expTiltProb P W).expect_mono fun ω => ?_
      have harg : -η * g ω ≤ 1 / 2 := by
        have habs : |g ω| ≤ B := hg ω
        have hlo : -B ≤ g ω := (abs_le.mp habs).1
        nlinarith
      have h1 := exp_le_one_add_add_sq harg
      have hsq : (-η * g ω) ^ 2 ≤ η ^ 2 * B ^ 2 := by
        have hgsq : (g ω) ^ 2 ≤ B ^ 2 := by
          have ⟨hlo, hhi⟩ := abs_le.mp (hg ω)
          nlinarith
        have : (-η * g ω) ^ 2 = η ^ 2 * (g ω) ^ 2 := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hgsq (sq_nonneg η)
      linarith
    have hlin : (expTiltProb P W).expect (fun ω => 1 - η * g ω + η ^ 2 * B ^ 2) =
        (-η * (expTiltProb P W).expect g + η ^ 2 * B ^ 2) + 1 := by
      have hrew : (fun ω => 1 - η * g ω + η ^ 2 * B ^ 2) =
          fun ω => (1 + η ^ 2 * B ^ 2) + (-η) * g ω := funext fun ω => by ring
      rw [hrew, (expTiltProb P W).expect_add, (expTiltProb P W).expect_const,
        (expTiltProb P W).expect_const_mul]
      ring
    have hadd := Real.add_one_le_exp (-η * (expTiltProb P W).expect g + η ^ 2 * B ^ 2)
    linarith
  have hlog := Real.log_le_log (div_pos hZ1 hZ0) hle_exp
  rw [Real.log_div (ne_of_gt hZ1) (ne_of_gt hZ0), Real.log_exp] at hlog
  exact hlog

/-- **Peak A — Theorem P5.1(1)&(2) (Constructive Entropic / KL Practical FTAP)**:
On ANY finite filtered probability space `(Ω, F, P)`, for ANY nonempty class `Hset` of
predictable strategies with `|W_H| ≤ B`, `B > 0`, `Δ > 0`, `0 < ε ≤ B`, setting
`η := ε / (2 B^2)` and `K := Nat.ceil (4 Δ B^2 / (3 ε^2))`, exponential-tilt boosting
constructively (without Hahn–Banach or compactness) yields EITHER:
1. An explicit `k`-sparse (`k < K`) `(Hset, ε)`-PEMM `Q* = expTiltProb P W_k` with
   `KL(Q* ‖ P) ≤ Δ` and explicit density bounds `exp(-4 Δ B / (3 ε)) ≤ Z* ≤ exp(4 Δ B / (3 ε))`, OR
2. An explicit `k*`-sparse (`k* ≤ K`) predictable CARA exponential-utility arbitrage `H*`
   with `E_P[exp(-W_{H*})] < exp(-Δ / 3)`. -/
theorem entropic_practical_ftap_dichotomy (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ)
    (Hset : Set (Fin n → Ω → ℝ)) (hH_ne : Hset.Nonempty)
    (hH_pred : ∀ H ∈ Hset, ∀ t : Fin n, F.IsMeasurable t.castSucc (H t))
    {B Δ ε : ℝ} (hB : 0 < B) (hΔ : 0 < Δ) (hε0 : 0 < ε) (hεB : ε ≤ B)
    (hH_bdd : ∀ H ∈ Hset, ∀ ω, |stratWealth X H ω| ≤ B) :
    let η : ℝ := ε / (2 * B ^ 2)
    let K : ℕ := Nat.ceil (4 * Δ * B ^ 2 / (3 * ε ^ 2))
    (∃ (k : ℕ) (_ : k < K) (hSeq : Fin k → Fin n → Ω → ℝ) (sSeq : Fin k → ℝ),
      (∀ j : Fin k, hSeq j ∈ Hset) ∧
      (∀ j : Fin k, sSeq j = 1 ∨ sSeq j = -1) ∧
      let W : Ω → ℝ := fun ω => η * ∑ j : Fin k, sSeq j * stratWealth X (hSeq j) ω
      klDiv P (expTiltDensity P W) ≤ Δ ∧
      (∀ ω, Real.exp (-(4 * Δ * B / (3 * ε))) ≤ expTiltDensity P W ω ∧
            expTiltDensity P W ω ≤ Real.exp (4 * Δ * B / (3 * ε))) ∧
      (∀ H ∈ Hset, |(expTiltProb P W).expect (stratWealth X H)| ≤ ε))
    ∨
    (∃ (k : ℕ) (_ : k ≤ K) (hSeq : Fin k → Fin n → Ω → ℝ) (sSeq : Fin k → ℝ),
      (∀ j : Fin k, hSeq j ∈ Hset) ∧
      (∀ j : Fin k, sSeq j = 1 ∨ sSeq j = -1) ∧
      let Hstar : Fin n → Ω → ℝ := fun t ω => η * ∑ j : Fin k, sSeq j * hSeq j t ω
      (∀ t : Fin n, F.IsMeasurable t.castSucc (Hstar t)) ∧
      P.expect (fun ω => Real.exp (-stratWealth X Hstar ω)) < Real.exp (-Δ / 3)) := by
  intro η K
  rcases hH_ne with ⟨H₀, hH₀⟩
  have hη0 : 0 < η := by dsimp only [η]; positivity
  have hηB : η * B ≤ 1 / 2 := by
    dsimp only [η]
    have hmul : ε / (2 * B ^ 2) * B = ε / (2 * B) := by field_simp [ne_of_gt hB]
    rw [hmul, div_le_iff₀ (by positivity : 0 < 2 * B)]
    linarith
  have hK_real : 4 * Δ * B ^ 2 / (3 * ε ^ 2) ≤ (K : ℝ) := Nat.le_ceil _
  have hK_pos_real : (0 : ℝ) < 4 * Δ * B ^ 2 / (3 * ε ^ 2) := by positivity
  -- Constructive step oracle picking a violating `(h, s) ∈ Hset × {-1, 1}` whenever one exists
  let pickStep : (Ω → ℝ) → (Fin n → Ω → ℝ) × ℝ := fun W =>
    if h : ∃ H ∈ Hset, ε < |(expTiltProb P W).expect (stratWealth X H)| then
      let H := Classical.choose h
      let s : ℝ := if 0 ≤ (expTiltProb P W).expect (stratWealth X H) then 1 else -1
      (H, s)
    else (H₀, 1)
  have hpick_mem : ∀ W, (pickStep W).1 ∈ Hset := by
    intro W; dsimp only [pickStep]
    by_cases h : ∃ H ∈ Hset, ε < |(expTiltProb P W).expect (stratWealth X H)|
    · simp only [h, ↓reduceDIte]; exact (Classical.choose_spec h).1
    · simp only [h, ↓reduceDIte]; exact hH₀
  have hpick_sign : ∀ W, (pickStep W).2 = 1 ∨ (pickStep W).2 = -1 := by
    intro W; dsimp only [pickStep]
    split_ifs <;> simp
  have hpick_viol : ∀ W, (∃ H ∈ Hset, ε < |(expTiltProb P W).expect (stratWealth X H)|) →
      ε < (expTiltProb P W).expect (fun ω => (pickStep W).2 * stratWealth X (pickStep W).1 ω) := by
    intro W h
    dsimp only [pickStep]
    simp only [h, ↓reduceDIte]
    have hspec := (Classical.choose_spec h).2
    rw [(expTiltProb P W).expect_const_mul]
    by_cases hnn : 0 ≤ (expTiltProb P W).expect (stratWealth X (Classical.choose h))
    · simp only [hnn, ↓reduceIte, one_mul]
      rwa [abs_of_nonneg hnn] at hspec
    · simp only [hnn, ↓reduceIte, neg_one_mul]
      rwa [abs_of_neg (lt_of_not_ge hnn)] at hspec
  -- Recursive boosting trajectory `Wseq k`
  let Wseq : ℕ → Ω → ℝ := Nat.rec (fun _ => 0) fun _ Wprev ω =>
    Wprev ω + η * ((pickStep Wprev).2 * stratWealth X (pickStep Wprev).1 ω)
  have hWseq_zero : ∀ ω, Wseq 0 ω = 0 := fun _ => rfl
  have hWseq_succ : ∀ k ω, Wseq (k + 1) ω =
      Wseq k ω + η * ((pickStep (Wseq k)).2 * stratWealth X (pickStep (Wseq k)).1 ω) :=
    fun _ _ => rfl
  have hWseq_repr : ∀ (k : ℕ) (ω : Ω),
      Wseq k ω = η * ∑ j : Fin k, (pickStep (Wseq j.val)).2 *
        stratWealth X (pickStep (Wseq j.val)).1 ω := by
    intro k
    induction k with
    | zero => intro ω; simp [hWseq_zero]
    | succ k ih =>
      intro ω
      rw [hWseq_succ, ih ω, Fin.sum_univ_castSucc, mul_add]
      rfl
  -- Check whether the algorithm halts at some round `k < K`
  by_cases hhalt : ∃ k : ℕ, k < K ∧
      (logPart P (Wseq k) < -Δ / 3 ∨
        ∀ H ∈ Hset, |(expTiltProb P (Wseq k)).expect (stratWealth X H)| ≤ ε)
  · -- Halted at the first stopping round `k < K`
    let k := Nat.find hhalt
    have hk_spec := Nat.find_spec hhalt
    have hk_lt : k < K := hk_spec.1
    have hk_real_lt : (k : ℝ) < 4 * Δ * B ^ 2 / (3 * ε ^ 2) := by
      have hceil_lt := Nat.lt_ceil.mp hk_lt
      exact hceil_lt
    let hSeq : Fin k → Fin n → Ω → ℝ := fun j => (pickStep (Wseq j.val)).1
    let sSeq : Fin k → ℝ := fun j => (pickStep (Wseq j.val)).2
    have hh_mem : ∀ j : Fin k, hSeq j ∈ Hset := fun j => hpick_mem (Wseq j.val)
    have hs_sign : ∀ j : Fin k, sSeq j = 1 ∨ sSeq j = -1 := fun j => hpick_sign (Wseq j.val)
    have hW_eq : Wseq k = fun ω => η * ∑ j : Fin k, sSeq j * stratWealth X (hSeq j) ω :=
      funext (hWseq_repr k)
    by_cases harb : logPart P (Wseq k) < -Δ / 3
    · -- Outcome (2) triggered at Step 1 (`k < K`)
      right
      refine ⟨k, le_of_lt hk_lt, hSeq, sSeq, hh_mem, hs_sign, ?_, ?_⟩
      · exact isMeasurable_linComb F η sSeq hSeq (fun j => hH_pred _ (hh_mem j))
      · have hwealth : stratWealth X (fun t ω => η * ∑ j : Fin k, sSeq j * hSeq j t ω) = Wseq k := by
          funext ω; rw [stratWealth_linComb, hW_eq]
        rw [hwealth]
        have hlt := Real.exp_lt_exp.mpr harb
        rwa [logPart, Real.exp_log (expTiltZ_pos P (Wseq k))] at hlt
    · -- Outcome (1) triggered at Step 2 (`PASS` with `-logPart ≤ Δ/3` and `k < 4 Δ B^2 / (3 ε^2)`)
      left
      have hpass : ∀ H ∈ Hset, |(expTiltProb P (Wseq k)).expect (stratWealth X H)| ≤ ε :=
        hk_spec.2.resolve_left harb
      have hlog_ge : -Δ / 3 ≤ logPart P (Wseq k) := not_lt.mp harb
      have hEW_le : |(expTiltProb P (Wseq k)).expect (Wseq k)| ≤ 2 * Δ / 3 := by
        have hQeq : (expTiltProb P (Wseq k)).expect (Wseq k) =
            (expTiltProb P (Wseq k)).expect
              (fun ω => η * ∑ j : Fin k, sSeq j * stratWealth X (hSeq j) ω) :=
          congrArg (expTiltProb P (Wseq k)).expect hW_eq
        rw [hQeq, (expTiltProb P (Wseq k)).expect_const_mul,
          (expTiltProb P (Wseq k)).expect_sum Finset.univ _,
          abs_mul, abs_of_pos hη0]
        have hsum_le : |∑ j : Fin k, (expTiltProb P (Wseq k)).expect
              (fun ω => sSeq j * stratWealth X (hSeq j) ω)| ≤ (k : ℝ) * ε := by
          calc
            |∑ j : Fin k, (expTiltProb P (Wseq k)).expect
                (fun ω => sSeq j * stratWealth X (hSeq j) ω)|
                ≤ ∑ j : Fin k, |(expTiltProb P (Wseq k)).expect
                    (fun ω => sSeq j * stratWealth X (hSeq j) ω)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j : Fin k, ε := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [(expTiltProb P (Wseq k)).expect_const_mul, abs_mul]
                have hs1 : |sSeq j| = 1 := by
                  rcases hs_sign j with h | h <;> simp [h]
                rw [hs1, one_mul]
                exact hpass (hSeq j) (hh_mem j)
            _ = (k : ℝ) * ε := by simp
        have hprod_le : η * ((k : ℝ) * ε) ≤ 2 * Δ / 3 := by
          have hkηε : η * ((k : ℝ) * ε) < η * ((4 * Δ * B ^ 2 / (3 * ε ^ 2)) * ε) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hk_real_lt hε0) hη0
          have heq : η * ((4 * Δ * B ^ 2 / (3 * ε ^ 2)) * ε) = 2 * Δ / 3 := by
            dsimp only [η]; field_simp [ne_of_gt hB, ne_of_gt hε0]; ring
          linarith
        exact le_trans (mul_le_mul_of_nonneg_left hsum_le (le_of_lt hη0)) hprod_le
      have hKL : klDiv P (expTiltDensity P (Wseq k)) ≤ Δ := by
        rw [klDiv_expTilt]
        have h1 := (abs_le.mp hEW_le).1
        linarith
      have hW_bdd : ∀ ω, |Wseq k ω| ≤ 2 * Δ * B / (3 * ε) := by
        intro ω
        rw [hW_eq, abs_mul, abs_of_pos hη0]
        have hsum_le : |∑ j : Fin k, sSeq j * stratWealth X (hSeq j) ω| ≤ (k : ℝ) * B := by
          calc
            |∑ j : Fin k, sSeq j * stratWealth X (hSeq j) ω|
                ≤ ∑ j : Fin k, |sSeq j * stratWealth X (hSeq j) ω| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j : Fin k, B := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [abs_mul]
                have hs1 : |sSeq j| = 1 := by
                  rcases hs_sign j with h | h <;> simp [h]
                rw [hs1, one_mul]
                exact hH_bdd (hSeq j) (hh_mem j) ω
            _ = (k : ℝ) * B := by simp
        have hprod_le : η * ((k : ℝ) * B) ≤ 2 * Δ * B / (3 * ε) := by
          have hkηB : η * ((k : ℝ) * B) < η * ((4 * Δ * B ^ 2 / (3 * ε ^ 2)) * B) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hk_real_lt hB) hη0
          have heq : η * ((4 * Δ * B ^ 2 / (3 * ε ^ 2)) * B) = 2 * Δ * B / (3 * ε) := by
            dsimp only [η]; field_simp [ne_of_gt hB, ne_of_gt hε0]; ring
          linarith
        exact le_trans (mul_le_mul_of_nonneg_left hsum_le (le_of_lt hη0)) hprod_le
      have hZ_bdd : ∀ ω, Real.exp (-(4 * Δ * B / (3 * ε))) ≤ expTiltDensity P (Wseq k) ω ∧
          expTiltDensity P (Wseq k) ω ≤ Real.exp (4 * Δ * B / (3 * ε)) := by
        set M : ℝ := 2 * Δ * B / (3 * ε)
        have hZ_lo : Real.exp (-M) ≤ expTiltZ P (Wseq k) := by
          unfold expTiltZ
          rw [← P.expect_const (Real.exp (-M))]
          refine P.expect_mono fun ω => Real.exp_le_exp.mpr ?_
          linarith [(abs_le.mp (hW_bdd ω)).2]
        have hZ_hi : expTiltZ P (Wseq k) ≤ Real.exp M := by
          unfold expTiltZ
          rw [← P.expect_const (Real.exp M)]
          refine P.expect_mono fun ω => Real.exp_le_exp.mpr ?_
          linarith [(abs_le.mp (hW_bdd ω)).1]
        intro ω
        unfold expTiltDensity
        constructor
        · have h1 : Real.exp (-M) ≤ Real.exp (-Wseq k ω) :=
            Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hW_bdd ω)).2])
          have h2 : Real.exp (-M) / Real.exp M ≤ Real.exp (-Wseq k ω) / expTiltZ P (Wseq k) :=
            div_le_div₀ (le_of_lt (Real.exp_pos _)) h1 (expTiltZ_pos P (Wseq k)) hZ_hi
          have h3 : Real.exp (-M) / Real.exp M = Real.exp (-(4 * Δ * B / (3 * ε))) := by
            rw [← Real.exp_sub]; congr 1; dsimp only [M]; ring
          linarith
        · have h1 : Real.exp (-Wseq k ω) ≤ Real.exp M :=
            Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hW_bdd ω)).1])
          have h2 : Real.exp (-Wseq k ω) / expTiltZ P (Wseq k) ≤ Real.exp M / Real.exp (-M) :=
            div_le_div₀ (le_of_lt (Real.exp_pos _)) h1 (Real.exp_pos _) hZ_lo
          have h3 : Real.exp M / Real.exp (-M) = Real.exp (4 * Δ * B / (3 * ε)) := by
            rw [← Real.exp_sub]; congr 1; dsimp only [M]; ring
          linarith
      refine ⟨k, hk_lt, hSeq, sSeq, hh_mem, hs_sign, ?_, ?_, ?_⟩
      · simpa [hW_eq] using hKL
      · simpa [hW_eq] using hZ_bdd
      · simpa [hW_eq] using hpass
  · -- Never halted in `K` rounds -> every step drops `logPart` by strictly more than `ε^2 / (4 B^2)`!
    right
    have hstep_drop : ∀ k : ℕ, k < K →
        logPart P (Wseq (k + 1)) - logPart P (Wseq k) < -(ε ^ 2 / (4 * B ^ 2)) := by
      intro k hk
      have hnot_pass : ∃ H ∈ Hset, ε < |(expTiltProb P (Wseq k)).expect (stratWealth X H)| := by
        by_contra hno
        push Not at hno
        exact hhalt ⟨k, hk, Or.inr hno⟩
      have hviol := hpick_viol (Wseq k) hnot_pass
      have hg_bdd : ∀ ω, |(pickStep (Wseq k)).2 * stratWealth X (pickStep (Wseq k)).1 ω| ≤ B := by
        intro ω
        rw [abs_mul]
        have hs1 : |(pickStep (Wseq k)).2| = 1 := by
          rcases hpick_sign (Wseq k) with h | h <;> simp [h]
        rw [hs1, one_mul]
        exact hH_bdd _ (hpick_mem (Wseq k)) ω
      have hdrop := logPart_step_drop P (Wseq k)
        (fun ω => (pickStep (Wseq k)).2 * stratWealth X (pickStep (Wseq k)).1 ω)
        hB hη0 hηB hg_bdd
      have hη_calc : -η * ε + η ^ 2 * B ^ 2 = -(ε ^ 2 / (4 * B ^ 2)) := by
        dsimp only [η]; field_simp [ne_of_gt hB]; ring
      have hmul_lt : -η * (expTiltProb P (Wseq k)).expect
            (fun ω => (pickStep (Wseq k)).2 * stratWealth X (pickStep (Wseq k)).1 ω) < -η * ε := by
        nlinarith
      have hW_eq' : Wseq (k + 1) = fun ω => Wseq k ω +
          η * ((pickStep (Wseq k)).2 * stratWealth X (pickStep (Wseq k)).1 ω) := funext (hWseq_succ k)
      rw [hW_eq']
      linarith
    have hlogK : logPart P (Wseq K) < -(K : ℝ) * (ε ^ 2 / (4 * B ^ 2)) := by
      have hind : ∀ m : ℕ, m ≤ K → 1 ≤ m → logPart P (Wseq m) < -(m : ℝ) * (ε ^ 2 / (4 * B ^ 2)) := by
        intro m
        induction m with
        | zero => intro _ h0; omega
        | succ m ih =>
          intro hmK _
          have hdrop := hstep_drop m (Nat.lt_of_succ_le hmK)
          cases m with
          | zero =>
            have h0 : logPart P (Wseq 0) = 0 := by
              unfold logPart expTiltZ
              have : (fun ω : Ω => Real.exp (-Wseq 0 ω)) = fun _ => (1 : ℝ) := by
                funext ω; simp [hWseq_zero]
              rw [this, P.expect_const, Real.log_one]
            push_cast; linarith
          | succ m' =>
            have hprev := ih (Nat.le_of_succ_le hmK) (Nat.succ_pos _)
            push_cast at hprev ⊢
            linarith
      have hK_ge1 : 1 ≤ K := by
        by_contra h0
        have hK0 : K = 0 := by omega
        rw [hK0] at hK_real; push_cast at hK_real; linarith
      exact hind K (le_refl K) hK_ge1
    have hbound : -(K : ℝ) * (ε ^ 2 / (4 * B ^ 2)) ≤ -Δ / 3 := by
      have hmul := mul_le_mul_of_nonneg_right hK_real (by positivity : 0 ≤ ε ^ 2 / (4 * B ^ 2))
      have heq : 4 * Δ * B ^ 2 / (3 * ε ^ 2) * (ε ^ 2 / (4 * B ^ 2)) = Δ / 3 := by
        field_simp [ne_of_gt hB, ne_of_gt hε0]
      linarith
    have hlogK_lt : logPart P (Wseq K) < -Δ / 3 := lt_of_lt_of_le hlogK hbound
    let hSeq : Fin K → Fin n → Ω → ℝ := fun j => (pickStep (Wseq j.val)).1
    let sSeq : Fin K → ℝ := fun j => (pickStep (Wseq j.val)).2
    refine ⟨K, le_refl K, hSeq, sSeq, fun j => hpick_mem (Wseq j.val),
      fun j => hpick_sign (Wseq j.val), ?_, ?_⟩
    · exact isMeasurable_linComb F η sSeq hSeq (fun j => hH_pred _ (hpick_mem (Wseq j.val)))
    · have hwealth : stratWealth X (fun t ω => η * ∑ j : Fin K, sSeq j * hSeq j t ω) = Wseq K := by
        funext ω; rw [stratWealth_linComb, hWseq_repr K ω]
      rw [hwealth]
      have hlt := Real.exp_lt_exp.mpr hlogK_lt
      rwa [logPart, Real.exp_log (expTiltZ_pos P (Wseq K))] at hlt

/-- **Peak A — Theorem P5.1(3) (Exact Gibbs Soundness Converse)**:
Whenever a `k`-sparse strategy `H* = η ∑_{j < k} s_j h_j` (`h_j ∈ Hset`, `s_j ∈ {-1, 1}`)
achieves CARA exponential-utility arbitrage `E_P[exp(-W_{H*})] < exp(-Δ / 3)`, NO probability
density `Z` (`Q := Z dP`) can simultaneously satisfy `KL(Q ‖ P) ≤ Δ₁` and
`∀ H ∈ Hset, |E_Q[W_H]| ≤ ε₁` whenever `Δ₁ + k · η · ε₁ ≤ Δ / 3`. -/
theorem entropic_practical_ftap_soundness (P : FiniteProbSpace Ω)
    (X : Fin (n + 1) → Ω → ℝ) (Hset : Set (Fin n → Ω → ℝ))
    {k : ℕ} {η Δ Δ₁ ε₁ : ℝ} (hη0 : 0 ≤ η)
    (hSeq : Fin k → Fin n → Ω → ℝ) (sSeq : Fin k → ℝ)
    (hh_mem : ∀ j : Fin k, hSeq j ∈ Hset)
    (hs_sign : ∀ j : Fin k, sSeq j = 1 ∨ sSeq j = -1)
    (harb : P.expect (fun ω => Real.exp
      (-stratWealth X (fun t ω' => η * ∑ j : Fin k, sSeq j * hSeq j t ω') ω)) < Real.exp (-Δ / 3))
    (Z : Ω → ℝ) (hZ_nn : ∀ ω, 0 ≤ Z ω) (hZ_one : P.expect Z = 1)
    (hbudget : Δ₁ + (k : ℝ) * η * ε₁ ≤ Δ / 3) :
    ¬ (klDiv P Z ≤ Δ₁ ∧
       ∀ H ∈ Hset, |(densityProb P Z hZ_nn hZ_one).expect (stratWealth X H)| ≤ ε₁) := by
  rintro ⟨hKL, hPEMM⟩
  set W : Ω → ℝ := stratWealth X (fun t ω' => η * ∑ j : Fin k, sSeq j * hSeq j t ω')
  have hlog_lt : logPart P W < -Δ / 3 := by
    unfold logPart expTiltZ
    have hlt := Real.log_lt_log (expTiltZ_pos P W) harb
    rwa [Real.log_exp] at hlt
  have hgibbs := gibbs_variational_inequality P W Z hZ_nn hZ_one
  have hQW : (densityProb P Z hZ_nn hZ_one).expect W ≤ (k : ℝ) * η * ε₁ := by
    have hW_eq : W = fun ω => η * ∑ j : Fin k, sSeq j * stratWealth X (hSeq j) ω :=
      funext fun ω => stratWealth_linComb X η sSeq hSeq ω
    rw [hW_eq, (densityProb P Z hZ_nn hZ_one).expect_const_mul,
      (densityProb P Z hZ_nn hZ_one).expect_sum Finset.univ _]
    have hsum_le : ∑ j : Fin k, (densityProb P Z hZ_nn hZ_one).expect
        (fun ω => sSeq j * stratWealth X (hSeq j) ω) ≤ (k : ℝ) * ε₁ := by
      calc
        ∑ j : Fin k, (densityProb P Z hZ_nn hZ_one).expect
            (fun ω => sSeq j * stratWealth X (hSeq j) ω)
            ≤ ∑ _j : Fin k, ε₁ := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [(densityProb P Z hZ_nn hZ_one).expect_const_mul]
              have h1 := hPEMM (hSeq j) (hh_mem j)
              rcases hs_sign j with hs | hs
              · rw [hs, one_mul]; exact (abs_le.mp h1).2
              · rw [hs, neg_one_mul]; linarith [(abs_le.mp h1).1]
        _ = (k : ℝ) * ε₁ := by simp
    have hmul := mul_le_mul_of_nonneg_left hsum_le hη0
    linarith
  linarith

end EntropicPracticalFTAP

/-! ## Section 3: Constructive `κ`-Good-Deal Practical FTAP (Theorem P5.2) -/

section GoodDealPracticalFTAP

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- Pointwise box projection `Π_{[1, κ]}(z) = max(1, min(κ, z))`. -/
def boxProj (κ z : ℝ) : ℝ := max 1 (min κ z)

lemma boxProj_mem {κ : ℝ} (hκ : 1 ≤ κ) (z : ℝ) :
    1 ≤ boxProj κ z ∧ boxProj κ z ≤ κ := by
  unfold boxProj
  exact ⟨le_max_left _ _, max_le hκ (min_le_left _ _)⟩

/-- Non-expansiveness of box projection `Π_{[1, κ]}` toward any `y ∈ [1, κ]`. -/
lemma boxProj_nonexpansive {κ x y : ℝ} (hκ : 1 ≤ κ) (hy1 : 1 ≤ y) (hyκ : y ≤ κ) :
    (boxProj κ x - y) ^ 2 ≤ (x - y) ^ 2 := by
  unfold boxProj
  by_cases h1 : x ≤ 1
  · have hmin : min κ x = x := min_eq_right (le_trans h1 hκ)
    rw [hmin, max_eq_left h1]
    nlinarith
  · push Not at h1
    by_cases h2 : κ ≤ x
    · have hmin : min κ x = κ := min_eq_left h2
      rw [hmin, max_eq_right hκ]
      nlinarith
    · push Not at h2
      have hmin : min κ x = x := min_eq_right (le_of_lt h2)
      rw [hmin, max_eq_right (le_of_lt h1)]

/-- **Peak A — Theorem P5.2(1)&(2) (Constructive `κ`-Good-Deal Practical FTAP)**:
On ANY finite filtered probability space `(Ω, F, P)`, for ANY nonempty class `Hset` of
predictable strategies with `|W_H| ≤ B` (`B > 0`), `κ > 1`, `ε > 0`, setting
`η := ε / (2 B^2)` and `K := Nat.ceil (4 (κ - 1)^2 B^2 / ε^2)`, box-projected boosting
onto `[1, κ]` constructively (without Hahn–Banach or compactness) yields EITHER:
1. An explicit Bernardo–Ledoit `κ`-ratio `(Hset, ε)`-PEMM `Z ∈ K_BL(κ)` (with `1/κ ≤ Z ≤ κ`), OR
2. An explicit `K`-sparse uniform-average predictable strategy `H* = (1/K) ∑_{k < K} s_k h_k`
   (`|W_{H*}| ≤ B`) achieving Bernardo–Ledoit good-deal arbitrage:
   `E_P[(W_{H*})_+] - κ E_P[(W_{H*})_-] > ε / 2`. -/
theorem good_deal_practical_ftap_dichotomy (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ)
    (Hset : Set (Fin n → Ω → ℝ)) (hH_ne : Hset.Nonempty)
    (hH_pred : ∀ H ∈ Hset, ∀ t : Fin n, F.IsMeasurable t.castSucc (H t))
    {B κ ε : ℝ} (hB : 0 < B) (hκ : 1 < κ) (hε0 : 0 < ε)
    (hH_bdd : ∀ H ∈ Hset, ∀ ω, |stratWealth X H ω| ≤ B) :
    let K : ℕ := Nat.ceil (4 * (κ - 1) ^ 2 * B ^ 2 / ε ^ 2)
    (∃ (Z : Ω → ℝ) (hZ_nn : ∀ ω, 0 ≤ Z ω) (hZ_one : P.expect Z = 1),
      IsBLRatio κ Z ∧
      (∀ ω, 1 / κ ≤ Z ω ∧ Z ω ≤ κ) ∧
      (∀ H ∈ Hset, |(densityProb P Z hZ_nn hZ_one).expect (stratWealth X H)| ≤ ε))
    ∨
    (∃ (hSeq : Fin K → Fin n → Ω → ℝ) (sSeq : Fin K → ℝ),
      (∀ k : Fin K, hSeq k ∈ Hset) ∧
      (∀ k : Fin K, sSeq k = 1 ∨ sSeq k = -1) ∧
      let Hstar : Fin n → Ω → ℝ :=
        fun t ω => ((1 : ℝ) / (K : ℝ)) * ∑ k : Fin K, sSeq k * hSeq k t ω
      (∀ t : Fin n, F.IsMeasurable t.castSucc (Hstar t)) ∧
      (∀ ω, |stratWealth X Hstar ω| ≤ B) ∧
      ε / 2 < P.expect (fun ω => max (stratWealth X Hstar ω) 0) -
              κ * P.expect (fun ω => max (-stratWealth X Hstar ω) 0)) := by
  intro K
  rcases hH_ne with ⟨H₀, hH₀⟩
  set η : ℝ := ε / (2 * B ^ 2)
  have hη0 : 0 < η := by dsimp only [η]; positivity
  have hK_real : 4 * (κ - 1) ^ 2 * B ^ 2 / ε ^ 2 ≤ (K : ℝ) := Nat.le_ceil _
  have hK_pos_real : (0 : ℝ) < (K : ℝ) := by
    have hpos : 0 < 4 * (κ - 1) ^ 2 * B ^ 2 / ε ^ 2 := by
      have hκ1 : 0 < κ - 1 := by linarith
      positivity
    exact lt_of_lt_of_le hpos hK_real
  -- Normalize any unnormalized `Ztilde : Ω → ℝ` with `1 ≤ Ztilde ≤ κ`
  let normDens : (Ω → ℝ) → Ω → ℝ := fun Zt ω => Zt ω / P.expect Zt
  have hnorm_props : ∀ Zt : Ω → ℝ, (∀ ω, 1 ≤ Zt ω ∧ Zt ω ≤ κ) →
      (1 ≤ P.expect Zt ∧ P.expect Zt ≤ κ) ∧
      (∀ ω, 0 ≤ normDens Zt ω) ∧
      P.expect (normDens Zt) = 1 ∧
      IsBLRatio κ (normDens Zt) := by
    intro Zt hZt
    have hE_lo : 1 ≤ P.expect Zt := by
      rw [← P.expect_const (1 : ℝ)]
      exact P.expect_mono fun ω => (hZt ω).1
    have hE_hi : P.expect Zt ≤ κ := by
      rw [← P.expect_const κ]
      exact P.expect_mono fun ω => (hZt ω).2
    have hE_pos : 0 < P.expect Zt := lt_of_lt_of_le zero_lt_one hE_lo
    have hnn : ∀ ω, 0 ≤ normDens Zt ω := fun ω =>
      div_nonneg (le_trans zero_le_one (hZt ω).1) (le_of_lt hE_pos)
    have hone : P.expect (normDens Zt) = 1 := by
      have hrew : P.expect (normDens Zt) = P.expect Zt / P.expect Zt := by
        unfold normDens FiniteProbSpace.expect
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun ω _ => by ring
      rw [hrew]; exact div_self (ne_of_gt hE_pos)
    have hBL : IsBLRatio κ (normDens Zt) := by
      refine ⟨1 / P.expect Zt, div_pos one_pos hE_pos, fun ω => ?_⟩
      unfold normDens
      constructor
      · exact div_le_div_of_nonneg_right (hZt ω).1 (le_of_lt hE_pos)
      · rw [mul_one_div]
        exact div_le_div_of_nonneg_right (hZt ω).2 (le_of_lt hE_pos)
    exact ⟨⟨hE_lo, hE_hi⟩, hnn, hone, hBL⟩
  -- Oracle step choosing a violating `(h, s) ∈ Hset × {-1, 1}` on `Zt`
  let pickStep : (Ω → ℝ) → (Fin n → Ω → ℝ) × ℝ := fun Zt =>
    if h : ∃ H ∈ Hset, ε < |P.expect (fun ω => normDens Zt ω * stratWealth X H ω)| then
      let H := Classical.choose h
      let s : ℝ := if 0 ≤ P.expect (fun ω => normDens Zt ω * stratWealth X H ω) then 1 else -1
      (H, s)
    else (H₀, 1)
  have hpick_mem : ∀ Zt, (pickStep Zt).1 ∈ Hset := by
    intro Zt; dsimp only [pickStep]
    by_cases h : ∃ H ∈ Hset, ε < |P.expect (fun ω => normDens Zt ω * stratWealth X H ω)|
    · simp only [h, ↓reduceDIte]; exact (Classical.choose_spec h).1
    · simp only [h, ↓reduceDIte]; exact hH₀
  have hpick_sign : ∀ Zt, (pickStep Zt).2 = 1 ∨ (pickStep Zt).2 = -1 := by
    intro Zt; dsimp only [pickStep]; split_ifs <;> simp
  have hpick_viol : ∀ Zt,
      (∃ H ∈ Hset, ε < |P.expect (fun ω => normDens Zt ω * stratWealth X H ω)|) →
      ε < P.expect (fun ω => normDens Zt ω *
        ((pickStep Zt).2 * stratWealth X (pickStep Zt).1 ω)) := by
    intro Zt h
    dsimp only [pickStep]
    simp only [h, ↓reduceDIte]
    have hspec := (Classical.choose_spec h).2
    have hpull : P.expect (fun ω => normDens Zt ω *
          ((if 0 ≤ P.expect (fun ω' => normDens Zt ω' * stratWealth X (Classical.choose h) ω')
            then (1 : ℝ) else -1) * stratWealth X (Classical.choose h) ω)) =
        (if 0 ≤ P.expect (fun ω' => normDens Zt ω' * stratWealth X (Classical.choose h) ω')
          then (1 : ℝ) else -1) *
          P.expect (fun ω => normDens Zt ω * stratWealth X (Classical.choose h) ω) := by
      rw [← P.expect_const_mul]; congr 1; funext ω; ring
    rw [hpull]
    by_cases hnn : 0 ≤ P.expect (fun ω => normDens Zt ω * stratWealth X (Classical.choose h) ω)
    · simp only [hnn, ↓reduceIte, one_mul]
      rwa [abs_of_nonneg hnn] at hspec
    · simp only [hnn, ↓reduceIte, neg_one_mul]
      rwa [abs_of_neg (lt_of_not_ge hnn)] at hspec
  -- Box-projected boosting sequence `Zseq k`
  let Zseq : ℕ → Ω → ℝ := Nat.rec (fun _ => 1) fun _ Zprev ω =>
    boxProj κ (Zprev ω - η * ((pickStep Zprev).2 * stratWealth X (pickStep Zprev).1 ω))
  have hZseq_mem : ∀ (k : ℕ) (ω : Ω), 1 ≤ Zseq k ω ∧ Zseq k ω ≤ κ := by
    intro k
    induction k with
    | zero => intro ω; exact ⟨le_refl 1, le_of_lt hκ⟩
    | succ k _ => intro ω; exact boxProj_mem (le_of_lt hκ) _
  -- Check if any round `k < K` passes the audit
  by_cases hpass : ∃ k : Fin K, ∀ H ∈ Hset,
      |P.expect (fun ω => normDens (Zseq k.val) ω * stratWealth X H ω)| ≤ ε
  · -- Outcome (1): Explicit `κ`-equivalent `(Hset, ε)`-PEMM
    left
    rcases hpass with ⟨k, hk⟩
    have hprops := hnorm_props (Zseq k.val) (hZseq_mem k.val)
    refine ⟨normDens (Zseq k.val), hprops.2.1, hprops.2.2.1, hprops.2.2.2,
      isBLRatio_bounds P hκ hprops.2.2.1 hprops.2.2.2, ?_⟩
    intro H hH
    rw [densityProb_expect]
    exact hk H hH
  · -- Outcome (2): Explicit `K`-sparse uniform-average Bernardo–Ledoit good-deal arbitrage
    right
    let hSeq : Fin K → Fin n → Ω → ℝ := fun k => (pickStep (Zseq k.val)).1
    let sSeq : Fin K → ℝ := fun k => (pickStep (Zseq k.val)).2
    let Hstar : Fin n → Ω → ℝ :=
      fun t ω => ((1 : ℝ) / (K : ℝ)) * ∑ k : Fin K, sSeq k * hSeq k t ω
    have hWstar_eq : ∀ ω, stratWealth X Hstar ω =
        ((1 : ℝ) / (K : ℝ)) * ∑ k : Fin K, sSeq k * stratWealth X (hSeq k) ω :=
      fun ω => stratWealth_linComb X ((1 : ℝ) / (K : ℝ)) sSeq hSeq ω
    have hWstar_bdd : ∀ ω, |stratWealth X Hstar ω| ≤ B := by
      intro ω
      rw [hWstar_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (K : ℝ))]
      have hsum_le : |∑ k : Fin K, sSeq k * stratWealth X (hSeq k) ω| ≤ (K : ℝ) * B := by
        calc
          |∑ k : Fin K, sSeq k * stratWealth X (hSeq k) ω|
              ≤ ∑ k : Fin K, |sSeq k * stratWealth X (hSeq k) ω| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k : Fin K, B := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [abs_mul]
              have hs1 : |sSeq k| = 1 := by
                rcases hpick_sign (Zseq k.val) with h | h
                · rw [show sSeq k = 1 from h]; norm_num
                · rw [show sSeq k = -1 from h]; norm_num
              rw [hs1, one_mul]
              exact hH_bdd _ (hpick_mem (Zseq k.val)) ω
          _ = (K : ℝ) * B := by simp
      calc
        1 / (K : ℝ) * |∑ k : Fin K, sSeq k * stratWealth X (hSeq k) ω|
            ≤ 1 / (K : ℝ) * ((K : ℝ) * B) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = B := by field_simp [ne_of_gt hK_pos_real]
    -- Choose adversarial comparator `Zstar ω := if 0 ≤ W_{H*}(ω) then 1 else κ ∈ [1, κ]`
    let Zstar : Ω → ℝ := fun ω => if 0 ≤ stratWealth X Hstar ω then 1 else κ
    have hZstar_mem : ∀ ω, 1 ≤ Zstar ω ∧ Zstar ω ≤ κ := by
      intro ω; dsimp only [Zstar]; split_ifs
      · exact ⟨le_refl 1, le_of_lt hκ⟩
      · exact ⟨le_of_lt hκ, le_refl κ⟩
    -- At every round `k < K`, `E_P[Z_k * g_k] > ε`
    have hround_viol : ∀ k : Fin K,
        ε < P.expect (fun ω => Zseq k.val ω * (sSeq k * stratWealth X (hSeq k) ω)) := by
      intro k
      have hex : ∃ H ∈ Hset, ε < |P.expect (fun ω => normDens (Zseq k.val) ω * stratWealth X H ω)| := by
        by_contra hno
        push Not at hno
        exact hpass ⟨k, hno⟩
      have hviol := hpick_viol (Zseq k.val) hex
      have hE_lo : 1 ≤ P.expect (Zseq k.val) := (hnorm_props (Zseq k.val) (hZseq_mem k.val)).1.1
      have hE_pos : 0 < P.expect (Zseq k.val) := lt_of_lt_of_le zero_lt_one hE_lo
      have hscale : P.expect (fun ω => Zseq k.val ω * (sSeq k * stratWealth X (hSeq k) ω)) =
          P.expect (Zseq k.val) *
            P.expect (fun ω => normDens (Zseq k.val) ω * (sSeq k * stratWealth X (hSeq k) ω)) := by
        rw [← P.expect_const_mul]
        congr 1; funext ω; unfold normDens
        field_simp [ne_of_gt hE_pos]
      rw [hscale]
      have hmul : 1 * ε < P.expect (Zseq k.val) *
          P.expect (fun ω => normDens (Zseq k.val) ω * (sSeq k * stratWealth X (hSeq k) ω)) :=
        mul_lt_mul' hE_lo hviol (le_of_lt hε0) hE_pos
      linarith
    -- Non-expansiveness step for every `k : Fin K`
    have hstep_ne : ∀ k : Fin K,
        2 * η * P.expect (fun ω => (Zseq k.val ω - Zstar ω) * (sSeq k * stratWealth X (hSeq k) ω)) ≤
          P.expect (fun ω => (Zseq k.val ω - Zstar ω) ^ 2) -
          P.expect (fun ω => (Zseq (k.val + 1) ω - Zstar ω) ^ 2) + η ^ 2 * B ^ 2 := by
      intro k
      have hpt : ∀ ω, (Zseq (k.val + 1) ω - Zstar ω) ^ 2 ≤
          (Zseq k.val ω - Zstar ω) ^ 2 -
          2 * η * ((Zseq k.val ω - Zstar ω) * (sSeq k * stratWealth X (hSeq k) ω)) +
          η ^ 2 * B ^ 2 := by
        intro ω
        have hproj := boxProj_nonexpansive (le_of_lt hκ) (hZstar_mem ω).1 (hZstar_mem ω).2
          (x := Zseq k.val ω - η * (sSeq k * stratWealth X (hSeq k) ω))
        have hexp : (Zseq k.val ω - η * (sSeq k * stratWealth X (hSeq k) ω) - Zstar ω) ^ 2 =
            (Zseq k.val ω - Zstar ω) ^ 2 -
            2 * η * ((Zseq k.val ω - Zstar ω) * (sSeq k * stratWealth X (hSeq k) ω)) +
            η ^ 2 * (sSeq k * stratWealth X (hSeq k) ω) ^ 2 := by ring
        have hgsq : (sSeq k * stratWealth X (hSeq k) ω) ^ 2 ≤ B ^ 2 := by
          have habs : |sSeq k * stratWealth X (hSeq k) ω| ≤ B := by
            rw [abs_mul]
            have hs1 : |sSeq k| = 1 := by
              rcases hpick_sign (Zseq k.val) with h | h
              · rw [show sSeq k = 1 from h]; norm_num
              · rw [show sSeq k = -1 from h]; norm_num
            rw [hs1, one_mul]
            exact hH_bdd _ (hpick_mem (Zseq k.val)) ω
          have ⟨hlo, hhi⟩ := abs_le.mp habs
          nlinarith
        have hηsq : η ^ 2 * (sSeq k * stratWealth X (hSeq k) ω) ^ 2 ≤ η ^ 2 * B ^ 2 :=
          mul_le_mul_of_nonneg_left hgsq (sq_nonneg η)
        change (boxProj κ (Zseq k.val ω - η * (sSeq k * stratWealth X (hSeq k) ω)) - Zstar ω) ^ 2 ≤ _
        linarith
      have hex := P.expect_mono hpt
      rw [P.expect_add, P.expect_sub, P.expect_const_mul, P.expect_const] at hex
      linarith
    -- Telescope over `k : Fin K`
    have hsum_step :
        2 * η * ∑ k : Fin K, P.expect
            (fun ω => (Zseq k.val ω - Zstar ω) * (sSeq k * stratWealth X (hSeq k) ω)) ≤
          (κ - 1) ^ 2 + (K : ℝ) * (η ^ 2 * B ^ 2) := by
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun k _ => hstep_ne k
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hsum
      have htele := fin_telescoping
        (fun s : Fin (K + 1) => P.expect (fun ω => (Zseq s.val ω - Zstar ω) ^ 2)) (Fin.last K)
      have hall : ∀ k : Fin K, k.castSucc < Fin.last K := fun k => by change k.val < K; exact k.isLt
      have htele' :
          ∑ k : Fin K, (P.expect (fun ω => (Zseq k.val ω - Zstar ω) ^ 2) -
                        P.expect (fun ω => (Zseq (k.val + 1) ω - Zstar ω) ^ 2)) =
            P.expect (fun ω => (Zseq 0 ω - Zstar ω) ^ 2) -
            P.expect (fun ω => (Zseq K ω - Zstar ω) ^ 2) := by
        have h1 : ∑ k : Fin K, (P.expect (fun ω => (Zseq (k.val + 1) ω - Zstar ω) ^ 2) -
                      P.expect (fun ω => (Zseq k.val ω - Zstar ω) ^ 2)) =
            P.expect (fun ω => (Zseq K ω - Zstar ω) ^ 2) -
            P.expect (fun ω => (Zseq 0 ω - Zstar ω) ^ 2) := by
          simpa [hall] using htele.symm
        have h2 : ∑ k : Fin K, (P.expect (fun ω => (Zseq k.val ω - Zstar ω) ^ 2) -
                      P.expect (fun ω => (Zseq (k.val + 1) ω - Zstar ω) ^ 2)) =
            -(∑ k : Fin K, (P.expect (fun ω => (Zseq (k.val + 1) ω - Zstar ω) ^ 2) -
                            P.expect (fun ω => (Zseq k.val ω - Zstar ω) ^ 2))) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [h2, h1]; ring
      rw [htele'] at hsum
      have h0_le : P.expect (fun ω => (Zseq 0 ω - Zstar ω) ^ 2) ≤ (κ - 1) ^ 2 := by
        rw [← P.expect_const ((κ - 1) ^ 2)]
        refine P.expect_mono fun ω => ?_
        change (1 - Zstar ω) ^ 2 ≤ (κ - 1) ^ 2
        have ⟨h1, h2⟩ := hZstar_mem ω
        nlinarith
      have hK_nn : 0 ≤ P.expect (fun ω => (Zseq K ω - Zstar ω) ^ 2) :=
        P.expect_nonneg fun ω => sq_nonneg _
      linarith
    -- Combine regret bound with `∑_k E[Z_k g_k] > K ε`
    have hreg : ((1 : ℝ) / (K : ℝ)) * ∑ k : Fin K, P.expect
        (fun ω => (Zseq k.val ω - Zstar ω) * (sSeq k * stratWealth X (hSeq k) ω)) ≤ ε / 2 := by
      have hden : 0 < 2 * η * (K : ℝ) := by positivity
      have hdiv := (div_le_div_iff_of_pos_right hden).mpr hsum_step
      have hlhs : (2 * η * ∑ k : Fin K, P.expect
          (fun ω => (Zseq k.val ω - Zstar ω) * (sSeq k * stratWealth X (hSeq k) ω))) /
          (2 * η * (K : ℝ)) =
          ((1 : ℝ) / (K : ℝ)) * ∑ k : Fin K, P.expect
            (fun ω => (Zseq k.val ω - Zstar ω) * (sSeq k * stratWealth X (hSeq k) ω)) := by
        field_simp [ne_of_gt hη0, ne_of_gt hK_pos_real]
      have hrhs : ((κ - 1) ^ 2 + (K : ℝ) * (η ^ 2 * B ^ 2)) / (2 * η * (K : ℝ)) =
          (κ - 1) ^ 2 / (2 * η * (K : ℝ)) + η * B ^ 2 / 2 := by
        field_simp [ne_of_gt hη0, ne_of_gt hK_pos_real]
      have hterm2 : η * B ^ 2 / 2 = ε / 4 := by
        dsimp only [η]; field_simp [ne_of_gt hB]; ring
      have hterm1 : (κ - 1) ^ 2 / (2 * η * (K : ℝ)) ≤ ε / 4 := by
        rw [div_le_iff₀ hden]
        have hmul := mul_le_mul_of_nonneg_left hK_real (by positivity : 0 ≤ (ε / 4) * (2 * η))
        have heq : (ε / 4) * (2 * η) * (4 * (κ - 1) ^ 2 * B ^ 2 / ε ^ 2) = (κ - 1) ^ 2 := by
          dsimp only [η]; field_simp [ne_of_gt hB, ne_of_gt hε0]
        linarith
      linarith
    have havg_viol : ε < ((1 : ℝ) / (K : ℝ)) * ∑ k : Fin K, P.expect
        (fun ω => Zseq k.val ω * (sSeq k * stratWealth X (hSeq k) ω)) := by
      have hsum_gt : (K : ℝ) * ε < ∑ k : Fin K, P.expect
          (fun ω => Zseq k.val ω * (sSeq k * stratWealth X (hSeq k) ω)) := by
        have hK_ne : (Finset.univ : Finset (Fin K)).Nonempty := by
          have : 0 < K := by exact_mod_cast hK_pos_real
          exact ⟨⟨0, this⟩, Finset.mem_univ _⟩
        have hlt := Finset.sum_lt_sum_of_nonempty hK_ne fun k _ => hround_viol k
        simpa using hlt
      have hmul := mul_lt_mul_of_pos_left hsum_gt (by positivity : (0 : ℝ) < 1 / (K : ℝ))
      have heq : 1 / (K : ℝ) * ((K : ℝ) * ε) = ε := by field_simp [ne_of_gt hK_pos_real]
      linarith
    have hZstar_W : P.expect (fun ω => Zstar ω * stratWealth X Hstar ω) =
        ((1 : ℝ) / (K : ℝ)) * ∑ k : Fin K, P.expect
          (fun ω => Zseq k.val ω * (sSeq k * stratWealth X (hSeq k) ω)) -
        ((1 : ℝ) / (K : ℝ)) * ∑ k : Fin K, P.expect
          (fun ω => (Zseq k.val ω - Zstar ω) * (sSeq k * stratWealth X (hSeq k) ω)) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      have hdiff : ∀ k : Fin K,
          P.expect (fun ω => Zseq k.val ω * (sSeq k * stratWealth X (hSeq k) ω)) -
          P.expect (fun ω => (Zseq k.val ω - Zstar ω) * (sSeq k * stratWealth X (hSeq k) ω)) =
          P.expect (fun ω => Zstar ω * (sSeq k * stratWealth X (hSeq k) ω)) := by
        intro k; rw [← P.expect_sub]; congr 1; funext ω; ring
      simp_rw [hdiff]
      rw [← P.expect_sum Finset.univ _, ← P.expect_const_mul]
      congr 1; funext ω
      rw [hWstar_eq ω, ← mul_assoc, mul_comm (Zstar ω), mul_assoc, Finset.mul_sum]
    have hgain_loss : P.expect (fun ω => Zstar ω * stratWealth X Hstar ω) =
        P.expect (fun ω => max (stratWealth X Hstar ω) 0) -
        κ * P.expect (fun ω => max (-stratWealth X Hstar ω) 0) := by
      rw [← P.expect_const_mul, ← P.expect_sub]
      congr 1; funext ω; dsimp only [Zstar]
      by_cases hnn : 0 ≤ stratWealth X Hstar ω
      · simp only [hnn, ↓reduceIte, one_mul]
        rw [max_eq_left hnn, max_eq_right (by linarith)]; ring
      · simp only [hnn, ↓reduceIte]
        have hlt : stratWealth X Hstar ω < 0 := lt_of_not_ge hnn
        rw [max_eq_right (le_of_lt hlt), max_eq_left (by linarith)]; ring
    refine ⟨hSeq, sSeq, fun k => hpick_mem (Zseq k.val), fun k => hpick_sign (Zseq k.val),
      isMeasurable_linComb F ((1 : ℝ) / (K : ℝ)) sSeq hSeq
        (fun k => hH_pred _ (hpick_mem (Zseq k.val))),
      hWstar_bdd, ?_⟩
    linarith

/-- **Peak A — Theorem P5.2(3) (Exact Good-Deal Soundness Converse)**:
Whenever a `K`-sparse uniform average `H* = (1/K) ∑_{k < K} s_k h_k` (`h_k ∈ Hset`, `s_k ∈ {-1, 1}`)
achieves `E_P[(W_{H*})_+] - κ E_P[(W_{H*})_-] > ε / 2`, then EVERY Bernardo–Ledoit `κ`-ratio
measure `Q ∈ K_BL(κ)` suffers `∃ H ∈ Hset, |E_Q[W_H]| > ε / (2 κ)`. -/
theorem good_deal_practical_ftap_soundness (P : FiniteProbSpace Ω)
    (X : Fin (n + 1) → Ω → ℝ) (Hset : Set (Fin n → Ω → ℝ))
    {K : ℕ} (hK : 1 ≤ K) {κ ε : ℝ} (hκ : 1 < κ)
    (hSeq : Fin K → Fin n → Ω → ℝ) (sSeq : Fin K → ℝ)
    (hh_mem : ∀ k : Fin K, hSeq k ∈ Hset)
    (hs_sign : ∀ k : Fin K, sSeq k = 1 ∨ sSeq k = -1)
    (harb : let Hstar : Fin n → Ω → ℝ :=
        fun t ω => ((1 : ℝ) / (K : ℝ)) * ∑ k : Fin K, sSeq k * hSeq k t ω
      ε / 2 < P.expect (fun ω => max (stratWealth X Hstar ω) 0) -
              κ * P.expect (fun ω => max (-stratWealth X Hstar ω) 0))
    (Z : Ω → ℝ) (hZ_nn : ∀ ω, 0 ≤ Z ω) (hZ_one : P.expect Z = 1) (hBL : IsBLRatio κ Z) :
    ∃ H ∈ Hset, ε / (2 * κ) < |(densityProb P Z hZ_nn hZ_one).expect (stratWealth X H)| := by
  by_cases hε : 0 ≤ ε
  swap
  · have h0 : Fin K := ⟨0, hK⟩
    refine ⟨hSeq h0, hh_mem h0, ?_⟩
    have hneg : ε / (2 * κ) < 0 := div_neg_of_neg_of_pos (lt_of_not_ge hε) (by linarith)
    exact lt_of_lt_of_le hneg (abs_nonneg _)
  let Hstar : Fin n → Ω → ℝ :=
    fun t ω => ((1 : ℝ) / (K : ℝ)) * ∑ k : Fin K, sSeq k * hSeq k t ω
  rcases hBL with ⟨lam, hlam_pos, hZ⟩
  have hκ_pos : 0 < κ := by linarith
  have hlam_ge : 1 / κ ≤ lam := by
    have h2 : P.expect Z ≤ P.expect (fun _ => κ * lam) := P.expect_mono fun ω => (hZ ω).2
    rw [P.expect_const, hZ_one] at h2
    rw [div_le_iff₀ hκ_pos]; linarith
  have hQHstar_gt : ε / (2 * κ) < (densityProb P Z hZ_nn hZ_one).expect (stratWealth X Hstar) := by
    rw [densityProb_expect]
    have hpt : ∀ ω, lam * (max (stratWealth X Hstar ω) 0 - κ * max (-stratWealth X Hstar ω) 0) ≤
        Z ω * stratWealth X Hstar ω := by
      intro ω
      by_cases hnn : 0 ≤ stratWealth X Hstar ω
      · rw [max_eq_left hnn, max_eq_right (by linarith), mul_zero, sub_zero]
        exact mul_le_mul_of_nonneg_right (hZ ω).1 hnn
      · have hlt : stratWealth X Hstar ω < 0 := lt_of_not_ge hnn
        rw [max_eq_right (le_of_lt hlt), max_eq_left (by linarith), zero_sub]
        have hneg : 0 ≤ -stratWealth X Hstar ω := by linarith
        have hmul := mul_le_mul_of_nonneg_right (hZ ω).2 hneg
        linarith
    have h1 := P.expect_mono hpt
    rw [P.expect_const_mul, P.expect_sub, P.expect_const_mul] at h1
    have hgl_gt : ε / 2 < P.expect (fun ω => max (stratWealth X Hstar ω) 0) -
        κ * P.expect (fun ω => max (-stratWealth X Hstar ω) 0) := harb
    have hmul_gt : lam * (ε / 2) <
        lam * (P.expect (fun ω => max (stratWealth X Hstar ω) 0) -
               κ * P.expect (fun ω => max (-stratWealth X Hstar ω) 0)) :=
      mul_lt_mul_of_pos_left hgl_gt hlam_pos
    have hinv_le : ε / (2 * κ) ≤ lam * (ε / 2) := by
      have heq : ε / (2 * κ) = (1 / κ) * (ε / 2) := by ring
      rw [heq]; exact mul_le_mul_of_nonneg_right hlam_ge (by linarith)
    linarith
  by_contra hall
  push Not at hall
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hQHstar_le : (densityProb P Z hZ_nn hZ_one).expect (stratWealth X Hstar) ≤ ε / (2 * κ) := by
    have hW_eq : stratWealth X Hstar =
        fun ω => ((1 : ℝ) / (K : ℝ)) * ∑ k : Fin K, sSeq k * stratWealth X (hSeq k) ω :=
      funext fun ω => stratWealth_linComb X ((1 : ℝ) / (K : ℝ)) sSeq hSeq ω
    rw [hW_eq, (densityProb P Z hZ_nn hZ_one).expect_const_mul,
      (densityProb P Z hZ_nn hZ_one).expect_sum Finset.univ _]
    have hsum_le : ∑ k : Fin K, (densityProb P Z hZ_nn hZ_one).expect
        (fun ω => sSeq k * stratWealth X (hSeq k) ω) ≤ (K : ℝ) * (ε / (2 * κ)) := by
      calc
        ∑ k : Fin K, (densityProb P Z hZ_nn hZ_one).expect
            (fun ω => sSeq k * stratWealth X (hSeq k) ω)
            ≤ ∑ _k : Fin K, (ε / (2 * κ)) := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [(densityProb P Z hZ_nn hZ_one).expect_const_mul]
              have hk := hall (hSeq k) (hh_mem k)
              rcases hs_sign k with hs | hs
              · rw [hs, one_mul]; exact (abs_le.mp hk).2
              · rw [hs, neg_one_mul]; linarith [(abs_le.mp hk).1]
        _ = (K : ℝ) * (ε / (2 * κ)) := by simp
    calc
      1 / (K : ℝ) * ∑ k : Fin K, (densityProb P Z hZ_nn hZ_one).expect
          (fun ω => sSeq k * stratWealth X (hSeq k) ω)
          ≤ 1 / (K : ℝ) * ((K : ℝ) * (ε / (2 * κ))) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ε / (2 * κ) := by field_simp [ne_of_gt hK_pos]
  linarith

/-- **Peak A — Theorem P5.2(4) (Weak Minimax Good-Deal Duality)**:
For ANY convex combination `H = ∑_j w_j s_j h_j` (`w_j ≥ 0`, `∑ w_j = 1`, `s_j ∈ {-1, 1}`,
`h_j ∈ Hset`) and ANY `κ`-ratio measure `Q ∈ K_BL(κ)` with `∀ h ∈ Hset, |E_Q[W_h]| ≤ M`:
`E_Q[W_H] ≤ M` and `E_P[(W_H)_+] - κ E_P[(W_H)_-] ≤ κ M`. -/
theorem good_deal_weak_duality (P : FiniteProbSpace Ω)
    (X : Fin (n + 1) → Ω → ℝ) (Hset : Set (Fin n → Ω → ℝ))
    {m : ℕ} {κ M : ℝ} (hκ : 1 < κ)
    (w : Fin m → ℝ) (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : ∑ j : Fin m, w j = 1)
    (hSeq : Fin m → Fin n → Ω → ℝ) (sSeq : Fin m → ℝ)
    (hh_mem : ∀ j, hSeq j ∈ Hset) (hs_sign : ∀ j, sSeq j = 1 ∨ sSeq j = -1)
    (Z : Ω → ℝ) (hZ_nn : ∀ ω, 0 ≤ Z ω) (hZ_one : P.expect Z = 1) (hBL : IsBLRatio κ Z)
    (hM : ∀ H ∈ Hset, |(densityProb P Z hZ_nn hZ_one).expect (stratWealth X H)| ≤ M) :
    let H : Fin n → Ω → ℝ := fun t ω => ∑ j : Fin m, (w j * sSeq j) * hSeq j t ω
    (densityProb P Z hZ_nn hZ_one).expect (stratWealth X H) ≤ M ∧
    P.expect (fun ω => max (stratWealth X H ω) 0) -
      κ * P.expect (fun ω => max (-stratWealth X H ω) 0) ≤ κ * M := by
  intro H
  have hQ_le : (densityProb P Z hZ_nn hZ_one).expect (stratWealth X H) ≤ M := by
    have hW_eq : stratWealth X H = fun ω => ∑ j : Fin m, (w j * sSeq j) * stratWealth X (hSeq j) ω := by
      funext ω; unfold H; rw [stratWealth_sum]
      refine Finset.sum_congr rfl fun j _ => stratWealth_smul X (w j * sSeq j) (hSeq j) ω
    rw [hW_eq, (densityProb P Z hZ_nn hZ_one).expect_sum Finset.univ _]
    calc
      ∑ j : Fin m, (densityProb P Z hZ_nn hZ_one).expect
          (fun ω => (w j * sSeq j) * stratWealth X (hSeq j) ω)
          ≤ ∑ j : Fin m, w j * M := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [(densityProb P Z hZ_nn hZ_one).expect_const_mul, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (hw_nn j)
            have hj := hM (hSeq j) (hh_mem j)
            rcases hs_sign j with hs | hs
            · rw [hs, one_mul]; exact (abs_le.mp hj).2
            · rw [hs, neg_one_mul]; linarith [(abs_le.mp hj).1]
      _ = (∑ j : Fin m, w j) * M := (Finset.sum_mul _ _ _).symm
      _ = M := by rw [hw_sum, one_mul]
  refine ⟨hQ_le, ?_⟩
  rcases hBL with ⟨lam, hlam_pos, hZ⟩
  have hκ_pos : 0 < κ := by linarith
  have hlam_ge : 1 / κ ≤ lam := by
    have h2 : P.expect Z ≤ P.expect (fun _ => κ * lam) := P.expect_mono fun ω => (hZ ω).2
    rw [P.expect_const, hZ_one] at h2
    rw [div_le_iff₀ hκ_pos]; linarith
  have h1 : lam * (P.expect (fun ω => max (stratWealth X H ω) 0) -
      κ * P.expect (fun ω => max (-stratWealth X H ω) 0)) ≤
      (densityProb P Z hZ_nn hZ_one).expect (stratWealth X H) := by
    rw [densityProb_expect, ← P.expect_const_mul, ← P.expect_sub, ← P.expect_const_mul]
    refine P.expect_mono fun ω => ?_
    by_cases hnn : 0 ≤ stratWealth X H ω
    · rw [max_eq_left hnn, max_eq_right (by linarith), mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_right (hZ ω).1 hnn
    · have hlt : stratWealth X H ω < 0 := lt_of_not_ge hnn
      rw [max_eq_right (le_of_lt hlt), max_eq_left (by linarith), zero_sub]
      have hmul := mul_le_mul_of_nonneg_right (hZ ω).2 (by linarith : 0 ≤ -stratWealth X H ω)
      linarith
  have h2 : lam * (P.expect (fun ω => max (stratWealth X H ω) 0) -
      κ * P.expect (fun ω => max (-stratWealth X H ω) 0)) ≤ M := le_trans h1 hQ_le
  have hM_nn : 0 ≤ M := by
    by_cases hm : m = 0
    · subst hm; simp at hw_sum
    · have h0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
      exact le_trans (abs_nonneg _) (hM (hSeq h0) (hh_mem h0))
  have h3 : P.expect (fun ω => max (stratWealth X H ω) 0) -
      κ * P.expect (fun ω => max (-stratWealth X H ω) 0) ≤ M / lam := by
    rw [le_div_iff₀ hlam_pos]; linarith
  have h4 : M / lam ≤ M / (1 / κ) := div_le_div_of_nonneg_left hM_nn (by positivity) hlam_ge
  have h5 : M / (1 / κ) = κ * M := by field_simp [ne_of_gt hκ_pos]
  linarith

end GoodDealPracticalFTAP

/-! ## Section 4: Unconditional Parity-Noise Separation (Theorem P5.3(1)) & AMM Laws (Theorem P5.4) -/

section ParitySeparationAndAMM

/-- Signed spin `±1` for a Boolean bit. -/
def parityBitSign (b : Bool) : ℝ := if b then 1 else -1

/-- Full parity character `χ(x) = ∏_{i < m} parityBitSign (x i) ∈ {-1, 1}` on `Fin m → Bool`. -/
def parityChar {m : ℕ} (x : Fin m → Bool) : ℝ := ∏ i : Fin m, parityBitSign (x i)

lemma parityChar_sq {m : ℕ} (x : Fin m → Bool) : parityChar x ^ 2 = 1 := by
  unfold parityChar
  rw [← Finset.prod_pow]
  have h1 : ∀ i : Fin m, parityBitSign (x i) ^ 2 = 1 := fun i => by
    unfold parityBitSign; cases x i <;> norm_num
  simp [h1]

lemma parityChar_eq_one_or_neg_one {m : ℕ} (x : Fin m → Bool) :
    parityChar x = 1 ∨ parityChar x = -1 := by
  have h := parityChar_sq x
  exact sq_eq_one_iff.mp h

lemma parityChar_flip {m : ℕ} (x : Fin m → Bool) (j₀ : Fin m) :
    parityChar (Function.update x j₀ (!x j₀)) = -parityChar x := by
  unfold parityChar
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.mul_prod_erase Finset.univ (fun i => parityBitSign (x i)) (Finset.mem_univ j₀)]
  have hrest : ∏ i ∈ Finset.univ.erase j₀, parityBitSign (Function.update x j₀ (!x j₀) i) =
      ∏ i ∈ Finset.univ.erase j₀, parityBitSign (x i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hflip : parityBitSign (Function.update x j₀ (!x j₀) j₀) = -parityBitSign (x j₀) := by
    rw [Function.update_self]
    unfold parityBitSign; cases x j₀ <;> norm_num
  rw [hrest, hflip]; ring

/-- Parity-noise law `P_{m, η}` on `(Fin m → Bool) × Bool`:
`x ~ Unif({0,1}^m)`, and `parityBitSign b = parityChar x` with probability `1 - η`. -/
noncomputable def parityNoiseProb (m : ℕ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    FiniteProbSpace ((Fin m → Bool) × Bool) where
  prob ω := (1 / (2 : ℝ) ^ m) * (if parityBitSign ω.2 = parityChar ω.1 then 1 - η else η)
  prob_nonneg ω := by
    refine mul_nonneg (by positivity) ?_
    split_ifs <;> linarith
  prob_sum := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : Fin m → Bool,
        ∑ b : Bool, (1 / (2 : ℝ) ^ m) * (if parityBitSign b = parityChar x then 1 - η else η) =
          1 / (2 : ℝ) ^ m := by
      intro x
      rw [Fintype.sum_bool]
      unfold parityBitSign
      rcases parityChar_eq_one_or_neg_one x with h | h <;> rw [h] <;> norm_num <;> ring
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    field_simp

/-- Uniform law `Q* = Unif((Fin m → Bool) × Bool)` (the unique exact EMM of `parityNoiseProb`). -/
noncomputable def parityUnifProb (m : ℕ) : FiniteProbSpace ((Fin m → Bool) × Bool) where
  prob _ := 1 / (2 : ℝ) ^ (m + 1)
  prob_nonneg _ := by positivity
  prob_sum := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [pow_succ]
    field_simp

/-- **Peak A — Theorem P5.3(1) (Unconditional Exponential Density-Ratio / KL Separation)**:
For EVERY `m ≥ 1` (`n = m + 1 ≥ 2`) and EVERY `η ∈ (0, 1/2)`:
1. The density `Z* := dQ*/dP` of the uniform EMM `Q*` satisfies `P.expect Z* = 1`,
   `Q* = densityProb P Z*`, `IsBLRatio ((1 - η) / η) Z*`, exact extreme ratio
   `(1 / (2 η)) / (1 / (2 (1 - η))) = (1 - η) / η`, and exact relative entropy
   `KL(Q* ‖ P) = (1 / 2) * log (1 / (4 η (1 - η)))`;
2. Under `Q*`, every coordinate `t < m` has zero conditional expectation given the prefix
   and the final bit `b` has zero conditional expectation given `x` (`Q*(x, true) = Q*(x, false)`);
   conversely, ANY probability law `Q` satisfying these martingale equations equals `Q*` identically;
3. Under `P` itself (`Z ≡ 1`, `κ = 1`, `KL = 0`), EVERY strategy `H : (Fin m → Bool) → ℝ`
   ignoring at least one coordinate `j₀ : Fin m` has `E_P[H(x) · parityBitSign(b)] = 0`! -/
theorem parity_noise_unique_emm_separation (m : ℕ) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    let P := parityNoiseProb m η hη0 hη1
    let Qstar := parityUnifProb m
    let Zstar : (Fin m → Bool) × Bool → ℝ :=
      fun ω => if parityBitSign ω.2 = parityChar ω.1 then 1 / (2 * (1 - η)) else 1 / (2 * η)
    (∀ ω, 0 ≤ Zstar ω) ∧
    P.expect Zstar = 1 ∧
    (∀ ω, P.prob ω * Zstar ω = Qstar.prob ω) ∧
    IsBLRatio ((1 - η) / η) Zstar ∧
    klDiv P Zstar = (1 / 2 : ℝ) * Real.log (1 / (4 * η * (1 - η))) ∧
    (∀ Q : FiniteProbSpace ((Fin m → Bool) × Bool),
      (∀ x : Fin m → Bool, Q.prob (x, true) = Q.prob (x, false)) →
      (∀ (t : Fin m) (x : Fin m → Bool),
        ∑ y ∈ Finset.univ.filter (fun z : Fin m → Bool => ∀ i : Fin m, i.val < t.val → z i = x i),
          (Q.prob (y, true) + Q.prob (y, false)) * parityBitSign (y t) = 0) →
      ∀ ω, Q.prob ω = Qstar.prob ω) ∧
    (∀ (j₀ : Fin m) (H : (Fin m → Bool) → ℝ),
      (∀ x, H (Function.update x j₀ (!x j₀)) = H x) →
      P.expect (fun ω => H ω.1 * parityBitSign ω.2) = 0) := by
  intro P Qstar Zstar
  have h1mη : 0 < 1 - η := by linarith
  have hZ_nn : ∀ ω, 0 ≤ Zstar ω := by
    intro ω; dsimp only [Zstar]; split_ifs <;> positivity
  have hPZ : ∀ ω, P.prob ω * Zstar ω = Qstar.prob ω := by
    intro ω; dsimp only [P, Qstar, Zstar, parityNoiseProb, parityUnifProb]
    split_ifs <;> rw [pow_succ] <;> field_simp [ne_of_gt hη0, ne_of_gt h1mη]
  have hZ_one : P.expect Zstar = 1 := by
    unfold FiniteProbSpace.expect
    simp_rw [hPZ]
    exact Qstar.prob_sum
  have hBL : IsBLRatio ((1 - η) / η) Zstar := by
    refine ⟨1 / (2 * (1 - η)), by positivity, fun ω => ?_⟩
    dsimp only [Zstar]
    have hmul : (1 - η) / η * (1 / (2 * (1 - η))) = 1 / (2 * η) := by
      field_simp [ne_of_gt hη0, ne_of_gt h1mη]
    rw [hmul]
    split_ifs
    · exact ⟨le_refl _, div_le_div_of_nonneg_left one_pos.le (by positivity) (by linarith)⟩
    · exact ⟨div_le_div_of_nonneg_left one_pos.le (by positivity) (by linarith), le_refl _⟩
  have hKL : klDiv P Zstar = (1 / 2 : ℝ) * Real.log (1 / (4 * η * (1 - η))) := by
    unfold klDiv FiniteProbSpace.expect
    have hpt : ∀ ω : (Fin m → Bool) × Bool,
        P.prob ω * (if 0 < Zstar ω then Zstar ω * Real.log (Zstar ω) else 0) =
          Qstar.prob ω * Real.log (Zstar ω) := by
      intro ω
      have hpos : 0 < Zstar ω := by dsimp only [Zstar]; split_ifs <;> positivity
      simp only [hpos, ↓reduceIte]
      rw [← mul_assoc, hPZ ω]
    simp_rw [hpt]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : Fin m → Bool,
        ∑ b : Bool, Qstar.prob (x, b) * Real.log (Zstar (x, b)) =
          (1 / (2 : ℝ) ^ (m + 1)) * Real.log (1 / (4 * η * (1 - η))) := by
      intro x
      rw [Fintype.sum_bool]
      dsimp only [Qstar, Zstar, parityUnifProb, parityBitSign]
      rcases parityChar_eq_one_or_neg_one x with h | h <;> rw [h]
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simp only [hne, ↓reduceIte]
        rw [← mul_add, ← Real.log_mul (by positivity) (by positivity)]
        congr 2; field_simp [ne_of_gt hη0, ne_of_gt h1mη]; ring
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hne : (1 : ℝ) ≠ -1 := by norm_num
        simp only [hne, ↓reduceIte]
        rw [← mul_add, ← Real.log_mul (by positivity) (by positivity)]
        congr 2; field_simp [ne_of_gt hη0, ne_of_gt h1mη]; ring
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    rw [pow_succ]
    field_simp
  -- Uniqueness of the exact EMM `Q*` by induction on prefix length `k ≤ m`
  have huniq : ∀ Q : FiniteProbSpace ((Fin m → Bool) × Bool),
      (∀ x : Fin m → Bool, Q.prob (x, true) = Q.prob (x, false)) →
      (∀ (t : Fin m) (x : Fin m → Bool),
        ∑ y ∈ Finset.univ.filter (fun z : Fin m → Bool => ∀ i : Fin m, i.val < t.val → z i = x i),
          (Q.prob (y, true) + Q.prob (y, false)) * parityBitSign (y t) = 0) →
      ∀ ω, Q.prob ω = Qstar.prob ω := by
    intro Q hQlast hQstep
    let marg : (Fin m → Bool) → ℝ := fun y => Q.prob (y, true) + Q.prob (y, false)
    have hmarg_sum : ∑ y : Fin m → Bool, marg y = 1 := by
      have h := Q.prob_sum
      rw [Fintype.sum_prod_type] at h
      simpa [marg, Fintype.sum_bool] using h
    have hpref : ∀ (k : ℕ), k ≤ m → ∀ x : Fin m → Bool,
        ∑ y ∈ Finset.univ.filter (fun z : Fin m → Bool => ∀ i : Fin m, i.val < k → z i = x i),
          marg y = 1 / (2 : ℝ) ^ k := by
      intro k
      induction k with
      | zero =>
        intro _ x
        have hall : Finset.univ.filter (fun z : Fin m → Bool => ∀ i : Fin m, i.val < 0 → z i = x i) =
            Finset.univ := by
          ext z; simp
        rw [hall, hmarg_sum]; norm_num
      | succ k ih =>
        intro hk x
        have hk_lt : k < m := Nat.lt_of_succ_le hk
        let t : Fin m := ⟨k, hk_lt⟩
        set S := Finset.univ.filter (fun z : Fin m → Bool => ∀ i : Fin m, i.val < k → z i = x i)
        set St := S.filter (fun z => z t = true)
        set Sf := S.filter (fun z => z t = false)
        have hS_sum : ∑ y ∈ S, marg y = 1 / (2 : ℝ) ^ k := ih (Nat.le_of_succ_le hk) x
        have hdisj : Disjoint St Sf := by
          rw [Finset.disjoint_filter]; intro z _ h1 h2; rw [h1] at h2; cases h2
        have hunion : St ∪ Sf = S := by
          ext z; simp only [St, Sf, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; cases hz : z t
            · exact Or.inr ⟨h, rfl⟩
            · exact Or.inl ⟨h, rfl⟩
        have hadd : (∑ y ∈ St, marg y) + (∑ y ∈ Sf, marg y) = 1 / (2 : ℝ) ^ k := by
          rw [← Finset.sum_union hdisj, hunion, hS_sum]
        have hsub : (∑ y ∈ St, marg y) - (∑ y ∈ Sf, marg y) = 0 := by
          have h0 := hQstep t x
          have hsplit : ∑ y ∈ S, marg y * parityBitSign (y t) =
              (∑ y ∈ St, marg y * parityBitSign (y t)) + (∑ y ∈ Sf, marg y * parityBitSign (y t)) := by
            rw [← Finset.sum_union hdisj, hunion]
          have hSt : ∑ y ∈ St, marg y * parityBitSign (y t) = ∑ y ∈ St, marg y := by
            refine Finset.sum_congr rfl fun y hy => ?_
            have := (Finset.mem_filter.mp hy).2; simp [parityBitSign, this]
          have hSf : ∑ y ∈ Sf, marg y * parityBitSign (y t) = -(∑ y ∈ Sf, marg y) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun y hy => ?_
            have := (Finset.mem_filter.mp hy).2; simp [parityBitSign, this]
          change ∑ y ∈ S, marg y * parityBitSign (y t) = 0 at h0
          rw [hsplit, hSt, hSf] at h0
          linarith
        have hSk1 : Finset.univ.filter
            (fun z : Fin m → Bool => ∀ i : Fin m, i.val < k + 1 → z i = x i) =
            if x t = true then St else Sf := by
          ext z
          cases hx : x t
          · simp only [Bool.false_eq_true, ↓reduceIte, Sf, S, Finset.mem_filter, Finset.mem_univ,
              true_and]
            constructor
            · intro hall
              exact ⟨fun i hi => hall i (Nat.lt_succ_of_lt hi), by rw [hall t (Nat.lt_succ_self k), hx]⟩
            · rintro ⟨hprev, hzt⟩ i hi
              by_cases hilt : i.val < k
              · exact hprev i hilt
              · have hieq : i = t := Fin.ext (by change i.val = k; omega)
                rw [hieq, hzt, hx]
          · simp only [↓reduceIte, St, S, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hall
              exact ⟨fun i hi => hall i (Nat.lt_succ_of_lt hi), by rw [hall t (Nat.lt_succ_self k), hx]⟩
            · rintro ⟨hprev, hzt⟩ i hi
              by_cases hilt : i.val < k
              · exact hprev i hilt
              · have hieq : i = t := Fin.ext (by change i.val = k; omega)
                rw [hieq, hzt, hx]
        rw [hSk1]
        have hhalf : (1 / (2 : ℝ) ^ k) / 2 = 1 / (2 : ℝ) ^ (k + 1) := by
          rw [pow_succ]; ring
        cases hx : x t
        · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
        · simp only [↓reduceIte]; linarith
    intro ⟨x, b⟩
    have hsing : Finset.univ.filter (fun z : Fin m → Bool => ∀ i : Fin m, i.val < m → z i = x i) =
        {x} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => funext fun i => h i i.isLt, fun h i _ => by rw [h]⟩
    have hmx := hpref m (le_refl m) x
    rw [hsing, Finset.sum_singleton] at hmx
    dsimp only [marg] at hmx
    have hlast := hQlast x
    dsimp only [Qstar, parityUnifProb]
    have hpow : (1 / (2 : ℝ) ^ m) / 2 = 1 / (2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
    cases b <;> linarith
  -- Low-memory invariance under `P`: ignoring coordinate `j₀` gives exact zero expectation!
  have hlowmem : ∀ (j₀ : Fin m) (H : (Fin m → Bool) → ℝ),
      (∀ x, H (Function.update x j₀ (!x j₀)) = H x) →
      P.expect (fun ω => H ω.1 * parityBitSign ω.2) = 0 := by
    intro j₀ H hinv
    unfold FiniteProbSpace.expect
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : Fin m → Bool,
        ∑ b : Bool, P.prob (x, b) * (H x * parityBitSign b) =
          (1 / (2 : ℝ) ^ m) * (1 - 2 * η) * (H x * parityChar x) := by
      intro x
      rw [Fintype.sum_bool]
      dsimp only [P, parityNoiseProb, parityBitSign]
      rcases parityChar_eq_one_or_neg_one x with h | h <;> rw [h] <;> norm_num <;> ring
    simp_rw [hinner]
    rw [← Finset.mul_sum]
    have hsum0 : ∑ x : Fin m → Bool, H x * parityChar x = 0 := by
      let flip : (Fin m → Bool) → (Fin m → Bool) := fun x => Function.update x j₀ (!x j₀)
      have hflip_inv : Function.Involutive flip := by
        intro x; funext i
        by_cases hi : i = j₀
        · subst hi; simp [flip]
        · simp [flip, hi]
      have hbij : ∑ x : Fin m → Bool, H (flip x) * parityChar (flip x) =
          ∑ x : Fin m → Bool, H x * parityChar x :=
        Fintype.sum_equiv (Equiv.ofBijective flip hflip_inv.bijective) _ _ (fun _ => rfl)
      have hneg : ∑ x : Fin m → Bool, H (flip x) * parityChar (flip x) =
          -(∑ x : Fin m → Bool, H x * parityChar x) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hinv x, parityChar_flip x j₀]; ring
      linarith
    rw [hsum0, mul_zero]
  exact ⟨hZ_nn, hZ_one, hPZ, hBL, hKL, huniq, hlowmem⟩

/-- Net profit of a signed perturbation trade `α * s` entered at `t = 0` and unwound at
stopping time `T` (or held to terminal payout `Y` if `T = Fin.last n`) on an AMM `Cb`. -/
def ammPerturbProfit {Ω : Type*} {n : ℕ} {F : FiniteFiltration Ω n} (Cb : ℝ → ℝ)
    (q : Fin (n + 1) → Ω → ℝ) (Y : Ω → ℝ) (T : StoppingTime F)
    (α s : ℝ) (ω : Ω) : ℝ :=
  (if T.val ω = Fin.last n then α * s * Y ω
   else Cb (q (T.val ω) ω + α * s) - Cb (q (T.val ω) ω)) -
  (Cb (q 0 ω + α * s) - Cb (q 0 ω))

/-- **Peak A — Theorem P5.4(1) (Practical Martingale Market Making: Equilibrium Liquidity–MPP Law)**:
Let `Cb` be a convex, `(β / b)`-smooth cost-function AMM (`b > 0`, `β > 0`) with marginal
price `p`. For ANY stopping time `T`, if no perturbation trade `α s` (`α > 0`, `s ∈ {-1, 1}`)
entered at `t = 0` and unwound at `T` (or held to maturity `Y` when `T = n`) earns expected
net profit exceeding `η_eq ≥ 0`, then the price trajectory `X_t := if t = n then Y else p(q_t)`
satisfies:
`|E[X_T] - E[X_0]| ≤ √(2 β η_eq / b)`. -/
theorem amm_equilibrium_liquidity_mpp {Ω : Type*} [Fintype Ω] {n : ℕ}
    (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (Cb p : ℝ → ℝ) {b β η_eq : ℝ} (hb : 0 < b) (hβ : 0 < β) (hη : 0 ≤ η_eq)
    (hconv_smooth : ∀ q δ : ℝ,
      δ * p q ≤ Cb (q + δ) - Cb q ∧ Cb (q + δ) - Cb q ≤ δ * p q + (β / (2 * b)) * δ ^ 2)
    (q : Fin (n + 1) → Ω → ℝ) (Y : Ω → ℝ) (T : StoppingTime F)
    (hn0 : 0 < n)
    (heq : ∀ α : ℝ, 0 < α → ∀ s : ℝ, (s = 1 ∨ s = -1) →
      P.expect (ammPerturbProfit Cb q Y T α s) ≤ η_eq) :
    let X : Fin (n + 1) → Ω → ℝ := fun t ω => if t = Fin.last n then Y ω else p (q t ω)
    |P.expect (T.stoppedValue X) - P.expect (X 0)| ≤ Real.sqrt (2 * β * η_eq / b) := by
  intro X
  have h0ne : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_last] at this
    omega
  have hX0 : ∀ ω, X 0 ω = p (q 0 ω) := fun ω => by dsimp only [X]; simp only [h0ne, ↓reduceIte]
  -- For every `α > 0` and `s ∈ {-1, 1}`, `s * (E[X_T] - E[X_0]) ≤ η_eq / α + β α / (2 b)`
  have hbound : ∀ α : ℝ, 0 < α → ∀ s : ℝ, (s = 1 ∨ s = -1) →
      s * (P.expect (T.stoppedValue X) - P.expect (X 0)) ≤ η_eq / α + β * α / (2 * b) := by
    intro α hα s hs
    have hs2 : s ^ 2 = 1 := by rcases hs with h | h <;> simp [h]
    have hpt : ∀ ω, α * s * (T.stoppedValue X ω - X 0 ω) - (β / (2 * b)) * α ^ 2 ≤
        ammPerturbProfit Cb q Y T α s ω := by
      intro ω
      unfold ammPerturbProfit StoppingTime.stoppedValue
      have hcost := (hconv_smooth (q 0 ω) (α * s)).2
      have hsq : (α * s) ^ 2 = α ^ 2 := by rw [mul_pow, hs2, mul_one]
      rw [hsq] at hcost
      rw [hX0 ω]
      dsimp only [X]
      by_cases hlast : T.val ω = Fin.last n
      · simp only [hlast, ↓reduceIte]; linarith
      · simp only [hlast, ↓reduceIte]
        have hproc := (hconv_smooth (q (T.val ω) ω) (α * s)).1
        linarith
    have hex := P.expect_mono hpt
    rw [P.expect_sub, P.expect_const_mul, P.expect_sub, P.expect_const] at hex
    have hle := le_trans hex (heq α hα s hs)
    have hdiv := (div_le_div_iff_of_pos_right hα).mpr hle
    have hlhs : (α * s * (P.expect (T.stoppedValue X) - P.expect (X 0)) - β / (2 * b) * α ^ 2) / α =
        s * (P.expect (T.stoppedValue X) - P.expect (X 0)) - β * α / (2 * b) := by
      field_simp [ne_of_gt hα, ne_of_gt hb]
    linarith
  have habs_bound : ∀ α : ℝ, 0 < α →
      |P.expect (T.stoppedValue X) - P.expect (X 0)| ≤ η_eq / α + β * α / (2 * b) := by
    intro α hα
    rw [abs_le]
    have h1 := hbound α hα 1 (Or.inl rfl)
    have h2 := hbound α hα (-1) (Or.inr rfl)
    constructor <;> linarith
  by_cases hη0 : η_eq = 0
  · subst hη0
    simp only [mul_zero, zero_div, Real.sqrt_zero]
    by_contra hgt
    push Not at hgt
    set g := |P.expect (T.stoppedValue X) - P.expect (X 0)|
    have hα : 0 < g * b / β := by positivity
    have h := habs_bound (g * b / β) hα
    have heq' : 0 / (g * b / β) + β * (g * b / β) / (2 * b) = g / 2 := by
      rw [zero_div, zero_add]; field_simp [ne_of_gt hβ, ne_of_gt hb]
    linarith
  · have hη_pos : 0 < η_eq := lt_of_le_of_ne hη (Ne.symm hη0)
    set αstar : ℝ := Real.sqrt (2 * b * η_eq / β)
    have hα_pos : 0 < αstar := Real.sqrt_pos.mpr (by positivity)
    have h := habs_bound αstar hα_pos
    have hα_sq : αstar ^ 2 = 2 * b * η_eq / β := Real.sq_sqrt (by positivity)
    have heq' : η_eq / αstar + β * αstar / (2 * b) = Real.sqrt (2 * β * η_eq / b) := by
      have hlhs_nn : 0 ≤ η_eq / αstar + β * αstar / (2 * b) := by positivity
      have hrhs_nn : 0 ≤ Real.sqrt (2 * β * η_eq / b) := Real.sqrt_nonneg _
      have hsq_eq : (η_eq / αstar + β * αstar / (2 * b)) ^ 2 = (Real.sqrt (2 * β * η_eq / b)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        have h1 : (η_eq / αstar + β * αstar / (2 * b)) ^ 2 =
            η_eq ^ 2 / αstar ^ 2 + β * η_eq / b + β ^ 2 * αstar ^ 2 / (4 * b ^ 2) := by
          field_simp [ne_of_gt hα_pos, ne_of_gt hb]; ring
        rw [h1, hα_sq]
        field_simp [ne_of_gt hβ, ne_of_gt hb]
        ring
      nlinarith
    linarith

/-- **Peak A — Theorem P5.4(2) (Practical Martingale Market Making: Bounded-Loss Self-Calibration)**:
Let `Cb` be a `(β / b)`-smooth cost-function AMM (`b > 0`, `β > 0`) with bounded worst-case
terminal loss `≤ b D_max`. If at each step `t < n` the trader's trade `δ_t` achieves at least
the expected profit of the liquidity-scaled probe trade `(b / β) E[h_t (Y - p(q_t))] h_t`
(`|h_t| ≤ 1`), then:
1. `∑_{t < n} (E[h_t (Y - p(q_t))])^2 ≤ 2 β D_max`, and
2. For every `ε > 0`, the number of `ε`-miscalibrated steps is at most `2 β D_max / ε^2`
   (completely independent of both liquidity `b` and horizon `n`!). -/
theorem amm_bounded_loss_self_calibration {Ω : Type*} [Fintype Ω] {n : ℕ}
    (P : FiniteProbSpace Ω) (Cb p : ℝ → ℝ) {b β D_max : ℝ}
    (hb : 0 < b) (hβ : 0 < β)
    (hsmooth : ∀ q δ : ℝ, Cb (q + δ) - Cb q ≤ δ * p q + (β / (2 * b)) * δ ^ 2)
    (q : Fin (n + 1) → Ω → ℝ) (δ : Fin n → Ω → ℝ) (Y : Ω → ℝ)
    (hstep_q : ∀ (t : Fin n) (ω : Ω), q t.succ ω = q t.castSucc ω + δ t ω)
    (hloss_bdd : ∀ ω, (q (Fin.last n) ω - q 0 ω) * Y ω - (Cb (q (Fin.last n) ω) - Cb (q 0 ω)) ≤
      b * D_max)
    (h : Fin n → Ω → ℝ) (hh_bdd : ∀ (t : Fin n) (ω : Ω), |h t ω| ≤ 1)
    (hbr : ∀ t : Fin n,
      let μt : ℝ := P.expect (fun ω => h t ω * (Y ω - p (q t.castSucc ω)))
      let δstar : Ω → ℝ := fun ω => (b / β) * μt * h t ω
      P.expect (fun ω => δstar ω * Y ω - (Cb (q t.castSucc ω + δstar ω) - Cb (q t.castSucc ω))) ≤
      P.expect (fun ω => δ t ω * Y ω - (Cb (q t.succ ω) - Cb (q t.castSucc ω)))) :
    (∑ t : Fin n, (P.expect (fun ω => h t ω * (Y ω - p (q t.castSucc ω)))) ^ 2 ≤ 2 * β * D_max) ∧
    (∀ ε : ℝ, 0 < ε →
      ((Finset.univ.filter (fun t : Fin n =>
          ε < |P.expect (fun ω => h t ω * (Y ω - p (q t.castSucc ω)))|)).card : ℝ) ≤
        2 * β * D_max / ε ^ 2) := by
  -- Step 1: Lower bound per-step trader expected profit by `(b / (2 β)) * μ_t^2`
  have hstep_lb : ∀ t : Fin n,
      (b / (2 * β)) * (P.expect (fun ω => h t ω * (Y ω - p (q t.castSucc ω)))) ^ 2 ≤
        P.expect (fun ω => δ t ω * Y ω - (Cb (q t.succ ω) - Cb (q t.castSucc ω))) := by
    intro t
    set μt : ℝ := P.expect (fun ω => h t ω * (Y ω - p (q t.castSucc ω)))
    set δstar : Ω → ℝ := fun ω => (b / β) * μt * h t ω
    have hpt : ∀ ω, δstar ω * (Y ω - p (q t.castSucc ω)) - (β / (2 * b)) * (δstar ω) ^ 2 ≤
        δstar ω * Y ω - (Cb (q t.castSucc ω + δstar ω) - Cb (q t.castSucc ω)) := by
      intro ω
      have hs := hsmooth (q t.castSucc ω) (δstar ω)
      linarith
    have h1 := P.expect_mono hpt
    rw [P.expect_sub] at h1
    have hlin : P.expect (fun ω => δstar ω * (Y ω - p (q t.castSucc ω))) =
        (b / β) * μt ^ 2 := by
      have hrew : (fun ω => δstar ω * (Y ω - p (q t.castSucc ω))) =
          fun ω => ((b / β) * μt) * (h t ω * (Y ω - p (q t.castSucc ω))) := by
        funext ω; dsimp only [δstar]; ring
      rw [hrew, P.expect_const_mul]
      dsimp only [μt]; ring
    have hquad : P.expect (fun ω => (β / (2 * b)) * (δstar ω) ^ 2) ≤ (b / (2 * β)) * μt ^ 2 := by
      have hrew : (fun ω => (β / (2 * b)) * (δstar ω) ^ 2) =
          fun ω => ((b / (2 * β)) * μt ^ 2) * (h t ω) ^ 2 := by
        funext ω; dsimp only [δstar]; field_simp [ne_of_gt hb, ne_of_gt hβ]
      rw [hrew, P.expect_const_mul]
      have hh2 : P.expect (fun ω => (h t ω) ^ 2) ≤ 1 := by
        rw [← P.expect_const (1 : ℝ)]
        refine P.expect_mono fun ω => ?_
        have ⟨hlo, hhi⟩ := abs_le.mp (hh_bdd t ω)
        nlinarith
      have hcoeff : 0 ≤ (b / (2 * β)) * μt ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left hh2 hcoeff
      linarith
    have hbr_t :
        P.expect (fun ω => δstar ω * Y ω - (Cb (q t.castSucc ω + δstar ω) - Cb (q t.castSucc ω))) ≤
        P.expect (fun ω => δ t ω * Y ω - (Cb (q t.succ ω) - Cb (q t.castSucc ω))) := hbr t
    have hhalf : b / β * μt ^ 2 - b / (2 * β) * μt ^ 2 = b / (2 * β) * μt ^ 2 := by ring
    linarith
  -- Step 2: Sum trader profits over `t < n` and bound by `b * D_max`
  have hsum_profit :
      ∑ t : Fin n, P.expect (fun ω => δ t ω * Y ω - (Cb (q t.succ ω) - Cb (q t.castSucc ω))) ≤
        b * D_max := by
    rw [← P.expect_sum Finset.univ _, ← P.expect_const (b * D_max)]
    refine P.expect_mono fun ω => ?_
    have htele1 := fin_telescoping (fun s : Fin (n + 1) => q s ω * Y ω) (Fin.last n)
    have htele2 := fin_telescoping (fun s : Fin (n + 1) => Cb (q s ω)) (Fin.last n)
    have hall : ∀ t : Fin n, t.castSucc < Fin.last n := fun t => by change t.val < n; exact t.isLt
    have h1 : ∑ t : Fin n, δ t ω * Y ω = (q (Fin.last n) ω - q 0 ω) * Y ω := by
      have hrew : ∀ t : Fin n, δ t ω * Y ω = q t.succ ω * Y ω - q t.castSucc ω * Y ω := by
        intro t; rw [hstep_q t ω]; ring
      simp_rw [hrew]
      have h : ∑ t : Fin n, (q t.succ ω * Y ω - q t.castSucc ω * Y ω) =
          q (Fin.last n) ω * Y ω - q 0 ω * Y ω := by
        simpa [hall] using htele1.symm
      rw [h]; ring
    have h2 : ∑ t : Fin n, (Cb (q t.succ ω) - Cb (q t.castSucc ω)) =
        Cb (q (Fin.last n) ω) - Cb (q 0 ω) := by
      have h := htele2.symm
      simpa [hall] using h
    rw [Finset.sum_sub_distrib, h1, h2]
    exact hloss_bdd ω
  have hsum_sq : ∑ t : Fin n, (P.expect (fun ω => h t ω * (Y ω - p (q t.castSucc ω)))) ^ 2 ≤
      2 * β * D_max := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun t _ => hstep_lb t
    rw [← Finset.mul_sum] at h1
    have h2 := le_trans h1 hsum_profit
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * β / b)
    have hlhs : 2 * β / b * (b / (2 * β) *
        ∑ t : Fin n, (P.expect (fun ω => h t ω * (Y ω - p (q t.castSucc ω)))) ^ 2) =
        ∑ t : Fin n, (P.expect (fun ω => h t ω * (Y ω - p (q t.castSucc ω)))) ^ 2 := by
      field_simp [ne_of_gt hb, ne_of_gt hβ]
    have hrhs : 2 * β / b * (b * D_max) = 2 * β * D_max := by
      field_simp [ne_of_gt hb]
    linarith
  refine ⟨hsum_sq, fun ε hε => ?_⟩
  set S := Finset.univ.filter (fun t : Fin n =>
    ε < |P.expect (fun ω => h t ω * (Y ω - p (q t.castSucc ω)))|)
  have hcard_mul : (S.card : ℝ) * ε ^ 2 ≤
      ∑ t : Fin n, (P.expect (fun ω => h t ω * (Y ω - p (q t.castSucc ω)))) ^ 2 := by
    calc
      (S.card : ℝ) * ε ^ 2 = ∑ _t ∈ S, ε ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ S, (P.expect (fun ω => h t ω * (Y ω - p (q t.castSucc ω)))) ^ 2 := by
          refine Finset.sum_le_sum fun t ht => ?_
          have hgt : ε ≤ |P.expect (fun ω => h t ω * (Y ω - p (q t.castSucc ω)))| :=
            le_of_lt (Finset.mem_filter.mp ht).2
          have hsq := mul_self_le_mul_self (le_of_lt hε) hgt
          rw [← sq, ← sq, sq_abs] at hsq
          exact hsq
      _ ≤ ∑ t : Fin n, (P.expect (fun ω => h t ω * (Y ω - p (q t.castSucc ω)))) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun t => sq_nonneg _
  rw [le_div_iff₀ (sq_pos_of_pos hε)]
  linarith

end ParitySeparationAndAMM

end PracticalMartingales
