import PracticalMartingales.Phase2OP3
import Mathlib.Tactic.FinCases

/-!
# Phase 3 OP1': Exact Closed-Form Solution of `Φ(n)` for Every Horizon `n ≥ 1`

This file machine-checks the complete resolution of Open Problem 1' (`notes/phase3_op1prime.md`,
Theorem P3-1 and Lemmas P3-2, P3-3, P3-4), determining the EXACT extremal horizon-`n` constants
across all finite filtered probability spaces:

With `α_k := k / 3 + 1 / 9 + (-1)^(k - 1) / (9 * 2^k)` (`α_0 := 0`) and
`β_k := 1 / 6 + (-1)^k / (3 * 2^k)`:

1. **Lemma P3-2 (Exact 1D Dual Bellman Contraction)**:
   - `dual_bellman_terminal`: `|u - v| + |v| ≤ 1 → max (u - v) 0 + max v 0 ≤ 1 / 2 + u / 2`.
   - `dual_bellman_step`: `|u - v| + |v| ≤ 1 → 0 ≤ β ≤ 1 / 2 → max (u - v) 0 + v / 2 + β |v| ≤ (1 + 2β)/4 + u / 2 + ((1 - 2β)/4) |u|`.

2. **Lemma P3-3 & Theorem P3-1 (Universal Dual Upper Bounds — ALL 5 Variants)**:
   For EVERY feasible martingale-orthogonal dual `W` (`∑ |W_t| ≤ 1`):
   - `op1prime_dual_osc_upper` (`n ≥ 1`): `E[∑ W_t X_t] ≤ α_n * Osc(X)` (and `≤ 2 α_n * Γ(X)`).
   - `op1prime_dual_triv_upper` (`n ≥ 2`, trivial `F_0`): `E[∑ W_t X_t] ≤ (2 α_{n-1} + β_{n-1}) * Γ(X)`.
   - `op1prime_dual_pinned_triv_upper` (`n ≥ 2`, trivial `F_0`, `W 0 = 0`):
     `E[∑ W_t (X_t - X_0)] ≤ 2 (α_{n-1} + β_{n-1}) * Γ(X)`.
   - `op1prime_dual_pinned_gen_upper` (`n ≥ 2`, general `F_0`, `W 0 = 0`):
     `E[∑ W_t (X_t - X_0)] ≤ (2 (α_{n-1} + β_{n-1}) + 1) * Γ(X)`.

3. **Exact Primal Upper Bound at `n = 2` (`Φ_Osc(2) = 3 / 4`)**:
   - `op1prime_primal_n2_upper`: explicit martingale `M_half = M* + (1 / 2)(X_0 - M*_0)`
     attaining `E[max_{t ≤ 2} |X_t - M_half_t|] ≤ (3 / 4) * Osc(X) = α_2 * Osc(X)`!

4. **Lemma P3-4 & Theorem P3-1 (Exact Matching Primal Lower Bounds for EVERY `n ≥ 1` & EVERY Martingale `M`)**:
   On the `(n + 1)`-leaf `[-1, 1]`-bounded alternating geometric caterpillar (`ε ∈ (0, 1)`):
   - `op1prime_caterpillar_osc_exact_lower` (`n ≥ 1`):
     `(1 - ε) * α_n * Osc(X) ≤ E[max_t |X_t - M_t|]` for EVERY martingale `M`.
   - `op1prime_caterpillar_triv_exact_lower` (`n ≥ 2`):
     `(1 - ε) * (2 α_{n-1} + β_{n-1}) * Γ(X) ≤ E[max_t |X_t - M_t|]` for EVERY martingale `M`.
   - `op1prime_caterpillar_pin_triv_exact_lower` (`n ≥ 2`):
     `(1 - ε) * 2 (α_{n-1} + β_{n-1}) * Γ(X) ≤ E[max_t |X_t - M_t|]` for EVERY pinned martingale `M` (`M 0 = X 0`).

Together these establish the exact closed-form constants for every `n ≥ 1` and exact asymptotic
slopes `c_Osc = 1 / 3` and `c_triv = c_gen = c_pin_triv = c_pin_gen = 2 / 3`!
-/

namespace PracticalMartingales

open scoped BigOperators
open Classical

/-! ## Section 1: Exact Closed-Form Sequences `(α_k, β_k)` & Lemma P3-2 (1D Bellman Contraction) -/

section SequencesAndBellman

/-- Exact oscillation extremal constant `α_k = k / 3 + 1 / 9 + (-1)^(k - 1) / (9 * 2^k)` (`α_0 = 0`). -/
noncomputable def alphaSeq (k : ℕ) : ℝ :=
  if k = 0 then 0 else (k : ℝ) / 3 + 1 / 9 + (-1 : ℝ) ^ (k - 1) / (9 * (2 : ℝ) ^ k)

/-- Exact companion coefficient `β_k = 1 / 6 + (-1)^k / (3 * 2^k)`. -/
noncomputable def betaSeq (k : ℕ) : ℝ :=
  1 / 6 + (-1 : ℝ) ^ k / (3 * (2 : ℝ) ^ k)

lemma alphaSeq_zero : alphaSeq 0 = 0 := by simp [alphaSeq]

lemma alphaSeq_one : alphaSeq 1 = 1 / 2 := by
  unfold alphaSeq; norm_num

lemma alphaSeq_two : alphaSeq 2 = 3 / 4 := by
  unfold alphaSeq; norm_num

lemma betaSeq_one : betaSeq 1 = 0 := by
  unfold betaSeq; norm_num

lemma betaSeq_succ (k : ℕ) : betaSeq (k + 1) = (1 - 2 * betaSeq k) / 4 := by
  unfold betaSeq
  rw [pow_succ (-1 : ℝ) k, pow_succ (2 : ℝ) k]
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [h2]; ring

lemma alphaSeq_succ {k : ℕ} (hk : 1 ≤ k) :
    alphaSeq (k + 1) = alphaSeq k + (1 + 2 * betaSeq k) / 4 := by
  unfold alphaSeq betaSeq
  have hkne : k ≠ 0 := by omega
  have hk1ne : k + 1 ≠ 0 := by omega
  simp only [hkne, hk1ne, ↓reduceIte, Nat.add_sub_cancel]
  have hpow : (-1 : ℝ) ^ k = (-1 : ℝ) ^ (k - 1) * (-1 : ℝ) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq, pow_succ]
  rw [hpow, pow_succ (2 : ℝ) k]
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  push_cast
  field_simp [h2]; ring

lemma betaSeq_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ betaSeq k := by
  unfold betaSeq
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    have h1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    simpa using h1
  have hpos : (0 : ℝ) < 3 * (2 : ℝ) ^ k := by positivity
  rcases neg_one_pow_eq_or ℝ k with h | h
  · rw [h]; positivity
  · rw [h]
    have hle : (1 : ℝ) / (3 * (2 : ℝ) ^ k) ≤ 1 / 6 := by
      rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 6)]
      linarith
    rw [neg_div]; linarith

lemma betaSeq_le_half {k : ℕ} (hk : 1 ≤ k) : betaSeq k ≤ 1 / 2 := by
  unfold betaSeq
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    have h1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    simpa using h1
  have hpos : (0 : ℝ) < 3 * (2 : ℝ) ^ k := by positivity
  rcases neg_one_pow_eq_or ℝ k with h | h
  · rw [h]
    have hle : (1 : ℝ) / (3 * (2 : ℝ) ^ k) ≤ 1 / 6 := by
      rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 6)]
      linarith
    linarith
  · rw [h]
    have hneg : (-1 : ℝ) / (3 * (2 : ℝ) ^ k) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt hpos)
    linarith

lemma alphaSeq_ge_half {k : ℕ} (hk : 1 ≤ k) : 1 / 2 ≤ alphaSeq k := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; rw [alphaSeq_one]
    · have hm1 : 1 ≤ m := by omega
      rw [alphaSeq_succ hm1]
      have h1 := ih hm1
      have h2 := betaSeq_nonneg hm1
      linarith

lemma alphaSeq_triv_eq {n : ℕ} (hn : 2 ≤ n) :
    2 * alphaSeq (n - 1) + betaSeq (n - 1) = 2 * alphaSeq n - 1 / 2 := by
  have hm1 : 1 ≤ n - 1 := by omega
  have hsucc : n = (n - 1) + 1 := by omega
  conv_rhs => rw [hsucc, alphaSeq_succ hm1]
  ring

lemma alphaSeq_pin_eq {n : ℕ} (hn : 2 ≤ n) :
    2 * (alphaSeq (n - 1) + betaSeq (n - 1)) = 1 + 2 * alphaSeq (n - 2) := by
  by_cases hn2 : n = 2
  · subst hn2; simp [alphaSeq_one, betaSeq_one, alphaSeq_zero]
  · have hm : 1 ≤ n - 2 := by omega
    have h1 : n - 1 = (n - 2) + 1 := by omega
    rw [h1, alphaSeq_succ hm, betaSeq_succ]
    ring

/-- **OP1' — Lemma P3-2 (Part 1: Terminal 1D Dual Bellman Inequality)**:
If `|u - v| + |v| ≤ 1`, then `(u - v)_+ + v_+ ≤ 1 / 2 + (1 / 2) * u`. -/
theorem dual_bellman_terminal {u v : ℝ} (h : |u - v| + |v| ≤ 1) :
    max (u - v) 0 + max v 0 ≤ 1 / 2 + 1 / 2 * u := by
  have h1 : max (u - v) 0 = (|u - v| + (u - v)) / 2 := by
    by_cases hpos : 0 ≤ u - v
    · rw [max_eq_left hpos, abs_of_nonneg hpos]; ring
    · rw [max_eq_right (le_of_lt (lt_of_not_ge hpos)), abs_of_neg (lt_of_not_ge hpos)]; ring
  have h2 : max v 0 = (|v| + v) / 2 := by
    by_cases hpos : 0 ≤ v
    · rw [max_eq_left hpos, abs_of_nonneg hpos]; ring
    · rw [max_eq_right (le_of_lt (lt_of_not_ge hpos)), abs_of_neg (lt_of_not_ge hpos)]; ring
  linarith

/-- **OP1' — Lemma P3-2 (Part 2: Inductive 1D Dual Bellman Contraction)**:
If `|u - v| + |v| ≤ 1` and `0 ≤ β ≤ 1 / 2`, then
`(u - v)_+ + (1 / 2) * v + β * |v| ≤ (1 + 2β) / 4 + (1 / 2) * u + ((1 - 2β) / 4) * |u|`. -/
theorem dual_bellman_step {u v β : ℝ} (h : |u - v| + |v| ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 2) :
    max (u - v) 0 + 1 / 2 * v + β * |v| ≤
      (1 + 2 * β) / 4 + 1 / 2 * u + ((1 - 2 * β) / 4) * |u| := by
  have hpos_eq : max (u - v) 0 = (|u - v| + (u - v)) / 2 := by
    by_cases hpos : 0 ≤ u - v
    · rw [max_eq_left hpos, abs_of_nonneg hpos]; ring
    · rw [max_eq_right (le_of_lt (lt_of_not_ge hpos)), abs_of_neg (lt_of_not_ge hpos)]; ring
  have htri : |u - v| - |v| ≤ |u| := by
    have := abs_add_le u (-v)
    rw [abs_neg, show u + -v = u - v by ring] at this
    linarith
  have h2uv : 2 * |u - v| ≤ 1 + |u| := by linarith
  nlinarith

end SequencesAndBellman

/-! ## Section 2: Lemma P3-3 (Martingale Projection) & Universal Dual Upper Bounds (Thm P3-1) -/

section OP1PrimeDualUpperBounds

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- Tail sum `C_t(ω) = ∑_{s ≥ t} W_s(ω)`. -/
def dualTailSum (W : Fin (n + 1) → Ω → ℝ) (t : Fin (n + 1)) (ω : Ω) : ℝ :=
  ∑ s : Fin (n + 1), if t ≤ s then W s ω else 0

/-- Adapted tail projection `w_t`:
- `w_0 := E[C_0 | F_0]`,
- `w_{t + 1} := E[C_{t + 1} | F_t]` for `t < n` (manifestly `F_t`-measurable everywhere!),
- `w_k := 0` for `k > n`. -/
noncomputable def dualProj (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (W : Fin (n + 1) → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  match k with
  | 0 => condExp P F 0 (dualTailSum W 0) ω
  | m + 1 =>
    if h : m < n then
      condExp P F (⟨m, h⟩ : Fin n).castSucc (dualTailSum W (⟨m, h⟩ : Fin n).succ) ω
    else 0

lemma dualProj_succ_measurable (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (W : Fin (n + 1) → Ω → ℝ) (t : Fin n) :
    F.IsMeasurable t.castSucc (dualProj P F W (t.val + 1)) := by
  have hfn : dualProj P F W (t.val + 1) =
      condExp P F t.castSucc (dualTailSum W t.succ) := by
    funext ω; unfold dualProj; simp only [t.isLt, ↓reduceDIte]
  rw [hfn]
  exact condExp_measurable P F t.castSucc _

/-- Single-step martingale jumping at step `t → t + 1` by `Z - E[Z | F_t]`, vanishing at `s = 0`. -/
private noncomputable def singleStepMartingale (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (t : Fin n) (Z : Ω → ℝ) (s : Fin (n + 1)) (ω : Ω) : ℝ :=
  if t.succ ≤ s then Z ω - condExp P F t.castSucc Z ω else 0

private lemma singleStepMartingale_zero (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (t : Fin n) (Z : Ω → ℝ) (ω : Ω) :
    singleStepMartingale P F t Z 0 ω = 0 := by
  unfold singleStepMartingale
  have hnot : ¬ (t.succ ≤ 0) := by
    change ¬ (t.val + 1 ≤ 0); omega
  simp [hnot]

omit [Fintype Ω] in
private lemma ind_isMeasurable (F : FiniteFiltration Ω n) {t : Fin (n + 1)} {A : Ω → Prop}
    (hA : F.IsMeasurableEvent t A) : F.IsMeasurable t (ind A) := by
  intro ω₁ ω₂ hrel
  unfold ind
  have hiff := hA ω₁ ω₂ hrel
  by_cases h : A ω₁
  · simp [h, hiff.mp h]
  · simp [h, mt hiff.mpr h]

private lemma singleStepMartingale_isMartingale (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (t : Fin n) {Z : Ω → ℝ} (hZ : F.IsMeasurable t.succ Z) :
    IsMartingale P F (singleStepMartingale P F t Z) := by
  refine ⟨fun s ω₁ ω₂ hrel => ?_, fun s A hA => ?_⟩
  · unfold singleStepMartingale
    by_cases hle : t.succ ≤ s
    · simp only [hle, ↓reduceIte]
      have hZ_eq := hZ ω₁ ω₂ (F.refines hle hrel)
      have hce_le : t.castSucc ≤ s := le_trans (le_of_lt t.castSucc_lt_succ) hle
      have hce_eq := condExp_measurable P F t.castSucc Z ω₁ ω₂ (F.refines hce_le hrel)
      rw [hZ_eq, hce_eq]
    · simp only [hle, ↓reduceIte]
  · by_cases hst : s = t
    · rw [hst] at hA ⊢
      have h1 : t.succ ≤ t.succ := le_rfl
      have h2 : ¬ (t.succ ≤ t.castSucc) := by change ¬ (t.val + 1 ≤ t.val); omega
      have hfn : (fun ω => ind A ω *
            (singleStepMartingale P F t Z t.succ ω - singleStepMartingale P F t Z t.castSucc ω)) =
          fun ω => ind A ω * Z ω - ind A ω * condExp P F t.castSucc Z ω := by
        funext ω; unfold singleStepMartingale; simp only [h1, h2, ↓reduceIte]; ring
      rw [hfn, P.expect_sub, expect_mul_condExp P F (ind_isMeasurable F hA) Z, sub_self]
    · have hfn : (fun ω => ind A ω *
            (singleStepMartingale P F t Z s.succ ω - singleStepMartingale P F t Z s.castSucc ω)) =
          fun _ => (0 : ℝ) := by
        funext ω; unfold singleStepMartingale
        have hne : s.val ≠ t.val := fun h => hst (Fin.ext h)
        have hiff : t.succ ≤ s.succ ↔ t.succ ≤ s.castSucc := by
          change t.val + 1 ≤ s.val + 1 ↔ t.val + 1 ≤ s.val; omega
        by_cases h : t.succ ≤ s.castSucc
        · simp [h, hiff.mpr h]
        · simp [h, mt hiff.mp h]
      rw [hfn, P.expect_const]

/-- **Lemma P3-3 (Martingale Orthogonality ⇒ `E[C_{t+1} | F_{t+1}] = E[C_{t+1} | F_t]` a.s.)**:
Whenever `W` is orthogonal to every martingale vanishing at `t = 0`, its tail projection
`E[C_{t+1} | F_{t+1}]` coincides a.s. with the `F_t`-measurable `dualProj P F W (t + 1)`! -/
lemma dualProj_eq_condExp_succ (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {W : Fin (n + 1) → Ω → ℝ}
    (horth : ∀ M : Fin (n + 1) → Ω → ℝ, IsMartingale P F M → (∀ ω, M 0 ω = 0) →
      P.expect (fun ω => ∑ s : Fin (n + 1), W s ω * M s ω) = 0)
    (t : Fin n) {ω : Ω} (hp : P.prob ω ≠ 0) :
    condExp P F t.succ (dualTailSum W t.succ) ω = dualProj P F W (t.val + 1) ω := by
  let A : Ω → Prop := fun ω' => F.rel t.succ ω ω'
  have hA : F.IsMeasurableEvent t.succ A := by
    intro ω₁ ω₂ hrel
    exact ⟨fun h => F.trans t.succ h hrel, fun h => F.trans t.succ h (F.symm t.succ hrel)⟩
  let Z : Ω → ℝ := ind A
  have hZ : F.IsMeasurable t.succ Z := ind_isMeasurable F hA
  have hM := singleStepMartingale_isMartingale P F t hZ
  have h0 := horth (singleStepMartingale P F t Z) hM (singleStepMartingale_zero P F t Z)
  have hsum_eq : (fun ω' => ∑ s : Fin (n + 1), W s ω' * singleStepMartingale P F t Z s ω') =
      fun ω' => dualTailSum W t.succ ω' * Z ω' -
        dualTailSum W t.succ ω' * condExp P F t.castSucc Z ω' := by
    funext ω'
    unfold singleStepMartingale dualTailSum
    have h1 : ∑ s : Fin (n + 1), W s ω' * (if t.succ ≤ s then Z ω' - condExp P F t.castSucc Z ω' else 0) =
        (∑ s : Fin (n + 1), if t.succ ≤ s then W s ω' else 0) * (Z ω' - condExp P F t.castSucc Z ω') := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs <;> ring
    rw [h1]; ring
  rw [hsum_eq, P.expect_sub] at h0
  have hce_swap :
      P.expect (fun ω' => dualTailSum W t.succ ω' * condExp P F t.castSucc Z ω') =
      P.expect (fun ω' => condExp P F t.castSucc (dualTailSum W t.succ) ω' * Z ω') := by
    have h1 := expect_mul_condExp P F (condExp_measurable P F t.castSucc Z) (dualTailSum W t.succ)
    have h2 := expect_mul_condExp P F (condExp_measurable P F t.castSucc (dualTailSum W t.succ)) Z
    have hsymm : ∀ f g : Ω → ℝ, P.expect (fun ω' => f ω' * g ω') = P.expect (fun ω' => g ω' * f ω') := by
      intro f g; congr 1; funext ω'; ring
    rw [hsymm (dualTailSum W t.succ) (condExp P F t.castSucc Z), ← h1,
      hsymm (condExp P F t.castSucc Z) (condExp P F t.castSucc (dualTailSum W t.succ)), h2]
  have heq_exp : P.expect (fun ω' => Z ω' * dualTailSum W t.succ ω') =
      P.expect (fun ω' => Z ω' * condExp P F t.castSucc (dualTailSum W t.succ) ω') := by
    have hcomm1 : P.expect (fun ω' => Z ω' * dualTailSum W t.succ ω') =
        P.expect (fun ω' => dualTailSum W t.succ ω' * Z ω') := by congr 1; funext ω'; ring
    have hcomm2 : P.expect (fun ω' => Z ω' * condExp P F t.castSucc (dualTailSum W t.succ) ω') =
        P.expect (fun ω' => condExp P F t.castSucc (dualTailSum W t.succ) ω' * Z ω') := by
      congr 1; funext ω'; ring
    linarith
  -- Evaluate both expectations over the atom `F.atom t.succ ω`!
  have hatom_eq : ∀ g : Ω → ℝ,
      P.expect (fun ω' => Z ω' * g ω') = ∑ ω' ∈ F.atom t.succ ω, P.prob ω' * g ω' := by
    intro g
    unfold FiniteProbSpace.expect FiniteFiltration.atom
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    dsimp only [Z, A, ind]
    by_cases h : F.rel t.succ ω ω' <;> simp [h]
  rw [hatom_eq, hatom_eq] at heq_exp
  have hrhs_const :
      ∑ ω' ∈ F.atom t.succ ω, P.prob ω' * condExp P F t.castSucc (dualTailSum W t.succ) ω' =
        atomProb P F t.succ ω * condExp P F t.castSucc (dualTailSum W t.succ) ω := by
    have hcongr :
        ∑ ω' ∈ F.atom t.succ ω, P.prob ω' * condExp P F t.castSucc (dualTailSum W t.succ) ω' =
        ∑ ω' ∈ F.atom t.succ ω, P.prob ω' * condExp P F t.castSucc (dualTailSum W t.succ) ω := by
      refine Finset.sum_congr rfl fun ω' hω' => ?_
      congr 1
      have hrel : F.rel t.succ ω ω' := by rw [FiniteFiltration.mem_atom] at hω'; exact hω'
      exact (condExp_measurable P F t.castSucc (dualTailSum W t.succ) ω ω'
        (F.refines (le_of_lt t.castSucc_lt_succ) hrel)).symm
    rw [hcongr, ← Finset.sum_mul]
    rfl
  rw [hrhs_const] at heq_exp
  have hap_pos : 0 < atomProb P F t.succ ω := by
    unfold atomProb
    have hp_pos : 0 < P.prob ω := lt_of_le_of_ne (P.prob_nonneg ω) (Ne.symm hp)
    exact lt_of_lt_of_le hp_pos
      (Finset.single_le_sum (fun ω' _ => P.prob_nonneg ω') (F.self_mem_atom t.succ ω))
  have hdp : dualProj P F W (t.val + 1) ω = condExp P F t.castSucc (dualTailSum W t.succ) ω := by
    unfold dualProj; simp only [t.isLt, ↓reduceDIte]
  rw [hdp]
  unfold condExp
  rw [heq_exp, mul_div_cancel_left₀ _ (ne_of_gt hap_pos)]
  rfl

/-- Unpinned orthogonality implies `w_0 = E[C_0 | F_0] = 0` a.s. -/
lemma dualProj_zero_eq_zero (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {W : Fin (n + 1) → Ω → ℝ}
    (horth : ∀ M : Fin (n + 1) → Ω → ℝ, IsMartingale P F M →
      P.expect (fun ω => ∑ s : Fin (n + 1), W s ω * M s ω) = 0)
    {ω : Ω} (_hp : P.prob ω ≠ 0) :
    dualProj P F W 0 ω = 0 := by
  let A : Ω → Prop := fun ω' => F.rel 0 ω ω'
  have hA : F.IsMeasurableEvent 0 A := fun ω₁ ω₂ hrel =>
    ⟨fun h => F.trans 0 h hrel, fun h => F.trans 0 h (F.symm 0 hrel)⟩
  let M : Fin (n + 1) → Ω → ℝ := fun _ => ind A
  have hM : IsMartingale P F M := by
    refine ⟨fun t ω₁ ω₂ hrel => ind_isMeasurable F hA ω₁ ω₂ (F.refines (Fin.zero_le t) hrel),
      fun t B _ => ?_⟩
    have hfn : (fun ω' => ind B ω' * (M t.succ ω' - M t.castSucc ω')) = fun _ => (0 : ℝ) := by
      funext ω'; simp [M]
    rw [hfn, P.expect_const]
  have h0 := horth M hM
  have hsum : (fun ω' => ∑ s : Fin (n + 1), W s ω' * M s ω') =
      fun ω' => ind A ω' * dualTailSum W 0 ω' := by
    funext ω'; unfold M dualTailSum
    rw [← Finset.sum_mul]
    have hcongr : ∑ s : Fin (n + 1), W s ω' = ∑ s : Fin (n + 1), if (0 : Fin (n + 1)) ≤ s then W s ω' else 0 := by
      refine Finset.sum_congr rfl fun s _ => by simp
    rw [hcongr]; ring
  rw [hsum] at h0
  have hatom : P.expect (fun ω' => ind A ω' * dualTailSum W 0 ω') =
      ∑ ω' ∈ F.atom 0 ω, P.prob ω' * dualTailSum W 0 ω' := by
    unfold FiniteProbSpace.expect FiniteFiltration.atom
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    dsimp only [A, ind]; by_cases h : F.rel 0 ω ω' <;> simp [h]
  rw [hatom] at h0
  unfold dualProj condExp
  rw [h0, zero_div]

omit [Fintype Ω] in
lemma dualTailSum_eq_add_succ (W : Fin (n + 1) → Ω → ℝ) (t : Fin n) (ω : Ω) :
    dualTailSum W t.castSucc ω = W t.castSucc ω + dualTailSum W t.succ ω := by
  unfold dualTailSum
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t.castSucc),
    ← Finset.add_sum_erase (s := Finset.univ)
      (f := fun s : Fin (n + 1) => if t.succ ≤ s then W s ω else 0) (Finset.mem_univ t.castSucc)]
  have h1 : t.castSucc ≤ t.castSucc := le_rfl
  have h2 : ¬ (t.succ ≤ t.castSucc) := by change ¬ (t.val + 1 ≤ t.val); omega
  simp only [h1, h2, ↓reduceIte, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun s hs => ?_
  have hne : s.val ≠ t.val := fun h => (Finset.mem_erase.mp hs).1 (Fin.ext h)
  have hiff : t.castSucc ≤ s ↔ t.succ ≤ s := by
    change t.val ≤ s.val ↔ t.val + 1 ≤ s.val; omega
  by_cases h : t.succ ≤ s
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

omit [Fintype Ω] in
lemma dualTailSum_last (W : Fin (n + 1) → Ω → ℝ) (ω : Ω) :
    dualTailSum W (Fin.last n) ω = W (Fin.last n) ω := by
  unfold dualTailSum
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last n))]
  simp only [le_refl, ↓reduceIte]
  have hrest : ∑ s ∈ Finset.univ.erase (Fin.last n),
      (if Fin.last n ≤ s then W s ω else 0) = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    have hne : s ≠ Fin.last n := (Finset.mem_erase.mp hs).1
    have hnot : ¬ (Fin.last n ≤ s) := by
      intro hle; apply hne; exact le_antisymm (Fin.le_last s) hle
    simp [hnot]
  rw [hrest, add_zero]

/-- Conditional expectation identity `E[W_t | F_t] = w_t - w_{t+1}` a.s. -/
lemma condExp_W_eq_dualProj_sub (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {W : Fin (n + 1) → Ω → ℝ}
    (horth : ∀ M : Fin (n + 1) → Ω → ℝ, IsMartingale P F M → (∀ ω, M 0 ω = 0) →
      P.expect (fun ω => ∑ s : Fin (n + 1), W s ω * M s ω) = 0)
    (t : Fin (n + 1)) {ω : Ω} (hp : P.prob ω ≠ 0) :
    condExp P F t (W t) ω = dualProj P F W t.val ω - dualProj P F W (t.val + 1) ω := by
  have hself : condExp P F t (dualTailSum W t) ω = dualProj P F W t.val ω := by
    cases ht : t.val with
    | zero =>
      have ht0 : t = 0 := Fin.ext ht
      rw [ht0]; rfl
    | succ m =>
      have hm : m < n := by omega
      let s : Fin n := ⟨m, hm⟩
      have hts : t = s.succ := Fin.ext (by simp [s, ht])
      rw [hts]
      exact dualProj_eq_condExp_succ P F horth s hp
  by_cases hlt : t.val < n
  · let s : Fin n := ⟨t.val, hlt⟩
    have hts : t = s.castSucc := Fin.ext rfl
    rw [hts] at hself ⊢
    have hsplit : dualTailSum W s.castSucc = fun ω' => W s.castSucc ω' + dualTailSum W s.succ ω' :=
      funext (dualTailSum_eq_add_succ W s)
    rw [hsplit, condExp_add] at hself
    have hnext : dualProj P F W (s.castSucc.val + 1) ω =
        condExp P F s.castSucc (dualTailSum W s.succ) ω := by
      unfold dualProj; simp only [Fin.val_castSucc, s.isLt, ↓reduceDIte]
    rw [hnext]; linarith
  · have htl : t = Fin.last n := by apply Fin.ext; change t.val = n; omega
    rw [htl] at hself ⊢
    have hlast_sum : dualTailSum W (Fin.last n) = W (Fin.last n) :=
      funext (dualTailSum_last W)
    rw [hlast_sum] at hself
    have hnext0 : dualProj P F W ((Fin.last n).val + 1) ω = 0 := by
      unfold dualProj; simp
    rw [hnext0, sub_zero, hself]

/-- Conditional Jensen inequality `|E[f | F_t]| ≤ E[|f| | F_t]`. -/
lemma abs_condExp_le (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (t : Fin (n + 1)) (f : Ω → ℝ) (ω : Ω) :
    |condExp P F t f ω| ≤ condExp P F t (fun ω' => |f ω'|) ω := by
  unfold condExp
  have hap_nonneg : 0 ≤ atomProb P F t ω :=
    Finset.sum_nonneg fun ω' _ => P.prob_nonneg ω'
  rw [abs_div, abs_of_nonneg hap_nonneg]
  refine div_le_div_of_nonneg_right ?_ hap_nonneg
  calc
    |∑ ω' ∈ F.atom t ω, P.prob ω' * f ω'|
        ≤ ∑ ω' ∈ F.atom t ω, |P.prob ω' * f ω'| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ω' ∈ F.atom t ω, P.prob ω' * |f ω'| := by
          refine Finset.sum_congr rfl fun ω' _ => ?_
          rw [abs_mul, abs_of_nonneg (P.prob_nonneg ω')]

/-- Pointwise `ℓ_1` contraction property `|w_t - w_{t+1}| + |w_{t+1}| ≤ 1` a.s. -/
lemma dualProj_l1_bound (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {W : Fin (n + 1) → Ω → ℝ}
    (hW_l1 : ∀ ω, P.prob ω ≠ 0 → ∑ s : Fin (n + 1), |W s ω| ≤ 1)
    (horth : ∀ M : Fin (n + 1) → Ω → ℝ, IsMartingale P F M → (∀ ω, M 0 ω = 0) →
      P.expect (fun ω => ∑ s : Fin (n + 1), W s ω * M s ω) = 0)
    (t : Fin (n + 1)) {ω : Ω} (hp : P.prob ω ≠ 0) :
    |dualProj P F W t.val ω - dualProj P F W (t.val + 1) ω| +
      |dualProj P F W (t.val + 1) ω| ≤ 1 := by
  rw [← condExp_W_eq_dualProj_sub P F horth t hp]
  have h1 := abs_condExp_le P F t (W t) ω
  by_cases hlt : t.val < n
  · let s : Fin n := ⟨t.val, hlt⟩
    have hts : t = s.castSucc := Fin.ext rfl
    rw [hts] at h1 ⊢
    have hnext : dualProj P F W (s.castSucc.val + 1) ω =
        condExp P F s.castSucc (dualTailSum W s.succ) ω := by
      unfold dualProj; simp only [Fin.val_castSucc, s.isLt, ↓reduceDIte]
    rw [hnext]
    have h2 := abs_condExp_le P F s.castSucc (dualTailSum W s.succ) ω
    have hpt : ∀ ω', P.prob ω' ≠ 0 → |W s.castSucc ω'| + |dualTailSum W s.succ ω'| ≤ 1 := by
      intro ω' hp'
      have htail : |dualTailSum W s.succ ω'| ≤
          ∑ r ∈ Finset.univ.erase s.castSucc, |W r ω'| := by
        unfold dualTailSum
        calc
          |∑ r : Fin (n + 1), if s.succ ≤ r then W r ω' else 0|
              ≤ ∑ r : Fin (n + 1), |if s.succ ≤ r then W r ω' else 0| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ r ∈ Finset.univ.erase s.castSucc, |if s.succ ≤ r then W r ω' else 0| := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s.castSucc)]
                have hnot : ¬ (s.succ ≤ s.castSucc) := by change ¬ (s.val + 1 ≤ s.val); omega
                simp [hnot]
          _ ≤ ∑ r ∈ Finset.univ.erase s.castSucc, |W r ω'| := by
                refine Finset.sum_le_sum fun r _ => ?_
                split_ifs <;> simp
      have htot := hW_l1 ω' hp'
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s.castSucc)] at htot
      linarith
    have hce_le : condExp P F s.castSucc (fun ω' => |W s.castSucc ω'| + |dualTailSum W s.succ ω'|) ω ≤ 1 := by
      have hap_pos : 0 < atomProb P F s.castSucc ω := by
        unfold atomProb
        have hp_pos : 0 < P.prob ω := lt_of_le_of_ne (P.prob_nonneg ω) (Ne.symm hp)
        exact lt_of_lt_of_le hp_pos
          (Finset.single_le_sum (fun ω' _ => P.prob_nonneg ω') (F.self_mem_atom s.castSucc ω))
      unfold condExp
      rw [div_le_one hap_pos]
      unfold atomProb
      refine Finset.sum_le_sum fun ω' _ => ?_
      by_cases hp' : P.prob ω' = 0
      · simp [hp']
      · calc
          P.prob ω' * (|W s.castSucc ω'| + |dualTailSum W s.succ ω'|)
              ≤ P.prob ω' * 1 := mul_le_mul_of_nonneg_left (hpt ω' hp') (P.prob_nonneg ω')
          _ = P.prob ω' := mul_one _
    rw [condExp_add] at hce_le
    linarith
  · have htl : t = Fin.last n := by apply Fin.ext; change t.val = n; omega
    rw [htl] at h1 ⊢
    have hnext0 : dualProj P F W ((Fin.last n).val + 1) ω = 0 := by unfold dualProj; simp
    rw [hnext0, abs_zero, add_zero]
    have hce_le : condExp P F (Fin.last n) (fun ω' => |W (Fin.last n) ω'|) ω ≤ 1 := by
      have hap_pos : 0 < atomProb P F (Fin.last n) ω := by
        unfold atomProb
        have hp_pos : 0 < P.prob ω := lt_of_le_of_ne (P.prob_nonneg ω) (Ne.symm hp)
        exact lt_of_lt_of_le hp_pos
          (Finset.single_le_sum (fun ω' _ => P.prob_nonneg ω') (F.self_mem_atom (Fin.last n) ω))
      unfold condExp
      rw [div_le_one hap_pos]
      unfold atomProb
      refine Finset.sum_le_sum fun ω' _ => ?_
      by_cases hp' : P.prob ω' = 0
      · simp [hp']
      · have hle1 : |W (Fin.last n) ω'| ≤ 1 :=
          le_trans (Finset.single_le_sum (f := fun r : Fin (n + 1) => |W r ω'|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ (Fin.last n))) (hW_l1 ω' hp')
        calc
          P.prob ω' * |W (Fin.last n) ω'| ≤ P.prob ω' * 1 := mul_le_mul_of_nonneg_left hle1 (P.prob_nonneg ω')
          _ = P.prob ω' := mul_one _
    linarith

/-- **Core Dual Backward Induction Claim (Theorem P3-1 Engine)**:
For every `k ∈ {1, ..., n}`,
`∑_{t = n - k}^n E[(w_t - w_{t+1})_+ N_t] ≤ E[g_k(w_{n - k}) N_{n - k}]`,
where `g_k(u) = α_k + (1 / 2) u + β_k |u|`. -/
theorem op1prime_dual_backward_induction (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {X : Fin (n + 1) → Ω → ℝ} (hadapt : F.IsAdapted X)
    {W : Fin (n + 1) → Ω → ℝ}
    (hW_l1 : ∀ ω, P.prob ω ≠ 0 → ∑ s : Fin (n + 1), |W s ω| ≤ 1)
    (horth : ∀ M : Fin (n + 1) → Ω → ℝ, IsMartingale P F M → (∀ ω, M 0 ω = 0) →
      P.expect (fun ω => ∑ s : Fin (n + 1), W s ω * M s ω) = 0) :
    ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∑ t : Fin (n + 1),
        (if n - k ≤ t.val then
          P.expect (fun ω =>
            max (dualProj P F W t.val ω - dualProj P F W (t.val + 1) ω) 0 *
              snellSpreadMartingale P F X t ω)
        else 0) ≤
      P.expect (fun ω =>
        (alphaSeq k + 1 / 2 * dualProj P F W (n - k) ω +
          betaSeq k * |dualProj P F W (n - k) ω|) *
        snellSpreadMartingale P F X ⟨n - k, by omega⟩ ω) := by
  let w := dualProj P F W
  let N := snellSpreadMartingale P F X
  have hN_mart : IsMartingale P F N := snellSpreadMartingale_isMartingale P F hadapt
  have hN_cond := (isMartingale_iff_condExp P F N).mp hN_mart
  intro k hk1 hkn
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · -- Base case `k = 1`: uses `N_n = N_{n-1}` a.s. and `dual_bellman_terminal`!
      subst hm0
      have hn1 : 1 ≤ n := by omega
      let lastStep : Fin n := ⟨n - 1, by omega⟩
      have hlast_cast : lastStep.castSucc = ⟨n - 1, by omega⟩ := Fin.ext rfl
      have hlast_succ : lastStep.succ = Fin.last n := by apply Fin.ext; change n - 1 + 1 = n; omega
      have hne_pair : lastStep.castSucc ≠ Fin.last n := by
        intro h; have : n - 1 = n := congrArg Fin.val h; omega
      -- Only `t = lastStep.castSucc` (`n - 1`) and `t = Fin.last n` (`n`) satisfy `n - 1 ≤ t.val`!
      have hsum_pair :
          ∑ t : Fin (n + 1),
            (if n - 1 ≤ t.val then
              P.expect (fun ω => max (w t.val ω - w (t.val + 1) ω) 0 * N t ω)
            else 0) =
          P.expect (fun ω => max (w (n - 1) ω - w n ω) 0 * N lastStep.castSucc ω) +
          P.expect (fun ω => max (w n ω - w (n + 1) ω) 0 * N (Fin.last n) ω) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lastStep.castSucc)]
        have hmem_last : Fin.last n ∈ Finset.univ.erase lastStep.castSucc :=
          Finset.mem_erase.mpr ⟨hne_pair.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hmem_last]
        have hrest : ∑ t ∈ (Finset.univ.erase lastStep.castSucc).erase (Fin.last n),
            (if n - 1 ≤ t.val then
              P.expect (fun ω => max (w t.val ω - w (t.val + 1) ω) 0 * N t ω)
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun t ht => ?_
          have hne1 : t ≠ Fin.last n := (Finset.mem_erase.mp ht).1
          have hne2 : t ≠ lastStep.castSucc := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          have hnot : ¬ (n - 1 ≤ t.val) := by
            intro hge
            have hlt_n : t.val < n := lt_of_le_of_ne (Nat.le_of_lt_succ t.isLt)
              (fun h => hne1 (Fin.ext h))
            apply hne2; apply Fin.ext; change t.val = n - 1; omega
          simp [hnot]
        rw [hrest, add_zero]
        have hcond1 : n - 1 ≤ lastStep.castSucc.val := le_rfl
        have hcond2 : n - 1 ≤ (Fin.last n).val := by change n - 1 ≤ n; omega
        have hv1 : lastStep.castSucc.val = n - 1 := rfl
        have hv2 : n - 1 + 1 = n := by omega
        have hv3 : (Fin.last n).val = n := rfl
        simp only [hcond1, hcond2, ↓reduceIte]
        rw [hv1, hv2, hv3]
      rw [hsum_pair, ← P.expect_add]
      refine P.expect_mono_ae fun ω hp => ?_
      have hN_eq : N (Fin.last n) ω = N lastStep.castSucc ω :=
        snellSpreadMartingale_last_eq_prev P F hadapt hn1 hp
      have hN_nonneg : 0 ≤ N lastStep.castSucc ω :=
        snellSpreadMartingale_nonneg P F hadapt lastStep.castSucc hp
      have hwn1 : w (n + 1) ω = 0 := by unfold w dualProj; simp
      have hl1 : |w (n - 1) ω - w n ω| + |w n ω| ≤ 1 := by
        have h := dualProj_l1_bound P F hW_l1 horth lastStep.castSucc hp
        have hv1 : lastStep.castSucc.val = n - 1 := rfl
        have hv2 : n - 1 + 1 = n := by omega
        rw [hv1, hv2] at h
        exact h
      have hbell := dual_bellman_terminal hl1
      rw [hN_eq, hwn1, sub_zero, alphaSeq_one, betaSeq_one, zero_mul, add_zero, ← add_mul]
      exact mul_le_mul_of_nonneg_right hbell hN_nonneg
    · -- Inductive step `m → m + 1` (`1 ≤ m`, `m + 1 ≤ n`): let `r = n - (m + 1)`
      have hm1 : 1 ≤ m := by omega
      have hmn : m ≤ n := by omega
      have hih := ih hm1 hmn
      let r : Fin n := ⟨n - (m + 1), by omega⟩
      have hr_cast : r.castSucc = ⟨n - (m + 1), by omega⟩ := Fin.ext rfl
      have hr_succ : r.succ = ⟨n - m, by omega⟩ := by apply Fin.ext; change n - (m + 1) + 1 = n - m; omega
      -- Split `∑_{t ≥ n - (m + 1)}` into `t = r.castSucc` plus `∑_{t ≥ n - m}`
      have hsplit :
          ∑ t : Fin (n + 1),
            (if n - (m + 1) ≤ t.val then
              P.expect (fun ω => max (w t.val ω - w (t.val + 1) ω) 0 * N t ω)
            else 0) =
          P.expect (fun ω => max (w r.val ω - w (r.val + 1) ω) 0 * N r.castSucc ω) +
          ∑ t : Fin (n + 1),
            (if n - m ≤ t.val then
              P.expect (fun ω => max (w t.val ω - w (t.val + 1) ω) 0 * N t ω)
            else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r.castSucc),
          ← Finset.add_sum_erase (s := Finset.univ)
            (f := fun t : Fin (n + 1) =>
              if n - m ≤ t.val then P.expect (fun ω => max (w t.val ω - w (t.val + 1) ω) 0 * N t ω) else 0)
            (Finset.mem_univ r.castSucc)]
        have h1 : n - (m + 1) ≤ r.castSucc.val := le_rfl
        have h2 : ¬ (n - m ≤ r.castSucc.val) := by change ¬ (n - m ≤ n - (m + 1)); omega
        simp only [h1, h2, ↓reduceIte, zero_add]
        rw [Fin.val_castSucc]
        congr 1
        refine Finset.sum_congr rfl fun t ht => ?_
        have hne : t.val ≠ n - (m + 1) := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
        have hiff : n - (m + 1) ≤ t.val ↔ n - m ≤ t.val := by omega
        by_cases h : n - m ≤ t.val
        · simp [h, hiff.mpr h]
        · simp [h, mt hiff.mp h]
      -- Martingale telescoping: `E[g_m(w_{r+1}) N_{r+1}] = E[g_m(w_{r+1}) N_r]` since `w_{r+1}` is `F_r`-measurable!
      have htele :
          P.expect (fun ω =>
            (alphaSeq m + 1 / 2 * w (n - m) ω + betaSeq m * |w (n - m) ω|) * N ⟨n - m, by omega⟩ ω) =
          P.expect (fun ω =>
            (alphaSeq m + 1 / 2 * w (r.val + 1) ω + betaSeq m * |w (r.val + 1) ω|) * N r.castSucc ω) := by
        have hnm_eq : n - m = r.val + 1 := by change n - m = n - (m + 1) + 1; omega
        rw [← hr_succ]
        simp only [hnm_eq]
        have hg_meas : F.IsMeasurable r.castSucc
            (fun ω => alphaSeq m + 1 / 2 * w (r.val + 1) ω + betaSeq m * |w (r.val + 1) ω|) := by
          intro ω₁ ω₂ hrel
          have hw_eq := dualProj_succ_measurable P F W r ω₁ ω₂ hrel
          dsimp only [w]; rw [hw_eq]
        rw [← expect_mul_condExp P F hg_meas (N r.succ)]
        refine P.expect_congr_ae fun ω hp => ?_
        rw [hN_cond.2 r ω hp]
      -- Combine with `dual_bellman_step`!
      rw [hsplit]
      calc
        P.expect (fun ω => max (w r.val ω - w (r.val + 1) ω) 0 * N r.castSucc ω) +
          ∑ t : Fin (n + 1),
            (if n - m ≤ t.val then
              P.expect (fun ω => max (w t.val ω - w (t.val + 1) ω) 0 * N t ω)
            else 0)
            ≤ P.expect (fun ω => max (w r.val ω - w (r.val + 1) ω) 0 * N r.castSucc ω) +
              P.expect (fun ω =>
                (alphaSeq m + 1 / 2 * w (r.val + 1) ω + betaSeq m * |w (r.val + 1) ω|) * N r.castSucc ω) := by
              linarith [hih, htele]
        _ = P.expect (fun ω =>
              (max (w r.val ω - w (r.val + 1) ω) 0 +
                (alphaSeq m + 1 / 2 * w (r.val + 1) ω + betaSeq m * |w (r.val + 1) ω|)) *
              N r.castSucc ω) := by
              rw [← P.expect_add]; congr 1; funext ω; ring
        _ ≤ P.expect (fun ω =>
              (alphaSeq (m + 1) + 1 / 2 * w (n - (m + 1)) ω +
                betaSeq (m + 1) * |w (n - (m + 1)) ω|) *
              N ⟨n - (m + 1), by omega⟩ ω) := by
              refine P.expect_mono_ae fun ω hp => ?_
              have hN_nonneg : 0 ≤ N r.castSucc ω :=
                snellSpreadMartingale_nonneg P F hadapt r.castSucc hp
              have hl1 : |w r.val ω - w (r.val + 1) ω| + |w (r.val + 1) ω| ≤ 1 := by
                have h := dualProj_l1_bound P F hW_l1 horth r.castSucc hp
                simpa only [Fin.val_castSucc] using h
              have hbell := dual_bellman_step hl1 (betaSeq_nonneg hm1) (betaSeq_le_half hm1)
              rw [alphaSeq_succ hm1, betaSeq_succ]
              have hcoeff :
                  max (w r.val ω - w (r.val + 1) ω) 0 +
                    (alphaSeq m + 1 / 2 * w (r.val + 1) ω + betaSeq m * |w (r.val + 1) ω|) ≤
                  alphaSeq m + (1 + 2 * betaSeq m) / 4 + 1 / 2 * w r.val ω +
                    (1 - 2 * betaSeq m) / 4 * |w r.val ω| := by linarith
              exact mul_le_mul_of_nonneg_right hcoeff hN_nonneg

/-- Helper identity: for any adapted `Y`, `E[∑_t W_t Y_t] = ∑_t E[(w_t - w_{t+1}) Y_t]`. -/
private lemma expect_dual_pairing_eq_proj (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {Y : Fin (n + 1) → Ω → ℝ} (hY : F.IsAdapted Y)
    {W : Fin (n + 1) → Ω → ℝ}
    (horth : ∀ M : Fin (n + 1) → Ω → ℝ, IsMartingale P F M → (∀ ω, M 0 ω = 0) →
      P.expect (fun ω => ∑ s : Fin (n + 1), W s ω * M s ω) = 0) :
    P.expect (fun ω => ∑ t : Fin (n + 1), W t ω * Y t ω) =
      ∑ t : Fin (n + 1), P.expect (fun ω =>
        (dualProj P F W t.val ω - dualProj P F W (t.val + 1) ω) * Y t ω) := by
  rw [P.expect_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hcomm : P.expect (fun ω => W t ω * Y t ω) = P.expect (fun ω => Y t ω * W t ω) := by
    congr 1; funext ω; ring
  rw [hcomm, ← expect_mul_condExp P F (hY t) (W t)]
  refine P.expect_congr_ae fun ω hp => ?_
  rw [condExp_W_eq_dualProj_sub P F horth t hp]
  ring

/-- **OP1' — Theorem P3-1 (Universal Dual Upper Bound for `Φ_Osc(n)` and `Φ_gen(n)`)**:
For EVERY horizon `n ≥ 1`, adapted process `X`, and feasible unpinned dual `W`
(`∑ |W_t| ≤ 1`, orthogonal to all martingales `M`),
`E[∑_t W_t X_t] ≤ α_n * (E[S_0] - E[L_0]) = α_n * Osc(X)`. -/
theorem op1prime_dual_osc_upper (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {X : Fin (n + 1) → Ω → ℝ} (hadapt : F.IsAdapted X) (hn : 1 ≤ n)
    {W : Fin (n + 1) → Ω → ℝ}
    (hW_l1 : ∀ ω, P.prob ω ≠ 0 → ∑ s : Fin (n + 1), |W s ω| ≤ 1)
    (horth : ∀ M : Fin (n + 1) → Ω → ℝ, IsMartingale P F M →
      P.expect (fun ω => ∑ s : Fin (n + 1), W s ω * M s ω) = 0) :
    P.expect (fun ω => ∑ t : Fin (n + 1), W t ω * X t ω) ≤
      alphaSeq n * (P.expect (snell P F X 0) - P.expect (lowerSnell P F X 0)) := by
  have horth0 : ∀ M, IsMartingale P F M → (∀ ω, M 0 ω = 0) →
      P.expect (fun ω => ∑ s : Fin (n + 1), W s ω * M s ω) = 0 := fun M hM _ => horth M hM
  let ML := doobMartingale P F (lowerSnell P F X)
  have hML : IsMartingale P F ML := doobMartingale_isMartingale P F (lowerSnell_adapted P F hadapt)
  have hsub : P.expect (fun ω => ∑ t : Fin (n + 1), W t ω * X t ω) =
      P.expect (fun ω => ∑ t : Fin (n + 1), W t ω * (X t ω - ML t ω)) := by
    have hML0 := horth ML hML
    have hfn : (fun ω => ∑ t : Fin (n + 1), W t ω * (X t ω - ML t ω)) =
        fun ω => (∑ t : Fin (n + 1), W t ω * X t ω) - ∑ t : Fin (n + 1), W t ω * ML t ω := by
      funext ω; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hfn, P.expect_sub, hML0, sub_zero]
  have hY_adapt : F.IsAdapted (fun t ω => X t ω - ML t ω) := fun t ω₁ ω₂ hrel => by
    dsimp only; rw [hadapt t ω₁ ω₂ hrel, hML.1 t ω₁ ω₂ hrel]
  rw [hsub, expect_dual_pairing_eq_proj P F hY_adapt horth0]
  have hle_pos :
      ∑ t : Fin (n + 1), P.expect (fun ω =>
        (dualProj P F W t.val ω - dualProj P F W (t.val + 1) ω) * (X t ω - ML t ω)) ≤
      ∑ t : Fin (n + 1), P.expect (fun ω =>
        max (dualProj P F W t.val ω - dualProj P F W (t.val + 1) ω) 0 *
          snellSpreadMartingale P F X t ω) := by
    refine Finset.sum_le_sum fun t _ => P.expect_mono_ae fun ω hp => ?_
    have hlo : 0 ≤ X t ω - ML t ω := by
      linarith [doobMartingale_lowerSnell_le P F hadapt t ω hp]
    have hhi : X t ω - ML t ω ≤ snellSpreadMartingale P F X t ω := by
      unfold snellSpreadMartingale
      linarith [doobMartingale_snell_ge P F hadapt t ω hp]
    have hmax : dualProj P F W t.val ω - dualProj P F W (t.val + 1) ω ≤
        max (dualProj P F W t.val ω - dualProj P F W (t.val + 1) ω) 0 := le_max_left _ _
    have hmax0 : 0 ≤ max (dualProj P F W t.val ω - dualProj P F W (t.val + 1) ω) 0 := le_max_right _ _
    calc
      (dualProj P F W t.val ω - dualProj P F W (t.val + 1) ω) * (X t ω - ML t ω)
          ≤ max (dualProj P F W t.val ω - dualProj P F W (t.val + 1) ω) 0 * (X t ω - ML t ω) :=
            mul_le_mul_of_nonneg_right hmax hlo
      _ ≤ max (dualProj P F W t.val ω - dualProj P F W (t.val + 1) ω) 0 *
            snellSpreadMartingale P F X t ω :=
            mul_le_mul_of_nonneg_left hhi hmax0
  have hbi := op1prime_dual_backward_induction P F hadapt hW_l1 horth0 n hn le_rfl
  simp only [Nat.sub_self, Nat.zero_le, ↓reduceIte] at hbi
  have hrhs :
      P.expect (fun ω =>
        (alphaSeq n + 1 / 2 * dualProj P F W 0 ω + betaSeq n * |dualProj P F W 0 ω|) *
          snellSpreadMartingale P F X ⟨0, by omega⟩ ω) =
      alphaSeq n * (P.expect (snell P F X 0) - P.expect (lowerSnell P F X 0)) := by
    have hcongr :
        P.expect (fun ω =>
          (alphaSeq n + 1 / 2 * dualProj P F W 0 ω + betaSeq n * |dualProj P F W 0 ω|) *
            snellSpreadMartingale P F X ⟨0, by omega⟩ ω) =
        P.expect (fun ω => alphaSeq n * snellSpreadMartingale P F X 0 ω) := by
      refine P.expect_congr_ae fun ω hp => ?_
      rw [dualProj_zero_eq_zero P F horth hp]; simp
    rw [hcongr, P.expect_const_mul, snellSpreadMartingale_expect P F hadapt 0]
  linarith

/-- **OP1' — Theorem P3-1 (Universal Dual Upper Bound for `Φ_triv(n)`, `n ≥ 2`)**:
When `F_0` is trivial and `∀ τ, |E[X_τ] - E[X_0]| ≤ ε`, EVERY feasible unpinned dual `W` satisfies
`E[∑_t W_t X_t] ≤ (2 * α_{n-1} + β_{n-1}) * ε`. -/
theorem op1prime_dual_triv_upper (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {X : Fin (n + 1) → Ω → ℝ} (hadapt : F.IsAdapted X) (hn : 2 ≤ n)
    (htriv : ∀ ω₁ ω₂, F.rel 0 ω₁ ω₂) {ε : ℝ}
    (hgap : ∀ τ : StoppingTime F, |P.expect (τ.stoppedValue X) - P.expect (X 0)| ≤ ε)
    {W : Fin (n + 1) → Ω → ℝ}
    (hW_l1 : ∀ ω, P.prob ω ≠ 0 → ∑ s : Fin (n + 1), |W s ω| ≤ 1)
    (horth : ∀ M : Fin (n + 1) → Ω → ℝ, IsMartingale P F M →
      P.expect (fun ω => ∑ s : Fin (n + 1), W s ω * M s ω) = 0) :
    P.expect (fun ω => ∑ t : Fin (n + 1), W t ω * X t ω) ≤
      (2 * alphaSeq (n - 1) + betaSeq (n - 1)) * ε := by
  have horth0 : ∀ M, IsMartingale P F M → (∀ ω, M 0 ω = 0) →
      P.expect (fun ω => ∑ s : Fin (n + 1), W s ω * M s ω) = 0 := fun M hM _ => horth M hM
  let ML := doobMartingale P F (lowerSnell P F X)
  have hML : IsMartingale P F ML := doobMartingale_isMartingale P F (lowerSnell_adapted P F hadapt)
  have hsub : P.expect (fun ω => ∑ t : Fin (n + 1), W t ω * X t ω) =
      P.expect (fun ω => ∑ t : Fin (n + 1), W t ω * (X t ω - ML t ω)) := by
    have hML0 := horth ML hML
    have hfn : (fun ω => ∑ t : Fin (n + 1), W t ω * (X t ω - ML t ω)) =
        fun ω => (∑ t : Fin (n + 1), W t ω * X t ω) - ∑ t : Fin (n + 1), W t ω * ML t ω := by
      funext ω; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hfn, P.expect_sub, hML0, sub_zero]
  have hY_adapt : F.IsAdapted (fun t ω => X t ω - ML t ω) := fun t ω₁ ω₂ hrel => by
    dsimp only; rw [hadapt t ω₁ ω₂ hrel, hML.1 t ω₁ ω₂ hrel]
  rw [hsub, expect_dual_pairing_eq_proj P F hY_adapt horth0]
  -- Split off `t = 0` (kept exact!) and bound `t ≥ 1` by backward induction at `k = n - 1`!
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
  have hrest_le :
      ∑ t ∈ Finset.univ.erase (0 : Fin (n + 1)), P.expect (fun ω =>
        (dualProj P F W t.val ω - dualProj P F W (t.val + 1) ω) * (X t ω - ML t ω)) ≤
      ∑ t : Fin (n + 1),
        (if n - (n - 1) ≤ t.val then
          P.expect (fun ω =>
            max (dualProj P F W t.val ω - dualProj P F W (t.val + 1) ω) 0 *
              snellSpreadMartingale P F X t ω)
        else 0) := by
    rw [← Finset.add_sum_erase (s := Finset.univ) (a := (0 : Fin (n + 1))) _ (Finset.mem_univ _)]
    have h0cond : ¬ (n - (n - 1) ≤ (0 : Fin (n + 1)).val) := by change ¬ (n - (n - 1) ≤ 0); omega
    simp only [h0cond, ↓reduceIte, zero_add]
    refine Finset.sum_le_sum fun t ht => ?_
    have ht_pos : n - (n - 1) ≤ t.val := by
      have hne : t.val ≠ 0 := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
      omega
    simp only [ht_pos, ↓reduceIte]
    refine P.expect_mono_ae fun ω hp => ?_
    have hlo : 0 ≤ X t ω - ML t ω := by linarith [doobMartingale_lowerSnell_le P F hadapt t ω hp]
    have hhi : X t ω - ML t ω ≤ snellSpreadMartingale P F X t ω := by
      unfold snellSpreadMartingale; linarith [doobMartingale_snell_ge P F hadapt t ω hp]
    calc
      (dualProj P F W t.val ω - dualProj P F W (t.val + 1) ω) * (X t ω - ML t ω)
          ≤ max (dualProj P F W t.val ω - dualProj P F W (t.val + 1) ω) 0 * (X t ω - ML t ω) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hlo
      _ ≤ max (dualProj P F W t.val ω - dualProj P F W (t.val + 1) ω) 0 *
            snellSpreadMartingale P F X t ω :=
            mul_le_mul_of_nonneg_left hhi (le_max_right _ _)
  have hbi := op1prime_dual_backward_induction P F hadapt hW_l1 horth0 (n - 1) (by omega) (by omega)
  have hnm1 : n - (n - 1) = 1 := by omega
  let t0 : Fin n := ⟨0, by omega⟩
  have h1_succ : t0.succ = ⟨n - (n - 1), by omega⟩ := by apply Fin.ext; simp [t0, hnm1]
  -- Martingale telescoping at step `0 → 1`: `E[g_{n-1}(w_1) N_1] = E[g_{n-1}(w_1) N_0]`!
  have htele0 :
      P.expect (fun ω =>
        (alphaSeq (n - 1) + 1 / 2 * dualProj P F W (n - (n - 1)) ω +
          betaSeq (n - 1) * |dualProj P F W (n - (n - 1)) ω|) *
          snellSpreadMartingale P F X ⟨n - (n - 1), by omega⟩ ω) =
      P.expect (fun ω =>
        (alphaSeq (n - 1) + 1 / 2 * dualProj P F W 1 ω +
          betaSeq (n - 1) * |dualProj P F W 1 ω|) *
          snellSpreadMartingale P F X 0 ω) := by
    rw [← h1_succ]
    simp only [hnm1]
    have hg_meas : F.IsMeasurable t0.castSucc
        (fun ω => alphaSeq (n - 1) + 1 / 2 * dualProj P F W 1 ω + betaSeq (n - 1) * |dualProj P F W 1 ω|) := by
      intro ω₁ ω₂ hrel
      have hw1 := dualProj_succ_measurable P F W t0 ω₁ ω₂ hrel
      dsimp only; rw [hw1]
    have hN_cond := (isMartingale_iff_condExp P F (snellSpreadMartingale P F X)).mp
      (snellSpreadMartingale_isMartingale P F hadapt)
    rw [← expect_mul_condExp P F hg_meas (snellSpreadMartingale P F X t0.succ)]
    refine P.expect_congr_ae fun ω hp => ?_
    rw [hN_cond.2 t0 ω hp]
    rfl
  -- Combine `t = 0` and `t ≥ 1` using trivial `F_0` (everything at `t = 0` is deterministic!)
  -- Pick a positive-probability outcome `ω₀` to read off the constant `F_0`-values `γ_+, γ_-, w_1`!
  have hpos_ex : ∃ ω₀ : Ω, P.prob ω₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ ω : Ω, P.prob ω = 0 := Finset.sum_eq_zero fun ω _ => hall ω
    linarith [P.prob_sum]
  rcases hpos_ex with ⟨ω₀, hω₀⟩
  let gPlus : ℝ := snell P F X 0 ω₀ - X 0 ω₀
  let gMinus : ℝ := X 0 ω₀ - lowerSnell P F X 0 ω₀
  let w1 : ℝ := dualProj P F W 1 ω₀
  have hgP_nonneg : 0 ≤ gPlus := by dsimp only [gPlus]; linarith [snell_ge P F X 0 ω₀]
  have hgM_nonneg : 0 ≤ gMinus := by dsimp only [gMinus]; linarith [lowerSnell_le P F X 0 ω₀]
  have hS0_const : ∀ ω, snell P F X 0 ω = snell P F X 0 ω₀ := fun ω =>
    snell_adapted P F hadapt 0 ω ω₀ (htriv ω ω₀)
  have hL0_const : ∀ ω, lowerSnell P F X 0 ω = lowerSnell P F X 0 ω₀ := fun ω =>
    lowerSnell_adapted P F hadapt 0 ω ω₀ (htriv ω ω₀)
  have hX0_const : ∀ ω, X 0 ω = X 0 ω₀ := fun ω => hadapt 0 ω ω₀ (htriv ω ω₀)
  have hw1_const : ∀ ω, dualProj P F W 1 ω = w1 := fun ω =>
    dualProj_succ_measurable P F W t0 ω ω₀ (htriv ω ω₀)
  have hgP_le : gPlus ≤ ε := by
    have h1 := (abs_le.mp (hgap (optimalStoppingTime P F hadapt))).2
    rw [expect_stoppedValue_optimalStoppingTime P F hadapt] at h1
    have hES : P.expect (snell P F X 0) = snell P F X 0 ω₀ := by
      rw [show snell P F X 0 = fun _ => snell P F X 0 ω₀ from funext hS0_const, P.expect_const]
    have hEX : P.expect (X 0) = X 0 ω₀ := by
      rw [show X 0 = fun _ => X 0 ω₀ from funext hX0_const, P.expect_const]
    dsimp only [gPlus]; linarith
  have hgM_le : gMinus ≤ ε := by
    rcases exists_minimizing_stoppingTime P F hadapt with ⟨τ_min, hτ_min⟩
    have h1 := (abs_le.mp (hgap τ_min)).1
    rw [hτ_min] at h1
    have hEL : P.expect (lowerSnell P F X 0) = lowerSnell P F X 0 ω₀ := by
      rw [show lowerSnell P F X 0 = fun _ => lowerSnell P F X 0 ω₀ from funext hL0_const, P.expect_const]
    have hEX : P.expect (X 0) = X 0 ω₀ := by
      rw [show X 0 = fun _ => X 0 ω₀ from funext hX0_const, P.expect_const]
    dsimp only [gMinus]; linarith
  have hw1_abs : |w1| ≤ 1 / 2 := by
    have h0 := dualProj_zero_eq_zero P F horth hω₀
    have hl1 := dualProj_l1_bound P F hW_l1 horth0 0 hω₀
    simp only [Fin.val_zero, zero_add] at hl1
    rw [h0, zero_sub, abs_neg] at hl1
    dsimp only [w1]; linarith
  have ht0_eval :
      P.expect (fun ω => (dualProj P F W 0 ω - dualProj P F W 1 ω) * (X 0 ω - ML 0 ω)) =
        -w1 * gMinus := by
    have hcongr :
        P.expect (fun ω => (dualProj P F W 0 ω - dualProj P F W 1 ω) * (X 0 ω - ML 0 ω)) =
        P.expect (fun _ => -w1 * gMinus) := by
      refine P.expect_congr_ae fun ω hp => ?_
      dsimp only [ML]
      rw [dualProj_zero_eq_zero P F horth hp, hw1_const ω, doobMartingale_zero, hX0_const ω, hL0_const ω]
      dsimp only [gMinus]; ring
    rw [hcongr, P.expect_const]
  have htele0_eval :
      P.expect (fun ω =>
        (alphaSeq (n - 1) + 1 / 2 * dualProj P F W 1 ω + betaSeq (n - 1) * |dualProj P F W 1 ω|) *
          snellSpreadMartingale P F X 0 ω) =
        (alphaSeq (n - 1) + 1 / 2 * w1 + betaSeq (n - 1) * |w1|) * (gPlus + gMinus) := by
    have hcongr :
        P.expect (fun ω =>
          (alphaSeq (n - 1) + 1 / 2 * dualProj P F W 1 ω + betaSeq (n - 1) * |dualProj P F W 1 ω|) *
            snellSpreadMartingale P F X 0 ω) =
        P.expect (fun _ =>
          (alphaSeq (n - 1) + 1 / 2 * w1 + betaSeq (n - 1) * |w1|) * (gPlus + gMinus)) := by
      refine P.expect_congr_ae fun ω _ => ?_
      rw [hw1_const ω]
      unfold snellSpreadMartingale
      rw [doobMartingale_zero, doobMartingale_zero, hS0_const ω, hL0_const ω]
      dsimp only [gPlus, gMinus]; ring
    rw [hcongr, P.expect_const]
  -- Algebraic final bound on `[0, ε]^2` with `|w1| ≤ 1/2`!
  have halg :
      -w1 * gMinus + (alphaSeq (n - 1) + 1 / 2 * w1 + betaSeq (n - 1) * |w1|) * (gPlus + gMinus) ≤
        (2 * alphaSeq (n - 1) + betaSeq (n - 1)) * ε := by
    have hα : 1 / 2 ≤ alphaSeq (n - 1) := alphaSeq_ge_half (by omega)
    have hβ : 0 ≤ betaSeq (n - 1) := betaSeq_nonneg (by omega)
    have hrew : -w1 * gMinus + (alphaSeq (n - 1) + 1 / 2 * w1 + betaSeq (n - 1) * |w1|) * (gPlus + gMinus) =
        alphaSeq (n - 1) * (gPlus + gMinus) + 1 / 2 * w1 * (gPlus - gMinus) +
          betaSeq (n - 1) * |w1| * (gPlus + gMinus) := by ring
    rw [hrew]
    have h1 : 1 / 2 * w1 * (gPlus - gMinus) ≤ 1 / 4 * |gPlus - gMinus| := by
      have hw : |w1| ≤ 1 / 2 := hw1_abs
      have habs : |1 / 2 * w1 * (gPlus - gMinus)| = 1 / 2 * |w1| * |gPlus - gMinus| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hle := le_abs_self (1 / 2 * w1 * (gPlus - gMinus))
      nlinarith [abs_nonneg (gPlus - gMinus)]
    have h2 : betaSeq (n - 1) * |w1| * (gPlus + gMinus) ≤ 1 / 2 * betaSeq (n - 1) * (gPlus + gMinus) := by
      have hbw : betaSeq (n - 1) * |w1| ≤ 1 / 2 * betaSeq (n - 1) := by nlinarith
      exact mul_le_mul_of_nonneg_right hbw (by linarith)
    -- Compare `|gPlus - gMinus|` on `[0, ε]^2`: split on `gPlus ≥ gMinus` vs `gPlus < gMinus`!
    by_cases hcmp : gMinus ≤ gPlus
    · rw [abs_of_nonneg (by linarith : 0 ≤ gPlus - gMinus)] at h1
      nlinarith
    · rw [abs_of_neg (by linarith : gPlus - gMinus < 0)] at h1
      nlinarith
  simp only [Fin.val_zero, zero_add] at *
  linarith

/-- **OP1' — Theorem P3-1 (Universal Dual Upper Bounds for Pinned `Φ_pin,triv(n)` and `Φ_pin,gen(n)`, `n ≥ 2`)**:
For `n ≥ 2`, `∀ τ, |E[X_τ] - E[X_0]| ≤ ε`, and ANY feasible pinned dual `W` (`W 0 = 0`, `∑ |W_t| ≤ 1`,
orthogonal to all martingales vanishing at `0`):
1. General `F_0`: `E[∑_t W_t (X_t - X_0)] ≤ (2 * (α_{n-1} + β_{n-1}) + 1) * ε`;
2. Trivial `F_0`: `E[∑_t W_t (X_t - X_0)] ≤ 2 * (α_{n-1} + β_{n-1}) * ε`. -/
theorem op1prime_dual_pinned_upper (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {X : Fin (n + 1) → Ω → ℝ} (hadapt : F.IsAdapted X) (hn : 2 ≤ n)
    {ε : ℝ} (hgap : ∀ τ : StoppingTime F, |P.expect (τ.stoppedValue X) - P.expect (X 0)| ≤ ε)
    {W : Fin (n + 1) → Ω → ℝ} (hW0 : ∀ ω, W 0 ω = 0)
    (hW_l1 : ∀ ω, P.prob ω ≠ 0 → ∑ s : Fin (n + 1), |W s ω| ≤ 1)
    (horth : ∀ M : Fin (n + 1) → Ω → ℝ, IsMartingale P F M → (∀ ω, M 0 ω = 0) →
      P.expect (fun ω => ∑ s : Fin (n + 1), W s ω * M s ω) = 0) :
    P.expect (fun ω => ∑ t : Fin (n + 1), W t ω * (X t ω - X 0 ω)) ≤
      (2 * (alphaSeq (n - 1) + betaSeq (n - 1)) + 1) * ε ∧
    ((∀ ω₁ ω₂, F.rel 0 ω₁ ω₂) →
      P.expect (fun ω => ∑ t : Fin (n + 1), W t ω * (X t ω - X 0 ω)) ≤
        2 * (alphaSeq (n - 1) + betaSeq (n - 1)) * ε) := by
  let ML := doobMartingale P F (lowerSnell P F X)
  have hML : IsMartingale P F ML := doobMartingale_isMartingale P F (lowerSnell_adapted P F hadapt)
  -- `M_0^L - M_0^L = 0`, so `t ↦ ML t - ML 0` is a martingale vanishing at `0`!
  let ML0 : Fin (n + 1) → Ω → ℝ := fun t ω => ML t ω - ML 0 ω
  have hML0_mart : IsMartingale P F ML0 := by
    refine ⟨fun t ω₁ ω₂ hrel => ?_, fun t A hA => ?_⟩
    · dsimp only [ML0]; rw [hML.1 t ω₁ ω₂ hrel, hML.1 0 ω₁ ω₂ (F.refines (Fin.zero_le t) hrel)]
    · have hfn : (fun ω => ind A ω * (ML0 t.succ ω - ML0 t.castSucc ω)) =
          fun ω => ind A ω * (ML t.succ ω - ML t.castSucc ω) := by funext ω; dsimp only [ML0]; ring
      rw [hfn]; exact hML.2 t A hA
  have hML0_orth := horth ML0 hML0_mart (fun ω => sub_self (ML 0 ω))
  -- Rewrite `X_t - X_0 = (X_t - ML_t) + ML0_t - γ_-` where `γ_- = X_0 - L_0`!
  let gMinus : Ω → ℝ := fun ω => X 0 ω - lowerSnell P F X 0 ω
  let gPlus : Ω → ℝ := fun ω => snell P F X 0 ω - X 0 ω
  have hdecomp : P.expect (fun ω => ∑ t : Fin (n + 1), W t ω * (X t ω - X 0 ω)) =
      P.expect (fun ω => ∑ t : Fin (n + 1), W t ω * (X t ω - ML t ω)) -
      P.expect (fun ω => ∑ t : Fin (n + 1), W t ω * gMinus ω) := by
    have hfn : (fun ω => ∑ t : Fin (n + 1), W t ω * (X t ω - X 0 ω)) =
        fun ω => ((∑ t : Fin (n + 1), W t ω * (X t ω - ML t ω)) +
          ∑ t : Fin (n + 1), W t ω * ML0 t ω) -
          ∑ t : Fin (n + 1), W t ω * gMinus ω := by
      funext ω
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp only [ML0, gMinus, ML]; rw [doobMartingale_zero]; ring
    rw [hfn, P.expect_sub, P.expect_add, hML0_orth, add_zero]
  -- Evaluate `∑_t W_t gMinus = dualTailSum W 1 * gMinus`, whose expectation is `E[w_1 * gMinus]`!
  let t0 : Fin n := ⟨0, by omega⟩
  have hnm1 : n - (n - 1) = 1 := by omega
  have h1_succ : t0.succ = ⟨n - (n - 1), by omega⟩ := by apply Fin.ext; simp [t0, hnm1]
  have hgM_term : P.expect (fun ω => ∑ t : Fin (n + 1), W t ω * gMinus ω) =
      P.expect (fun ω => dualProj P F W 1 ω * gMinus ω) := by
    have hsum1 : ∀ ω, ∑ t : Fin (n + 1), W t ω * gMinus ω = gMinus ω * dualTailSum W t0.succ ω := by
      intro ω
      have h0 : dualTailSum W 0 ω = W 0 ω + dualTailSum W t0.succ ω := dualTailSum_eq_add_succ W t0 ω
      have h0all : dualTailSum W 0 ω = ∑ t : Fin (n + 1), W t ω := by
        unfold dualTailSum; refine Finset.sum_congr rfl fun t _ => by simp
      rw [hW0 ω, zero_add] at h0
      rw [← Finset.sum_mul, ← h0all, h0]; ring
    simp_rw [hsum1]
    have hgM_meas : F.IsMeasurable t0.castSucc gMinus := fun ω₁ ω₂ hrel => by
      dsimp only [gMinus]; rw [hadapt 0 ω₁ ω₂ hrel, lowerSnell_adapted P F hadapt 0 ω₁ ω₂ hrel]
    rw [← expect_mul_condExp P F hgM_meas (dualTailSum W t0.succ)]
    congr 1; funext ω
    unfold dualProj
    have h0lt : 0 < n := by omega
    simp only [h0lt, ↓reduceDIte]
    have ht0_eq : (⟨0, h0lt⟩ : Fin n) = t0 := rfl
    rw [ht0_eq]; ring
  -- Bound the first sum `∑_{t ≥ 1} E[(w_t - w_{t+1})(X_t - ML_t)]` by backward induction at `k = n - 1`!
  have hY_adapt : F.IsAdapted (fun t ω => X t ω - ML t ω) := fun t ω₁ ω₂ hrel => by
    dsimp only; rw [hadapt t ω₁ ω₂ hrel, hML.1 t ω₁ ω₂ hrel]
  have hfirst_le :
      P.expect (fun ω => ∑ t : Fin (n + 1), W t ω * (X t ω - ML t ω)) ≤
      P.expect (fun ω =>
        (alphaSeq (n - 1) + 1 / 2 * dualProj P F W 1 ω + betaSeq (n - 1) * |dualProj P F W 1 ω|) *
          snellSpreadMartingale P F X 0 ω) := by
    rw [expect_dual_pairing_eq_proj P F hY_adapt horth]
    have ht0_zero : P.expect (fun ω => (dualProj P F W 0 ω - dualProj P F W 1 ω) * (X 0 ω - ML 0 ω)) = 0 := by
      have hcongr : P.expect (fun ω => (dualProj P F W 0 ω - dualProj P F W 1 ω) * (X 0 ω - ML 0 ω)) =
          P.expect (fun _ => (0 : ℝ)) := by
        refine P.expect_congr_ae fun ω hp => ?_
        have hce0 := condExp_W_eq_dualProj_sub P F horth 0 hp
        simp only [Fin.val_zero, zero_add] at hce0
        have hce_zero : condExp P F 0 (W 0) ω = 0 := by
          unfold condExp; simp [hW0]
        rw [← hce0, hce_zero, zero_mul]
      rw [hcongr, P.expect_const]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
    simp only [Fin.val_zero, zero_add] at ht0_zero ⊢
    rw [ht0_zero, zero_add]
    have hrest_le :
        ∑ t ∈ Finset.univ.erase (0 : Fin (n + 1)), P.expect (fun ω =>
          (dualProj P F W t.val ω - dualProj P F W (t.val + 1) ω) * (X t ω - ML t ω)) ≤
        ∑ t : Fin (n + 1),
          (if n - (n - 1) ≤ t.val then
            P.expect (fun ω =>
              max (dualProj P F W t.val ω - dualProj P F W (t.val + 1) ω) 0 *
                snellSpreadMartingale P F X t ω)
          else 0) := by
      rw [← Finset.add_sum_erase (s := Finset.univ) (a := (0 : Fin (n + 1))) _ (Finset.mem_univ _)]
      have h0cond : ¬ (n - (n - 1) ≤ (0 : Fin (n + 1)).val) := by change ¬ (n - (n - 1) ≤ 0); omega
      simp only [h0cond, ↓reduceIte, zero_add]
      refine Finset.sum_le_sum fun t ht => ?_
      have ht_pos : n - (n - 1) ≤ t.val := by
        have hne : t.val ≠ 0 := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
        omega
      simp only [ht_pos, ↓reduceIte]
      refine P.expect_mono_ae fun ω hp => ?_
      have hlo : 0 ≤ X t ω - ML t ω := by linarith [doobMartingale_lowerSnell_le P F hadapt t ω hp]
      have hhi : X t ω - ML t ω ≤ snellSpreadMartingale P F X t ω := by
        unfold snellSpreadMartingale; linarith [doobMartingale_snell_ge P F hadapt t ω hp]
      calc
        (dualProj P F W t.val ω - dualProj P F W (t.val + 1) ω) * (X t ω - ML t ω)
            ≤ max (dualProj P F W t.val ω - dualProj P F W (t.val + 1) ω) 0 * (X t ω - ML t ω) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) hlo
        _ ≤ max (dualProj P F W t.val ω - dualProj P F W (t.val + 1) ω) 0 *
              snellSpreadMartingale P F X t ω :=
              mul_le_mul_of_nonneg_left hhi (le_max_right _ _)
    have hbi := op1prime_dual_backward_induction P F hadapt hW_l1 horth (n - 1) (by omega) (by omega)
    have htele0 :
        P.expect (fun ω =>
          (alphaSeq (n - 1) + 1 / 2 * dualProj P F W (n - (n - 1)) ω +
            betaSeq (n - 1) * |dualProj P F W (n - (n - 1)) ω|) *
            snellSpreadMartingale P F X ⟨n - (n - 1), by omega⟩ ω) =
        P.expect (fun ω =>
          (alphaSeq (n - 1) + 1 / 2 * dualProj P F W 1 ω +
            betaSeq (n - 1) * |dualProj P F W 1 ω|) *
            snellSpreadMartingale P F X 0 ω) := by
      rw [← h1_succ]; simp only [hnm1]
      have hg_meas : F.IsMeasurable t0.castSucc
          (fun ω => alphaSeq (n - 1) + 1 / 2 * dualProj P F W 1 ω + betaSeq (n - 1) * |dualProj P F W 1 ω|) := by
        intro ω₁ ω₂ hrel
        have hw1 := dualProj_succ_measurable P F W t0 ω₁ ω₂ hrel
        dsimp only; rw [hw1]
      have hN_cond := (isMartingale_iff_condExp P F (snellSpreadMartingale P F X)).mp
        (snellSpreadMartingale_isMartingale P F hadapt)
      rw [← expect_mul_condExp P F hg_meas (snellSpreadMartingale P F X t0.succ)]
      refine P.expect_congr_ae fun ω hp => ?_
      rw [hN_cond.2 t0 ω hp]; rfl
    linarith
  -- Pointwise bound `|w_1(ω)| ≤ 1` a.s. (directly from `dualProj_l1_bound` at `t = 0`!)
  have hw1_le1 : ∀ ω, P.prob ω ≠ 0 → |dualProj P F W 1 ω| ≤ 1 := by
    intro ω hp
    have hl1 := dualProj_l1_bound P F hW_l1 horth 0 hp
    simp only [Fin.val_zero, zero_add] at hl1
    linarith [abs_nonneg (dualProj P F W 0 ω - dualProj P F W 1 ω)]
  -- Combined master bound:
  have hmaster :
      P.expect (fun ω => ∑ t : Fin (n + 1), W t ω * (X t ω - X 0 ω)) ≤
      P.expect (fun ω =>
        (alphaSeq (n - 1) + betaSeq (n - 1)) * (gPlus ω + gMinus ω) +
          1 / 2 * |gPlus ω - gMinus ω|) := by
    rw [hdecomp, hgM_term]
    have hdiff_le :
        P.expect (fun ω =>
          (alphaSeq (n - 1) + 1 / 2 * dualProj P F W 1 ω + betaSeq (n - 1) * |dualProj P F W 1 ω|) *
            snellSpreadMartingale P F X 0 ω) -
        P.expect (fun ω => dualProj P F W 1 ω * gMinus ω) ≤
        P.expect (fun ω =>
          (alphaSeq (n - 1) + betaSeq (n - 1)) * (gPlus ω + gMinus ω) +
            1 / 2 * |gPlus ω - gMinus ω|) := by
      rw [← P.expect_sub]
      refine P.expect_mono_ae fun ω hp => ?_
      have hN0 : snellSpreadMartingale P F X 0 ω = gPlus ω + gMinus ω := by
        unfold snellSpreadMartingale; rw [doobMartingale_zero, doobMartingale_zero]
        dsimp only [gPlus, gMinus]; ring
      rw [hN0]
      have hw1 := hw1_le1 ω hp
      have hgP0 : 0 ≤ gPlus ω := by dsimp only [gPlus]; linarith [snell_ge P F X 0 ω]
      have hgM0 : 0 ≤ gMinus ω := by dsimp only [gMinus]; linarith [lowerSnell_le P F X 0 ω]
      have hβ0 : 0 ≤ betaSeq (n - 1) := betaSeq_nonneg (by omega)
      have hrew :
          (alphaSeq (n - 1) + 1 / 2 * dualProj P F W 1 ω + betaSeq (n - 1) * |dualProj P F W 1 ω|) *
            (gPlus ω + gMinus ω) - dualProj P F W 1 ω * gMinus ω =
          alphaSeq (n - 1) * (gPlus ω + gMinus ω) + 1 / 2 * dualProj P F W 1 ω * (gPlus ω - gMinus ω) +
            betaSeq (n - 1) * |dualProj P F W 1 ω| * (gPlus ω + gMinus ω) := by ring
      rw [hrew]
      have h1 : 1 / 2 * dualProj P F W 1 ω * (gPlus ω - gMinus ω) ≤ 1 / 2 * |gPlus ω - gMinus ω| := by
        have habs : |1 / 2 * dualProj P F W 1 ω * (gPlus ω - gMinus ω)| =
            1 / 2 * |dualProj P F W 1 ω| * |gPlus ω - gMinus ω| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hle := le_abs_self (1 / 2 * dualProj P F W 1 ω * (gPlus ω - gMinus ω))
        nlinarith [abs_nonneg (gPlus ω - gMinus ω)]
      have h2 : betaSeq (n - 1) * |dualProj P F W 1 ω| * (gPlus ω + gMinus ω) ≤
          betaSeq (n - 1) * (gPlus ω + gMinus ω) := by
        have hbw : betaSeq (n - 1) * |dualProj P F W 1 ω| ≤ betaSeq (n - 1) := by nlinarith
        exact mul_le_mul_of_nonneg_right hbw (by linarith)
      linarith
    linarith
  have hEgP : P.expect gPlus ≤ ε := by
    have h1 := (abs_le.mp (hgap (optimalStoppingTime P F hadapt))).2
    rw [expect_stoppedValue_optimalStoppingTime P F hadapt] at h1
    dsimp only [gPlus]; rw [P.expect_sub]; linarith
  have hEgM : P.expect gMinus ≤ ε := by
    rcases exists_minimizing_stoppingTime P F hadapt with ⟨τ_min, hτ_min⟩
    have h1 := (abs_le.mp (hgap τ_min)).1
    rw [hτ_min] at h1
    dsimp only [gMinus]; rw [P.expect_sub]; linarith
  constructor
  · -- Part 1: General `F_0` (`|g_+ - g_-| ≤ g_+ + g_-`)
    have hle_gen :
        P.expect (fun ω =>
          (alphaSeq (n - 1) + betaSeq (n - 1)) * (gPlus ω + gMinus ω) + 1 / 2 * |gPlus ω - gMinus ω|) ≤
        (alphaSeq (n - 1) + betaSeq (n - 1) + 1 / 2) * (P.expect gPlus + P.expect gMinus) := by
      have hpt : ∀ ω, (alphaSeq (n - 1) + betaSeq (n - 1)) * (gPlus ω + gMinus ω) + 1 / 2 * |gPlus ω - gMinus ω| ≤
          (alphaSeq (n - 1) + betaSeq (n - 1) + 1 / 2) * (gPlus ω + gMinus ω) := by
        intro ω
        have hgP0 : 0 ≤ gPlus ω := by dsimp only [gPlus]; linarith [snell_ge P F X 0 ω]
        have hgM0 : 0 ≤ gMinus ω := by dsimp only [gMinus]; linarith [lowerSnell_le P F X 0 ω]
        have habs : |gPlus ω - gMinus ω| ≤ gPlus ω + gMinus ω := by
          rw [abs_le]; constructor <;> linarith
        linarith
      calc
        P.expect (fun ω =>
            (alphaSeq (n - 1) + betaSeq (n - 1)) * (gPlus ω + gMinus ω) + 1 / 2 * |gPlus ω - gMinus ω|)
            ≤ P.expect (fun ω => (alphaSeq (n - 1) + betaSeq (n - 1) + 1 / 2) * (gPlus ω + gMinus ω)) :=
              P.expect_mono hpt
        _ = (alphaSeq (n - 1) + betaSeq (n - 1) + 1 / 2) * (P.expect gPlus + P.expect gMinus) := by
              rw [P.expect_const_mul, P.expect_add]
    have hα : 1 / 2 ≤ alphaSeq (n - 1) := alphaSeq_ge_half (by omega)
    have hβ : 0 ≤ betaSeq (n - 1) := betaSeq_nonneg (by omega)
    nlinarith
  · -- Part 2: Trivial `F_0` (`g_+`, `g_-` deterministic in `[0, ε]`)
    intro htriv
    have hpos_ex : ∃ ω₀ : Ω, P.prob ω₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : ∑ ω : Ω, P.prob ω = 0 := Finset.sum_eq_zero fun ω _ => hall ω
      linarith [P.prob_sum]
    rcases hpos_ex with ⟨ω₀, _⟩
    have hgP_const : ∀ ω, gPlus ω = gPlus ω₀ := fun ω => by
      dsimp only [gPlus]; rw [snell_adapted P F hadapt 0 ω ω₀ (htriv ω ω₀), hadapt 0 ω ω₀ (htriv ω ω₀)]
    have hgM_const : ∀ ω, gMinus ω = gMinus ω₀ := fun ω => by
      dsimp only [gMinus]; rw [lowerSnell_adapted P F hadapt 0 ω ω₀ (htriv ω ω₀), hadapt 0 ω ω₀ (htriv ω ω₀)]
    have hgP0 : 0 ≤ gPlus ω₀ := by dsimp only [gPlus]; linarith [snell_ge P F X 0 ω₀]
    have hgM0 : 0 ≤ gMinus ω₀ := by dsimp only [gMinus]; linarith [lowerSnell_le P F X 0 ω₀]
    have hgP_le : gPlus ω₀ ≤ ε := by
      have heq : P.expect gPlus = gPlus ω₀ := by
        rw [show gPlus = fun _ => gPlus ω₀ from funext hgP_const, P.expect_const]
      linarith
    have hgM_le : gMinus ω₀ ≤ ε := by
      have heq : P.expect gMinus = gMinus ω₀ := by
        rw [show gMinus = fun _ => gMinus ω₀ from funext hgM_const, P.expect_const]
      linarith
    have heval :
        P.expect (fun ω =>
          (alphaSeq (n - 1) + betaSeq (n - 1)) * (gPlus ω + gMinus ω) + 1 / 2 * |gPlus ω - gMinus ω|) =
        (alphaSeq (n - 1) + betaSeq (n - 1)) * (gPlus ω₀ + gMinus ω₀) + 1 / 2 * |gPlus ω₀ - gMinus ω₀| := by
      have hfn : (fun ω =>
          (alphaSeq (n - 1) + betaSeq (n - 1)) * (gPlus ω + gMinus ω) + 1 / 2 * |gPlus ω - gMinus ω|) =
          fun _ => (alphaSeq (n - 1) + betaSeq (n - 1)) * (gPlus ω₀ + gMinus ω₀) +
            1 / 2 * |gPlus ω₀ - gMinus ω₀| := by
        funext ω; rw [hgP_const ω, hgM_const ω]
      rw [hfn, P.expect_const]
    have hα : 1 / 2 ≤ alphaSeq (n - 1) := alphaSeq_ge_half (by omega)
    have hβ : 0 ≤ betaSeq (n - 1) := betaSeq_nonneg (by omega)
    rw [heval] at hmaster
    by_cases hcmp : gMinus ω₀ ≤ gPlus ω₀
    · rw [abs_of_nonneg (by linarith : 0 ≤ gPlus ω₀ - gMinus ω₀)] at hmaster; nlinarith
    · rw [abs_of_neg (by linarith : gPlus ω₀ - gMinus ω₀ < 0)] at hmaster; nlinarith

end OP1PrimeDualUpperBounds

/-! ## Section 3: Exact Primal Attainment at `n = 2` (`Φ_Osc(2) = 3 / 4`) -/

section OP1PrimePrimalN2

variable {Ω : Type*} [Fintype Ω]

/-- Half-pinned Snell-midpoint martingale `M_half_t = M*_t + (1 / 2)(X_0 - M*_0)`. -/
noncomputable def snellMidpointHalf (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω 2)
    (X : Fin 3 → Ω → ℝ) (t : Fin 3) (ω : Ω) : ℝ :=
  snellMidpointMartingale P F X t ω + (1 / 2 : ℝ) * (X 0 ω - snellMidpointMartingale P F X 0 ω)

theorem snellMidpointHalf_isMartingale (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω 2)
    {X : Fin 3 → Ω → ℝ} (hadapt : F.IsAdapted X) :
    IsMartingale P F (snellMidpointHalf P F X) := by
  have hM := snellMidpointMartingale_isMartingale P F hadapt
  refine ⟨fun t ω₁ ω₂ hrel => ?_, fun t A hA => ?_⟩
  · unfold snellMidpointHalf
    have h0 := F.refines (Fin.zero_le t) hrel
    rw [hM.1 t ω₁ ω₂ hrel, hadapt 0 ω₁ ω₂ h0, hM.1 0 ω₁ ω₂ h0]
  · have hfn : (fun ω => ind A ω * (snellMidpointHalf P F X t.succ ω - snellMidpointHalf P F X t.castSucc ω)) =
        fun ω => ind A ω * (snellMidpointMartingale P F X t.succ ω - snellMidpointMartingale P F X t.castSucc ω) := by
      funext ω; unfold snellMidpointHalf; ring
    rw [hfn]; exact hM.2 t A hA

/-- **Exact Primal Upper Bound at `n = 2` (`Φ_Osc(2) ≤ 3 / 4 = α_2`)**:
For EVERY adapted process `X` at horizon `n = 2`, the explicit half-pinned martingale `M_half`
attains `E[max_{t ≤ 2} |X_t - M_half_t|] ≤ (3 / 4) * (E[S_0] - E[L_0]) = α_2 * Osc(X)`! -/
theorem op1prime_primal_n2_upper (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω 2)
    {X : Fin 3 → Ω → ℝ} (hadapt : F.IsAdapted X) :
    P.expect (pathSupDist X (snellMidpointHalf P F X)) ≤
      alphaSeq 2 * (P.expect (snell P F X 0) - P.expect (lowerSnell P F X 0)) := by
  have hpt : ∀ ω, P.prob ω ≠ 0 →
      pathSupDist X (snellMidpointHalf P F X) ω ≤
        (1 / 4 : ℝ) * snellSpreadMartingale P F X 0 ω +
        (1 / 2 : ℝ) * snellSpreadMartingale P F X 1 ω := by
    intro ω hp
    have hN0 : 0 ≤ snellSpreadMartingale P F X 0 ω := snellSpreadMartingale_nonneg P F hadapt 0 hp
    have hN1 : 0 ≤ snellSpreadMartingale P F X 1 ω := snellSpreadMartingale_nonneg P F hadapt 1 hp
    have hN2 : snellSpreadMartingale P F X 2 ω = snellSpreadMartingale P F X 1 ω := by
      have h := snellSpreadMartingale_last_eq_prev P F hadapt (by norm_num : 1 ≤ 2) hp
      exact h
    have hb : ∀ t : Fin 3, |X t ω - snellMidpointMartingale P F X t ω| ≤
        (1 / 2 : ℝ) * snellSpreadMartingale P F X t ω := by
      intro t
      have hhi := doobMartingale_snell_ge P F hadapt t ω hp
      have hlo := doobMartingale_lowerSnell_le P F hadapt t ω hp
      unfold snellMidpointMartingale snellSpreadMartingale
      rw [abs_le]; constructor <;> linarith
    refine pathSupDist_le fun t => ?_
    fin_cases t
    · change |X 0 ω - snellMidpointHalf P F X 0 ω| ≤ _
      have heq : X 0 ω - snellMidpointHalf P F X 0 ω =
          (1 / 2 : ℝ) * (X 0 ω - snellMidpointMartingale P F X 0 ω) := by
        unfold snellMidpointHalf; ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [hb 0]
    · change |X 1 ω - snellMidpointHalf P F X 1 ω| ≤ _
      have htri : |X 1 ω - snellMidpointHalf P F X 1 ω| ≤
          |X 1 ω - snellMidpointMartingale P F X 1 ω| +
          (1 / 2 : ℝ) * |X 0 ω - snellMidpointMartingale P F X 0 ω| := by
        have heq : X 1 ω - snellMidpointHalf P F X 1 ω =
            (X 1 ω - snellMidpointMartingale P F X 1 ω) -
            (1 / 2 : ℝ) * (X 0 ω - snellMidpointMartingale P F X 0 ω) := by
          unfold snellMidpointHalf; ring
        rw [heq]
        have := abs_sub (X 1 ω - snellMidpointMartingale P F X 1 ω)
          ((1 / 2 : ℝ) * (X 0 ω - snellMidpointMartingale P F X 0 ω))
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
        exact this
      linarith [hb 0, hb 1]
    · change |X 2 ω - snellMidpointHalf P F X 2 ω| ≤ _
      have htri : |X 2 ω - snellMidpointHalf P F X 2 ω| ≤
          |X 2 ω - snellMidpointMartingale P F X 2 ω| +
          (1 / 2 : ℝ) * |X 0 ω - snellMidpointMartingale P F X 0 ω| := by
        have heq : X 2 ω - snellMidpointHalf P F X 2 ω =
            (X 2 ω - snellMidpointMartingale P F X 2 ω) -
            (1 / 2 : ℝ) * (X 0 ω - snellMidpointMartingale P F X 0 ω) := by
          unfold snellMidpointHalf; ring
        rw [heq]
        have := abs_sub (X 2 ω - snellMidpointMartingale P F X 2 ω)
          ((1 / 2 : ℝ) * (X 0 ω - snellMidpointMartingale P F X 0 ω))
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
        exact this
      have hb2 := hb 2
      rw [hN2] at hb2
      linarith [hb 0]
  calc
    P.expect (pathSupDist X (snellMidpointHalf P F X))
        ≤ P.expect (fun ω =>
            (1 / 4 : ℝ) * snellSpreadMartingale P F X 0 ω +
            (1 / 2 : ℝ) * snellSpreadMartingale P F X 1 ω) := P.expect_mono_ae hpt
    _ = (1 / 4 : ℝ) * P.expect (snellSpreadMartingale P F X 0) +
        (1 / 2 : ℝ) * P.expect (snellSpreadMartingale P F X 1) := by
          rw [P.expect_add, P.expect_const_mul, P.expect_const_mul]
    _ = alphaSeq 2 * (P.expect (snell P F X 0) - P.expect (lowerSnell P F X 0)) := by
          rw [snellSpreadMartingale_expect P F hadapt 0, snellSpreadMartingale_expect P F hadapt 1,
            alphaSeq_two]; ring

end OP1PrimePrimalN2

/-! ## Section 4: Exact Matching Primal Lower Bounds for EVERY `n ≥ 1` (Lemma P3-4 & Thm P3-1) -/

section OP1PrimeMatchingLowerBounds

/-- Optimal alternating dual sequence `w̃_0 = 0`, `w̃_t = (-1)^t / 3 - 1 / (3 * 2^t)` for `t ≥ 1`. -/
noncomputable def wTilde (t : ℕ) : ℝ :=
  if t = 0 then 0 else (-1 : ℝ) ^ t / 3 - 1 / (3 * (2 : ℝ) ^ t)

lemma wTilde_zero : wTilde 0 = 0 := by simp [wTilde]

lemma wTilde_abs_eq {t : ℕ} (ht : 1 ≤ t) :
    |wTilde t| = 1 / 3 + (-1 : ℝ) ^ (t - 1) / (3 * (2 : ℝ) ^ t) := by
  unfold wTilde
  have htne : t ≠ 0 := by omega
  simp only [htne, ↓reduceIte]
  have hpow : (-1 : ℝ) ^ t = -((-1 : ℝ) ^ (t - 1)) := by
    have heq : t = (t - 1) + 1 := by omega
    conv_lhs => rw [heq, pow_succ]
    ring
  have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ t := by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ht; simpa using this
  have hpos : (0 : ℝ) < 3 * (2 : ℝ) ^ t := by positivity
  rcases neg_one_pow_eq_or ℝ (t - 1) with hp | hp
  · rw [hpow, hp]
    have hneg : -(1 : ℝ) / 3 - 1 / (3 * (2 : ℝ) ^ t) ≤ 0 := by
      have : (0 : ℝ) < 1 / (3 * (2 : ℝ) ^ t) := by positivity
      linarith
    rw [abs_of_nonpos hneg]; ring
  · rw [hpow, hp]
    have hnonneg : 0 ≤ -(-1 : ℝ) / 3 - 1 / (3 * (2 : ℝ) ^ t) := by
      have hle : (1 : ℝ) / (3 * (2 : ℝ) ^ t) ≤ 1 / 6 := by
        rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 6)]; linarith
      linarith
    rw [abs_of_nonneg hnonneg]; ring

lemma wTilde_sign_mul {t : ℕ} (ht : 1 ≤ t) :
    (-1 : ℝ) ^ t * wTilde t = |wTilde t| := by
  rw [wTilde_abs_eq ht]
  unfold wTilde
  have htne : t ≠ 0 := by omega
  simp only [htne, ↓reduceIte]
  have hpow : (-1 : ℝ) ^ t = -((-1 : ℝ) ^ (t - 1)) := by
    have heq : t = (t - 1) + 1 := by omega
    conv_lhs => rw [heq, pow_succ]
    ring
  rcases neg_one_pow_eq_or ℝ (t - 1) with hp | hp <;> rw [hpow, hp] <;> ring

lemma wTilde_step_eq (t : ℕ) :
    (-1 : ℝ) ^ t * (wTilde t - wTilde (t + 1)) = 1 - |wTilde (t + 1)| := by
  rw [wTilde_abs_eq (by omega : 1 ≤ t + 1)]
  by_cases ht : t = 0
  · subst ht; unfold wTilde; norm_num
  · unfold wTilde
    have ht1ne : t + 1 ≠ 0 := by omega
    simp only [ht, ht1ne, ↓reduceIte, Nat.add_sub_cancel]
    rw [pow_succ (-1 : ℝ) t, pow_succ (2 : ℝ) t]
    have h2 : (2 : ℝ) ^ t ≠ 0 := by positivity
    rcases neg_one_pow_eq_or ℝ t with hp | hp <;> rw [hp] <;> (field_simp [h2]; ring)

lemma wTilde_feasible (t : ℕ) :
    |wTilde t - wTilde (t + 1)| + |wTilde (t + 1)| = 1 := by
  have hstep := wTilde_step_eq t
  have hnonneg : 0 ≤ 1 - |wTilde (t + 1)| := by
    rw [wTilde_abs_eq (by omega : 1 ≤ t + 1), Nat.add_sub_cancel]
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (t + 1) := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ t + 1); simpa using this
    have hpos : (0 : ℝ) < 3 * (2 : ℝ) ^ (t + 1) := by positivity
    have hle : (1 : ℝ) / (3 * (2 : ℝ) ^ (t + 1)) ≤ 1 / 6 := by
      rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 6)]; linarith
    rcases neg_one_pow_eq_or ℝ t with hp | hp
    · rw [hp]; linarith
    · rw [hp]
      have hneg : (-1 : ℝ) / (3 * (2 : ℝ) ^ (t + 1)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt hpos)
      linarith
  have habs : |wTilde t - wTilde (t + 1)| = 1 - |wTilde (t + 1)| := by
    have h1 : |(-1 : ℝ) ^ t * (wTilde t - wTilde (t + 1))| = |wTilde t - wTilde (t + 1)| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [← h1, hstep, abs_of_nonneg hnonneg]
  linarith

/-- Exact telescoping evaluation `∑_{t < n} (-1)^t (w̃_t - w̃_{t+1}) + (-1)^n w̃_n = 2 * α_n`! -/
lemma wTilde_alternating_sum (n : ℕ) :
    (∑ t : Fin n, (-1 : ℝ) ^ t.val * (wTilde t.val - wTilde (t.val + 1))) +
      (-1 : ℝ) ^ n * wTilde n = 2 * alphaSeq n := by
  induction n with
  | zero => simp [wTilde_zero, alphaSeq_zero]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    by_cases hm0 : m = 0
    · subst hm0; simp [wTilde_zero, alphaSeq_one]; unfold wTilde; norm_num
    · have hm1 : 1 ≤ m := by omega
      have hstep := wTilde_step_eq m
      have hsm := wTilde_sign_mul hm1
      have hsm1 := wTilde_sign_mul (by omega : 1 ≤ m + 1)
      have habsm := wTilde_abs_eq hm1
      rw [alphaSeq_succ hm1]
      unfold betaSeq
      have hpow : (-1 : ℝ) ^ m = -((-1 : ℝ) ^ (m - 1)) := by
        have heq : m = (m - 1) + 1 := by omega
        conv_lhs => rw [heq, pow_succ]
        ring
      have hdiv : (-1 : ℝ) ^ m / (3 * (2 : ℝ) ^ m) = -((-1 : ℝ) ^ (m - 1) / (3 * (2 : ℝ) ^ m)) := by
        rw [hpow]; ring
      linarith

/-- **Pure Algebraic Caterpillar Dual-to-Primal Reduction**:
For ANY sequences `x, a : Fin (n + 1) → ℝ`, `w : ℕ → ℝ`, and `ε ∈ (0, 1)`:
1. (Unpinned) if `w 0 = 0`, `∀ t < n, |w t - w (t + 1)| + |w (t + 1)| ≤ 1`, and `|w n| ≤ 1`, then
   `(1 - ε) * (∑_{t < n} (w t - w (t + 1)) * x t + w n * x n) ≤ S(a)`;
2. (Pinned) if `a 0 = x 0`, `|w 1| ≤ 1`, `∀ t ∈ [1, n), |w t - w (t + 1)| + |w (t + 1)| ≤ 1`,
   and `|w n| ≤ 1`, then
   `(1 - ε) * (-w 1 * x 0 + ∑_{1 ≤ t < n} (w t - w (t + 1)) * x t + w n * x n) ≤ S(a)`. -/
private lemma caterpillar_algebraic_dual_unpinned {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (x a : Fin (n + 1) → ℝ) (w : ℕ → ℝ) (hw0 : w 0 = 0)
    (hfeas : ∀ t : Fin n, |w t.val - w (t.val + 1)| + |w (t.val + 1)| ≤ 1)
    (hwn : |w n| ≤ 1) :
    (1 - ε) * ((∑ t : Fin n, (w t.val - w (t.val + 1)) * x t.castSucc) + w n * x (Fin.last n)) ≤
      (∑ t : Fin n, max ((1 - ε) * |x t.castSucc - a t.castSucc|) (|a t.castSucc - a t.succ|)) +
        |x (Fin.last n) - a (Fin.last n)| := by
  -- Exact telescoping identity eliminating `a`!
  have htel :
      (∑ t : Fin n, ((w t.val - w (t.val + 1)) * (x t.castSucc - a t.castSucc) -
          w (t.val + 1) * (a t.castSucc - a t.succ))) +
        w n * (x (Fin.last n) - a (Fin.last n)) =
      (∑ t : Fin n, (w t.val - w (t.val + 1)) * x t.castSucc) + w n * x (Fin.last n) := by
    have ha_tel :
        ∑ t : Fin n, (w (t.val + 1) * a t.succ - w t.val * a t.castSucc) =
          w n * a (Fin.last n) - w 0 * a 0 := by
      have h := fin_telescoping (fun s : Fin (n + 1) => w s.val * a s) (Fin.last n)
      have hall : ∀ t : Fin n, t.castSucc < Fin.last n := fun t => by change t.val < n; exact t.isLt
      simpa [hall] using h.symm
    have hsplit :
        ∑ t : Fin n, ((w t.val - w (t.val + 1)) * (x t.castSucc - a t.castSucc) -
            w (t.val + 1) * (a t.castSucc - a t.succ)) =
        (∑ t : Fin n, (w t.val - w (t.val + 1)) * x t.castSucc) +
        ∑ t : Fin n, (w (t.val + 1) * a t.succ - w t.val * a t.castSucc) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hsplit, ha_tel, hw0, zero_mul, sub_zero]
    ring
  rw [← htel, mul_add, Finset.mul_sum]
  refine add_le_add ?_ ?_
  · refine Finset.sum_le_sum fun t _ => ?_
    let M := max ((1 - ε) * |x t.castSucc - a t.castSucc|) (|a t.castSucc - a t.succ|)
    have hM1 : (1 - ε) * |x t.castSucc - a t.castSucc| ≤ M := le_max_left _ _
    have hM2 : |a t.castSucc - a t.succ| ≤ M := le_max_right _ _
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) hM2
    have ht1 : (1 - ε) * ((w t.val - w (t.val + 1)) * (x t.castSucc - a t.castSucc)) ≤
        |w t.val - w (t.val + 1)| * M := by
      have hle := le_abs_self ((1 - ε) * ((w t.val - w (t.val + 1)) * (x t.castSucc - a t.castSucc)))
      rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 1 - ε)] at hle
      nlinarith [abs_nonneg (w t.val - w (t.val + 1))]
    have ht2 : -(1 - ε) * (w (t.val + 1) * (a t.castSucc - a t.succ)) ≤ |w (t.val + 1)| * M := by
      have hle := le_abs_self (-(1 - ε) * (w (t.val + 1) * (a t.castSucc - a t.succ)))
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < 1 - ε)] at hle
      have h1 : (1 - ε) * |a t.castSucc - a t.succ| ≤ |a t.castSucc - a t.succ| := by
        nlinarith [abs_nonneg (a t.castSucc - a t.succ)]
      nlinarith [abs_nonneg (w (t.val + 1))]
    have hsum : (|w t.val - w (t.val + 1)| + |w (t.val + 1)|) * M ≤ 1 * M :=
      mul_le_mul_of_nonneg_right (hfeas t) hM0
    linarith
  · have hle := le_abs_self ((1 - ε) * (w n * (x (Fin.last n) - a (Fin.last n))))
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 1 - ε)] at hle
    have h1 : (1 - ε) * |w n| ≤ 1 := by nlinarith [abs_nonneg (w n)]
    nlinarith [abs_nonneg (x (Fin.last n) - a (Fin.last n))]

/-- **OP1' — Theorem P3-1 (Exact Matching Lower Bound for `Φ_Osc(n)` for EVERY `n ≥ 1`)**:
For EVERY `n ≥ 1`, EVERY `ε ∈ (0, 1)`, and EVERY martingale `M` on the caterpillar,
`(1 - ε) * α_n * (E[S_0] - E[L_0]) ≤ E[max_{0 ≤ t ≤ n} |X_start_t - M_t|]`.
Letting `ε ↓ 0` matches `op1prime_dual_osc_upper` with EXACT EQUALITY `Φ_Osc(n) = α_n`! -/
theorem op1prime_caterpillar_osc_exact_lower {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    let P := caterpillarProb n ε hε0 hε1
    let F := caterpillarFiltration n
    let X := caterpillarStart n ε
    ∀ M : Fin (n + 1) → Fin (n + 1) → ℝ,
      IsMartingale P F M →
      (1 - ε) * alphaSeq n * (P.expect (snell P F X 0) - P.expect (lowerSnell P F X 0)) ≤
        P.expect (pathSupDist X M) := by
  intro P F X M hM
  have hbase := op3_caterpillar_osc_lower hn hε0 hε1
  rcases hbase with ⟨hX_adapt, _, hES0, hEL0, _⟩
  rw [hES0, hEL0]
  have hred := caterpillar_dinf_reduction hε0 hε1 hX_adapt (caterpillarStart_dead n ε) hM
  dsimp only at hred
  let x : Fin (n + 1) → ℝ := fun t => X t (Fin.last n) / ε ^ (n - t.val)
  let a : Fin (n + 1) → ℝ := fun t => M t (Fin.last n) / ε ^ (n - t.val)
  have hx_val : ∀ t : Fin (n + 1), x t = (-1 : ℝ) ^ t.val := by
    intro t; dsimp only [x, X]; unfold caterpillarStart
    have hle : t.val ≤ n := Nat.le_of_lt_succ t.isLt
    simp only [Fin.val_last, hle, ↓reduceIte]
    have hpow : ε ^ (n - t.val) ≠ 0 := ne_of_gt (pow_pos hε0 _)
    field_simp [hpow]
  have hwn : |wTilde n| ≤ 1 := by
    have h := wTilde_feasible (n - 1)
    have h1 : (n - 1) + 1 = n := by omega
    rw [h1] at h
    linarith [abs_nonneg (wTilde (n - 1) - wTilde n)]
  have hdual := caterpillar_algebraic_dual_unpinned hε0 hε1 x a wTilde wTilde_zero
    (fun t => le_of_eq (wTilde_feasible t.val)) hwn
  have hval_eq :
      (∑ t : Fin n, (wTilde t.val - wTilde (t.val + 1)) * x t.castSucc) + wTilde n * x (Fin.last n) =
        2 * alphaSeq n := by
    rw [← wTilde_alternating_sum n]
    congr 1
    · refine Finset.sum_congr rfl fun t _ => by rw [hx_val t.castSucc, Fin.val_castSucc]; ring
    · rw [hx_val (Fin.last n), Fin.val_last]; ring
  rw [hval_eq] at hdual
  have hgoal_eq :
      (1 - ε) * alphaSeq n * (ε ^ n - -(ε ^ n)) = ε ^ n * ((1 - ε) * (2 * alphaSeq n)) := by ring
  rw [hgoal_eq]
  exact le_trans (mul_le_mul_of_nonneg_left hdual (pow_nonneg (le_of_lt hε0) n)) hred

/-- **OP1' — Theorem P3-1 (Exact Matching Lower Bound for `Φ_triv(n)` for EVERY `n ≥ 2`)**:
For EVERY `n ≥ 2`, EVERY `ε ∈ (0, 1)`, and EVERY martingale `M` on the trivial-`F_0` caterpillar
`caterpillarTriv n ε` (exact stopping gap `Γ = ε^n`),
`(1 - ε) * (2 * α_{n-1} + β_{n-1}) * ε^n ≤ E[max_{0 ≤ t ≤ n} |X_triv_t - M_t|]`.
Letting `ε ↓ 0` matches `op1prime_dual_triv_upper` with EXACT EQUALITY `Φ_triv(n) = 2 α_{n-1} + β_{n-1}`! -/
theorem op1prime_caterpillar_triv_exact_lower {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    let P := caterpillarProb n ε hε0 hε1
    let F := caterpillarFiltration n
    let X := caterpillarTriv n ε
    ∀ M : Fin (n + 1) → Fin (n + 1) → ℝ,
      IsMartingale P F M →
      (1 - ε) * (2 * alphaSeq (n - 1) + betaSeq (n - 1)) * ε ^ n ≤
        P.expect (pathSupDist X M) := by
  intro P F X M hM
  have hX_adapt := caterpillarTriv_adapted n ε
  have hred := caterpillar_dinf_reduction hε0 hε1 hX_adapt (caterpillarTriv_dead n ε) hM
  dsimp only at hred
  let x : Fin (n + 1) → ℝ := fun t => X t (Fin.last n) / ε ^ (n - t.val)
  let a : Fin (n + 1) → ℝ := fun t => M t (Fin.last n) / ε ^ (n - t.val)
  have hx0 : x 0 = 0 := by dsimp only [x, X]; unfold caterpillarTriv; simp
  have hx_pos : ∀ t : Fin (n + 1), 1 ≤ t.val → x t = (-1 : ℝ) ^ t.val := by
    intro t ht; dsimp only [x, X]; unfold caterpillarTriv caterpillarStart
    have hne : t.val ≠ 0 := by omega
    have hle : t.val ≤ n := Nat.le_of_lt_succ t.isLt
    simp only [hne, ↓reduceIte, Fin.val_last, hle]
    have hpow : ε ^ (n - t.val) ≠ 0 := ne_of_gt (pow_pos hε0 _)
    field_simp [hpow]
  have hwn : |wTilde n| ≤ 1 := by
    have h := wTilde_feasible (n - 1)
    have h1 : (n - 1) + 1 = n := by omega
    rw [h1] at h
    linarith [abs_nonneg (wTilde (n - 1) - wTilde n)]
  have hdual := caterpillar_algebraic_dual_unpinned hε0 hε1 x a wTilde wTilde_zero
    (fun t => le_of_eq (wTilde_feasible t.val)) hwn
  -- Dropping the `t = 0` term (`(-1)^0 (w̃_0 - w̃_1) = 1 / 2`) leaves `2 α_n - 1 / 2 = 2 α_{n-1} + β_{n-1}`!
  have hval_eq :
      (∑ t : Fin n, (wTilde t.val - wTilde (t.val + 1)) * x t.castSucc) + wTilde n * x (Fin.last n) =
        2 * alphaSeq (n - 1) + betaSeq (n - 1) := by
    rw [alphaSeq_triv_eq hn, ← wTilde_alternating_sum n]
    let t0 : Fin n := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0),
      ← Finset.add_sum_erase (s := Finset.univ)
        (f := fun t : Fin n => (-1 : ℝ) ^ t.val * (wTilde t.val - wTilde (t.val + 1)))
        (Finset.mem_univ t0)]
    have hrest :
        ∑ t ∈ Finset.univ.erase t0, (wTilde t.val - wTilde (t.val + 1)) * x t.castSucc =
        ∑ t ∈ Finset.univ.erase t0, (-1 : ℝ) ^ t.val * (wTilde t.val - wTilde (t.val + 1)) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have hpos : 1 ≤ t.castSucc.val := by
        have hne : t.val ≠ 0 := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
        change 1 ≤ t.val; omega
      rw [hx_pos t.castSucc hpos, Fin.val_castSucc]; ring
    have ht0_x : x t0.castSucc = 0 := hx0
    have hlast_x : x (Fin.last n) = (-1 : ℝ) ^ n := by
      rw [hx_pos (Fin.last n) (by change 1 ≤ n; omega), Fin.val_last]
    have hw01 : (-1 : ℝ) ^ t0.val * (wTilde t0.val - wTilde (t0.val + 1)) = 1 / 2 := by
      dsimp only [t0]; unfold wTilde; norm_num
    rw [hrest, ht0_x, mul_zero, zero_add, hlast_x, hw01]; ring
  rw [hval_eq] at hdual
  have hgoal_eq :
      (1 - ε) * (2 * alphaSeq (n - 1) + betaSeq (n - 1)) * ε ^ n =
        ε ^ n * ((1 - ε) * (2 * alphaSeq (n - 1) + betaSeq (n - 1))) := by ring
  rw [hgoal_eq]
  exact le_trans (mul_le_mul_of_nonneg_left hdual (pow_nonneg (le_of_lt hε0) n)) hred

/-- **OP1' — Theorem P3-1 (Exact Matching Lower Bound for Pinned `Φ_pin,triv(n)` for EVERY `n ≥ 2`)**:
For EVERY `n ≥ 2`, EVERY `ε ∈ (0, 1)`, and EVERY **pinned** martingale `M` (`M 0 = X 0`) on
`caterpillarTriv n ε` (exact `Γ = ε^n`),
`(1 - ε) * 2 * (α_{n-1} + β_{n-1}) * ε^n ≤ E[max_{0 ≤ t ≤ n} |X_triv_t - M_t|]`.
Letting `ε ↓ 0` matches `op1prime_dual_pinned_upper` with EXACT EQUALITY `Φ_pin,triv(n) = 2(α_{n-1} + β_{n-1})`! -/
theorem op1prime_caterpillar_pin_triv_exact_lower {n : ℕ} (hn : 2 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    let P := caterpillarProb n ε hε0 hε1
    let F := caterpillarFiltration n
    let X := caterpillarTriv n ε
    ∀ M : Fin (n + 1) → Fin (n + 1) → ℝ,
      IsMartingale P F M →
      (∀ ω, M 0 ω = X 0 ω) →
      (1 - ε) * (2 * (alphaSeq (n - 1) + betaSeq (n - 1))) * ε ^ n ≤
        P.expect (pathSupDist X M) := by
  intro P F X M hM hM0
  have hX_adapt := caterpillarTriv_adapted n ε
  have hred := caterpillar_dinf_reduction hε0 hε1 hX_adapt (caterpillarTriv_dead n ε) hM
  dsimp only at hred
  let x : Fin (n + 1) → ℝ := fun t => X t (Fin.last n) / ε ^ (n - t.val)
  let a : Fin (n + 1) → ℝ := fun t => M t (Fin.last n) / ε ^ (n - t.val)
  have hx0 : x 0 = 0 := by dsimp only [x, X]; unfold caterpillarTriv; simp
  have ha0 : a 0 = 0 := by
    dsimp only [a]; rw [hM0 (Fin.last n)]; unfold X caterpillarTriv; simp
  have hx_pos : ∀ t : Fin (n + 1), 1 ≤ t.val → x t = (-1 : ℝ) ^ t.val := by
    intro t ht; dsimp only [x, X]; unfold caterpillarTriv caterpillarStart
    have hne : t.val ≠ 0 := by omega
    have hle : t.val ≤ n := Nat.le_of_lt_succ t.isLt
    simp only [hne, ↓reduceIte, Fin.val_last, hle]
    have hpow : ε ^ (n - t.val) ≠ 0 := ne_of_gt (pow_pos hε0 _)
    field_simp [hpow]
  -- Shifted pinned dual sequence: `w_pin 0 = 0`, `w_pin 1 = -1`, `w_pin t = wTilde (t - 2)` for `t ≥ 2`!
  let wPin : ℕ → ℝ := fun t => if t = 0 then 0 else if t = 1 then -1 else wTilde (t - 2)
  have hwPin_n : |wPin n| ≤ 1 := by
    dsimp only [wPin]
    have hne0 : n ≠ 0 := by omega
    have hne1 : n ≠ 1 := by omega
    simp only [hne0, hne1, ↓reduceIte]
    by_cases hn2 : n = 2
    · subst hn2; simp [wTilde_zero]
    · have h := wTilde_feasible (n - 3)
      have h1 : (n - 3) + 1 = n - 2 := by omega
      rw [h1] at h
      linarith [abs_nonneg (wTilde (n - 3) - wTilde (n - 2))]
  -- Since `a 0 = 0 = x 0`, at `t = 0` we only need `-wPin 1 * (a 0 - a 1) = a 0 - a 1 ≤ |a 0 - a 1|`!
  let t0 : Fin n := ⟨0, by omega⟩
  have htel :
      (-wPin 1 * (a t0.castSucc - a t0.succ)) +
      (∑ t ∈ Finset.univ.erase t0,
        ((wPin t.val - wPin (t.val + 1)) * (x t.castSucc - a t.castSucc) -
          wPin (t.val + 1) * (a t.castSucc - a t.succ))) +
        wPin n * (x (Fin.last n) - a (Fin.last n)) =
      (∑ t ∈ Finset.univ.erase t0, (wPin t.val - wPin (t.val + 1)) * x t.castSucc) +
        wPin n * x (Fin.last n) := by
    have ha_tel :
        ∑ t ∈ Finset.univ.erase t0, (wPin (t.val + 1) * a t.succ - wPin t.val * a t.castSucc) =
          wPin n * a (Fin.last n) - wPin 1 * a t0.succ := by
      have hall := fin_telescoping (fun s : Fin (n + 1) => wPin s.val * a s) (Fin.last n)
      have hall' : ∀ t : Fin n, t.castSucc < Fin.last n := fun t => by change t.val < n; exact t.isLt
      have hsum : ∑ t : Fin n, (wPin (t.val + 1) * a t.succ - wPin t.val * a t.castSucc) =
          wPin n * a (Fin.last n) - wPin 0 * a 0 := by simpa [hall'] using hall.symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0)] at hsum
      have hw0 : wPin 0 = 0 := by simp [wPin]
      have ht0_val : t0.val = 0 := rfl
      rw [hw0, ht0_val, zero_add, zero_mul, sub_zero] at hsum
      linarith
    have hsplit :
        ∑ t ∈ Finset.univ.erase t0,
          ((wPin t.val - wPin (t.val + 1)) * (x t.castSucc - a t.castSucc) -
            wPin (t.val + 1) * (a t.castSucc - a t.succ)) =
        (∑ t ∈ Finset.univ.erase t0, (wPin t.val - wPin (t.val + 1)) * x t.castSucc) +
        ∑ t ∈ Finset.univ.erase t0, (wPin (t.val + 1) * a t.succ - wPin t.val * a t.castSucc) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    have ha_t0 : a t0.castSucc = 0 := ha0
    rw [hsplit, ha_tel, ha_t0]; ring
  -- Evaluate the exact RHS value `= 1 + 2 α_{n-2} = 2 (α_{n-1} + β_{n-1})`!
  have hval_eq :
      (∑ t ∈ Finset.univ.erase t0, (wPin t.val - wPin (t.val + 1)) * x t.castSucc) +
        wPin n * x (Fin.last n) =
      2 * (alphaSeq (n - 1) + betaSeq (n - 1)) := by
    rw [alphaSeq_pin_eq hn, ← wTilde_alternating_sum (n - 2)]
    let t1 : Fin n := ⟨1, by omega⟩
    have ht1_mem : t1 ∈ Finset.univ.erase t0 :=
      Finset.mem_erase.mpr ⟨fun h => by have : (1 : ℕ) = 0 := congrArg Fin.val h; omega, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ ht1_mem]
    have ht1_term : (wPin t1.val - wPin (t1.val + 1)) * x t1.castSucc = 1 := by
      have hx1 : x t1.castSucc = -1 := by rw [hx_pos t1.castSucc (by simp [t1])]; simp [t1]
      rw [hx1]; dsimp only [wPin, t1]; simp [wTilde_zero]
    have hlast_term : wPin n * x (Fin.last n) = (-1 : ℝ) ^ (n - 2) * wTilde (n - 2) := by
      have hxn : x (Fin.last n) = (-1 : ℝ) ^ n := by
        rw [hx_pos (Fin.last n) (by change 1 ≤ n; omega), Fin.val_last]
      have hne0 : n ≠ 0 := by omega
      have hne1 : n ≠ 1 := by omega
      have hpow2 : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - 2) := by
        have heq : n = (n - 2) + 2 := by omega
        rw [heq, pow_add]; norm_num
      rw [hxn, hpow2]; dsimp only [wPin]; simp only [hne0, hne1, ↓reduceIte]; ring
    have hbij :
        ∑ t ∈ (Finset.univ.erase t0).erase t1, (wPin t.val - wPin (t.val + 1)) * x t.castSucc =
        ∑ s : Fin (n - 2), (-1 : ℝ) ^ s.val * (wTilde s.val - wTilde (s.val + 1)) := by
      symm
      refine Finset.sum_bij (fun (s : Fin (n - 2)) _ => (⟨s.val + 2, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
      · intro s _
        refine Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp [t1] at this,
          Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp [t0] at this, Finset.mem_univ _⟩⟩
      · intro s₁ _ s₂ _ heq
        have h : s₁.val + 2 = s₂.val + 2 := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro t ht
        have hne1 : t.val ≠ 1 := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
        have hne0 : t.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1 (Fin.ext h)
        refine ⟨⟨t.val - 2, by omega⟩, Finset.mem_univ _, Fin.ext (by change t.val - 2 + 2 = t.val; omega)⟩
      · intro s _
        have hx_s : x (⟨s.val + 2, by omega⟩ : Fin n).castSucc = (-1 : ℝ) ^ s.val := by
          rw [hx_pos _ (by change 1 ≤ s.val + 2; omega)]
          change (-1 : ℝ) ^ (s.val + 2) = (-1 : ℝ) ^ s.val
          rw [pow_add]; norm_num
        rw [hx_s]
        dsimp only [wPin]
        have hne0 : s.val + 2 ≠ 0 := by omega
        have hne1 : s.val + 2 ≠ 1 := by omega
        have hne0' : s.val + 2 + 1 ≠ 0 := by omega
        have hne1' : s.val + 2 + 1 ≠ 1 := by omega
        simp only [hne0, hne1, hne0', hne1', ↓reduceIte]
        have hsub1 : s.val + 2 - 2 = s.val := by omega
        have hsub2 : s.val + 2 + 1 - 2 = s.val + 1 := by omega
        rw [hsub1, hsub2]; ring
    rw [ht1_term, hlast_term, hbij]; ring
  -- Bound `(1 - ε) * LHS ≤ S(a)` term-by-term!
  have hS_ge :
      (1 - ε) * (2 * (alphaSeq (n - 1) + betaSeq (n - 1))) ≤
        (∑ t : Fin n, max ((1 - ε) * |x t.castSucc - a t.castSucc|) (|a t.castSucc - a t.succ|)) +
          |x (Fin.last n) - a (Fin.last n)| := by
    rw [← hval_eq, ← htel, ← Finset.add_sum_erase _ _ (Finset.mem_univ t0), mul_add, mul_add, Finset.mul_sum]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · -- `t = 0`: `(1 - ε) * (-wPin 1 * (a 0 - a 1)) ≤ |a 0 - a 1| ≤ max ...`
      have hw1 : wPin 1 = -1 := by simp [wPin]
      rw [hw1]
      have h1 : (1 - ε) * (-(-1 : ℝ) * (a t0.castSucc - a t0.succ)) ≤ |a t0.castSucc - a t0.succ| := by
        have hle := le_abs_self (a t0.castSucc - a t0.succ)
        nlinarith [abs_nonneg (a t0.castSucc - a t0.succ)]
      exact le_trans h1 (le_max_right _ _)
    · -- `t ≥ 1`: `|wPin t - wPin (t + 1)| + |wPin (t + 1)| = 1`!
      refine Finset.sum_le_sum fun t ht => ?_
      have ht_pos : 1 ≤ t.val := by
        have hne : t.val ≠ 0 := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h); omega
      have hfeas : |wPin t.val - wPin (t.val + 1)| + |wPin (t.val + 1)| ≤ 1 := by
        by_cases ht1 : t.val = 1
        · rw [ht1]; dsimp only [wPin]; simp [wTilde_zero]
        · have ht2 : 2 ≤ t.val := by omega
          dsimp only [wPin]
          have h1 : t.val ≠ 0 := by omega
          have h2 : t.val ≠ 1 := by omega
          have h3 : t.val + 1 ≠ 0 := by omega
          have h4 : t.val + 1 ≠ 1 := by omega
          simp only [h1, h2, h3, h4, ↓reduceIte]
          have hsub : t.val + 1 - 2 = (t.val - 2) + 1 := by omega
          rw [hsub]
          exact le_of_eq (wTilde_feasible (t.val - 2))
      let M := max ((1 - ε) * |x t.castSucc - a t.castSucc|) (|a t.castSucc - a t.succ|)
      have hM1 : (1 - ε) * |x t.castSucc - a t.castSucc| ≤ M := le_max_left _ _
      have hM2 : |a t.castSucc - a t.succ| ≤ M := le_max_right _ _
      have hM0 : 0 ≤ M := le_trans (abs_nonneg _) hM2
      have h1 : (1 - ε) * ((wPin t.val - wPin (t.val + 1)) * (x t.castSucc - a t.castSucc)) ≤
          |wPin t.val - wPin (t.val + 1)| * M := by
        have hle := le_abs_self ((1 - ε) * ((wPin t.val - wPin (t.val + 1)) * (x t.castSucc - a t.castSucc)))
        rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 1 - ε)] at hle
        nlinarith [abs_nonneg (wPin t.val - wPin (t.val + 1))]
      have h2 : -(1 - ε) * (wPin (t.val + 1) * (a t.castSucc - a t.succ)) ≤ |wPin (t.val + 1)| * M := by
        have hle := le_abs_self (-(1 - ε) * (wPin (t.val + 1) * (a t.castSucc - a t.succ)))
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < 1 - ε)] at hle
        have hle' : (1 - ε) * |a t.castSucc - a t.succ| ≤ |a t.castSucc - a t.succ| := by
          nlinarith [abs_nonneg (a t.castSucc - a t.succ)]
        nlinarith [abs_nonneg (wPin (t.val + 1))]
      have hsum : (|wPin t.val - wPin (t.val + 1)| + |wPin (t.val + 1)|) * M ≤ 1 * M :=
        mul_le_mul_of_nonneg_right hfeas hM0
      linarith
    · -- `t = n`
      have hle := le_abs_self ((1 - ε) * (wPin n * (x (Fin.last n) - a (Fin.last n))))
      rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 1 - ε)] at hle
      have h1 : (1 - ε) * |wPin n| ≤ 1 := by nlinarith [abs_nonneg (wPin n)]
      nlinarith [abs_nonneg (x (Fin.last n) - a (Fin.last n))]
  have hgoal_eq :
      (1 - ε) * (2 * (alphaSeq (n - 1) + betaSeq (n - 1))) * ε ^ n =
        ε ^ n * ((1 - ε) * (2 * (alphaSeq (n - 1) + betaSeq (n - 1)))) := by ring
  rw [hgoal_eq]
  exact le_trans (mul_le_mul_of_nonneg_left hS_ge (pow_nonneg (le_of_lt hε0) n)) hred

end OP1PrimeMatchingLowerBounds

end PracticalMartingales
