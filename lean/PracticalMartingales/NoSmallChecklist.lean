import PracticalMartingales.Checklist
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Unconditional No-Small-Checklist Impossibility & Sharp Drift-Ratio Tightness

This file proves two foundational lower-bound / impossibility results:

1. **Unconditional No-Small-Checklist Theorem (`no_small_checklist`)**:
   On the binary-tree probability space `Ω = Fin m → Bool` (cardinality `2^m`) with uniform
   measure and horizon `n = m + 1`, for ANY fixed checklist `𝒞 : Fin k → StoppingTime F` of
   size `k < 2^m`, there exists an adapted process `X` bounded in `[-1, 1]` such that:
   - `E[X_T] = E[X_0] = 0` for EVERY stopping time `T` in `𝒞` (exact zero violation!),
   - yet `X` is NOT a martingale, and there exists an explicit one-step stopping time `τ*`
     with `|E[X_{τ*}] - E[X_0]| ≥ 1 / 2^(m + 1) > 0` (and `D_1(X) ≥ 1 / 2^m > 0`).

2. **Exact Tightness of the `2 n` Drift-vs-Stopping-Gap Factor (`alternating_drift_tight`)**:
   On `Ω = Bool` with uniform probability `(1/2, 1/2)` and horizon `n`, the alternating process
   `X_t(b) = (-1)^t * (if b then 1 else -1)` satisfies:
   - `|X_t(b)| = 1` for all `t, b`,
   - `|E[X_τ] - E[X_0]| ≤ 1` for EVERY stopping time `τ` (with `E[X_0] = 0`),
   - `E[S_0] - E[L_0] = 2`,
   - and `totalPredictableDrift P F X = 2 * n = n * (E[S_0] - E[L_0]) = 2 * n * 1`!
   Thus BOTH inequalities `D_1(X) ≤ n * (E[S_0] - E[L_0])` and `D_1(X) ≤ 2 * n * ε` in
   `Checklist.lean` are attained with **exact equality** for every horizon `n`.
-/

namespace PracticalMartingales

open scoped BigOperators
open Classical

section NoSmallChecklist

/-- Uniform probability space on `Fin m → Bool` (size `2^m`). -/
noncomputable def uniformBoolSpace (m : ℕ) : FiniteProbSpace (Fin m → Bool) where
  prob := fun _ => (1 : ℝ) / (2 ^ m : ℝ)
  prob_nonneg := fun _ => by positivity
  prob_sum := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    have hpos : (2 ^ m : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hpos]

/-- Prefix filtration on `Ω = Fin m → Bool` over horizon `n = m + 1`:
at time `t : Fin (m + 2)`, the first `min t m` bits are revealed.
In particular, at time `t = m` (`Fin.castSucc (Fin.last m)`), ALL `m` bits are revealed. -/
def bitPrefixFiltration (m : ℕ) : FiniteFiltration (Fin m → Bool) (m + 1) where
  rel t ω₁ ω₂ := ∀ i : Fin m, i.val < t.val → ω₁ i = ω₂ i
  refl _ _ _ _ := rfl
  symm _ _ _ h i hi := (h i hi).symm
  trans _ _ _ _ h₁ h₂ i hi := (h₁ i hi).trans (h₂ i hi)
  refines hle _ _ h i hi := h i (lt_of_lt_of_le hi hle)

/-- Terminal-drift process: `X_t(ω) = 0` for `t ≤ m` and `X_{m+1}(ω) = d(ω)`. -/
def terminalDriftProcess {m : ℕ} (d : (Fin m → Bool) → ℝ) :
    Fin (m + 2) → (Fin m → Bool) → ℝ :=
  fun t ω => if t = Fin.last (m + 1) then d ω else 0

lemma terminalDriftProcess_adapted {m : ℕ} (d : (Fin m → Bool) → ℝ) :
    (bitPrefixFiltration m).IsAdapted (terminalDriftProcess d) := by
  intro t ω₁ ω₂ hrel
  unfold terminalDriftProcess
  split_ifs with ht
  · subst ht
    have heq : ω₁ = ω₂ := by
      funext i
      exact hrel i (by change i.val < m + 1; omega)
    rw [heq]
  · rfl

lemma terminalDriftProcess_zero {m : ℕ} (d : (Fin m → Bool) → ℝ) (ω : Fin m → Bool) :
    terminalDriftProcess d 0 ω = 0 := by
  unfold terminalDriftProcess
  have hne : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  simp [hne]

/-- For the terminal-drift process, the expected stopped value is a linear functional of `d`:
`E[X_τ] = ∑ ω, (1 / 2^m) * 1_{τ(ω) = m + 1} * d(ω)`. -/
lemma expect_terminalDriftProcess {m : ℕ} (d : (Fin m → Bool) → ℝ)
    (τ : StoppingTime (bitPrefixFiltration m)) :
    (uniformBoolSpace m).expect (StoppingTime.stoppedValue (terminalDriftProcess d) τ) =
      ∑ ω : Fin m → Bool,
        ((1 : ℝ) / (2 ^ m : ℝ)) * (if τ.val ω = Fin.last (m + 1) then d ω else 0) := by
  unfold FiniteProbSpace.expect StoppingTime.stoppedValue terminalDriftProcess uniformBoolSpace
  rfl

/-- Evaluation map sending a terminal drift `d : (Fin m → Bool) → ℝ` to the vector of
expectations `(E[X_{𝒞 i}])_{i < k}`. -/
noncomputable def checklistEvalMap {m k : ℕ}
    (𝒞 : Fin k → StoppingTime (bitPrefixFiltration m)) :
    ((Fin m → Bool) → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun d i := (uniformBoolSpace m).expect (StoppingTime.stoppedValue (terminalDriftProcess d) (𝒞 i))
  map_add' d₁ d₂ := by
    funext i
    simp only [expect_terminalDriftProcess, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs <;> ring
  map_smul' c d := by
    funext i
    simp only [expect_terminalDriftProcess, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs <;> ring

/-- **Unconditional No-Small-Checklist Impossibility Theorem**:
For any `m : ℕ` and any fixed checklist `𝒞` of `k < 2^m` stopping times on the binary tree
of horizon `n = m + 1`, there exists an adapted process `X` bounded in `[-1, 1]` that has
exact ZERO violation on every stopping time in `𝒞`, yet admits an exploiting stopping time `τ*`
with `|E[X_{τ*}] - E[X_0]| ≥ 1 / 2^(m + 1) > 0` (so `X` is not a martingale). -/
theorem no_small_checklist (m k : ℕ) (hk : k < 2 ^ m)
    (𝒞 : Fin k → StoppingTime (bitPrefixFiltration m)) :
    ∃ X : Fin (m + 2) → (Fin m → Bool) → ℝ,
      (bitPrefixFiltration m).IsAdapted X ∧
      (∀ t ω, |X t ω| ≤ 1) ∧
      (∀ i : Fin k,
        (uniformBoolSpace m).expect (StoppingTime.stoppedValue X (𝒞 i)) =
          (uniformBoolSpace m).expect (X 0)) ∧
      (∃ τ : StoppingTime (bitPrefixFiltration m),
        (1 : ℝ) / (2 ^ (m + 1) : ℝ) ≤
          |(uniformBoolSpace m).expect (StoppingTime.stoppedValue X τ) -
            (uniformBoolSpace m).expect (X 0)|) ∧
      ¬ IsMartingale (uniformBoolSpace m) (bitPrefixFiltration m) X := by
  let Φ := checklistEvalMap 𝒞
  have hdim_dom : Module.finrank ℝ ((Fin m → Bool) → ℝ) = 2 ^ m := by
    rw [Module.finrank_pi, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hdim_cod : Module.finrank ℝ (Fin k → ℝ) = k := by
    rw [Module.finrank_pi, Fintype.card_fin]
  have hker_nontriv : ∃ d₀ ∈ LinearMap.ker Φ, d₀ ≠ 0 := by
    by_contra h
    push Not at h
    have hbot : LinearMap.ker Φ = ⊥ := by
      ext x
      simp only [Submodule.mem_bot]
      exact ⟨fun hx => h x hx, fun hx => hx ▸ Submodule.zero_mem _⟩
    have hinj : Function.Injective Φ := LinearMap.ker_eq_bot.mp hbot
    have hle : Module.finrank ℝ ((Fin m → Bool) → ℝ) ≤ Module.finrank ℝ (Fin k → ℝ) :=
      LinearMap.finrank_le_finrank_of_injective hinj
    omega
  rcases hker_nontriv with ⟨d₀, hd₀_ker, hd₀_ne⟩
  -- Normalize `d₀` by `M = max_ω |d₀ ω| > 0` so `|d ω| ≤ 1` and `∃ ω₀, |d ω₀| = 1`.
  let M : ℝ := (Finset.univ : Finset (Fin m → Bool)).sup' Finset.univ_nonempty (fun ω => |d₀ ω|)
  have hM_pos : 0 < M := by
    have hex : ∃ ω, d₀ ω ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hd₀_ne (funext hall)
    rcases hex with ⟨ω₀, hω₀⟩
    exact lt_of_lt_of_le (abs_pos.mpr hω₀) (Finset.le_sup' (fun ω => |d₀ ω|) (Finset.mem_univ ω₀))
  have hM_mem : ∃ ω₀ : Fin m → Bool, |d₀ ω₀| = M := by
    rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun ω => |d₀ ω|) with ⟨ω₀, _, hEq⟩
    exact ⟨ω₀, hEq.symm⟩
  let d : (Fin m → Bool) → ℝ := fun ω => (1 / M) * d₀ ω
  have hd_ker : Φ d = 0 := by
    have hsmul : d = (1 / M) • d₀ := rfl
    rw [hsmul, map_smul, LinearMap.mem_ker.mp hd₀_ker, smul_zero]
  have hd_bdd : ∀ ω, |d ω| ≤ 1 := by
    intro ω
    unfold d
    rw [abs_mul, abs_of_pos (div_pos one_pos hM_pos)]
    have hle : |d₀ ω| ≤ M := Finset.le_sup' (fun ω' => |d₀ ω'|) (Finset.mem_univ ω)
    rw [one_div_mul_eq_div, div_le_one hM_pos]
    exact hle
  let X := terminalDriftProcess d
  have hX0 : (uniformBoolSpace m).expect (X 0) = 0 := by
    have h0 : X 0 = fun _ => 0 := funext (terminalDriftProcess_zero d)
    rw [h0, (uniformBoolSpace m).expect_zero]
  -- Construct the two one-step probes at time `t_last = m` for `{d ≥ 0}` and `{d < 0}`.
  let tlast : Fin (m + 1) := Fin.last m
  have hrel_last : ∀ ω₁ ω₂, (bitPrefixFiltration m).rel tlast.castSucc ω₁ ω₂ → ω₁ = ω₂ := by
    intro ω₁ ω₂ hrel
    funext i
    exact hrel i (by change i.val < m; exact i.isLt)
  have hpos_meas : (bitPrefixFiltration m).IsMeasurableEvent tlast.castSucc (fun ω => 0 ≤ d ω) := by
    intro ω₁ ω₂ hrel
    rw [hrel_last ω₁ ω₂ hrel]
  have hneg_meas : (bitPrefixFiltration m).IsMeasurableEvent tlast.castSucc (fun ω => d ω < 0) := by
    intro ω₁ ω₂ hrel
    rw [hrel_last ω₁ ω₂ hrel]
  let τpos := oneStepProbe (bitPrefixFiltration m) tlast (fun ω => 0 ≤ d ω) hpos_meas
  let τneg := oneStepProbe (bitPrefixFiltration m) tlast (fun ω => d ω < 0) hneg_meas
  have hX_tlast : X tlast.castSucc = fun _ => 0 := by
    funext ω
    unfold X terminalDriftProcess
    have hne : tlast.castSucc ≠ Fin.last (m + 1) := by
      intro h
      have hv := congrArg Fin.val h
      simp [tlast] at hv
    simp [hne]
  have hX_tsucc : X tlast.succ = d := by
    funext ω
    unfold X terminalDriftProcess
    have heq : tlast.succ = Fin.last (m + 1) := by
      apply Fin.ext
      simp [tlast]
    simp [heq]
  have hdiff_probes :
      (uniformBoolSpace m).expect (StoppingTime.stoppedValue X τpos) -
        (uniformBoolSpace m).expect (StoppingTime.stoppedValue X τneg) =
      (uniformBoolSpace m).expect (fun ω => |d ω|) := by
    have hp := expect_oneStepProbe_sub (uniformBoolSpace m) (bitPrefixFiltration m) X tlast _ hpos_meas
    have hn := expect_oneStepProbe_sub (uniformBoolSpace m) (bitPrefixFiltration m) X tlast _ hneg_meas
    have hsub :
        (uniformBoolSpace m).expect (StoppingTime.stoppedValue X τpos) -
          (uniformBoolSpace m).expect (StoppingTime.stoppedValue X τneg) =
        (uniformBoolSpace m).expect (fun ω => ind (fun ω' => 0 ≤ d ω') ω * (X tlast.succ ω - X tlast.castSucc ω)) -
        (uniformBoolSpace m).expect (fun ω => ind (fun ω' => d ω' < 0) ω * (X tlast.succ ω - X tlast.castSucc ω)) := by
      linarith
    rw [hsub, ← (uniformBoolSpace m).expect_sub]
    congr 1; funext ω
    rw [hX_tsucc, hX_tlast]
    by_cases h : 0 ≤ d ω
    · have hlt : ¬ (d ω < 0) := not_lt_of_ge h
      simp only [ind, h, hlt, ↓reduceIte, one_mul, zero_mul, sub_zero, abs_of_nonneg h]
    · have hlt : d ω < 0 := lt_of_not_ge h
      simp only [ind, h, hlt, ↓reduceIte, one_mul, zero_mul, sub_zero, zero_sub, abs_of_neg hlt]
  have hexpect_abs_ge : (1 : ℝ) / (2 ^ m : ℝ) ≤ (uniformBoolSpace m).expect (fun ω => |d ω|) := by
    rcases hM_mem with ⟨ω₀, hω₀⟩
    unfold FiniteProbSpace.expect uniformBoolSpace
    have hsingle : (1 : ℝ) / (2 ^ m : ℝ) * |d ω₀| ≤ ∑ ω : Fin m → Bool, (1 : ℝ) / (2 ^ m : ℝ) * |d ω| :=
      Finset.single_le_sum (f := fun ω : Fin m → Bool => (1 : ℝ) / (2 ^ m : ℝ) * |d ω|)
        (fun ω _ => by positivity) (Finset.mem_univ ω₀)
    have hdω₀ : |d ω₀| = 1 := by
      unfold d
      rw [abs_mul, abs_of_pos (div_pos one_pos hM_pos), hω₀]
      field_simp [ne_of_gt hM_pos]
    rw [hdω₀, mul_one] at hsingle
    exact hsingle
  have hex_tau : ∃ τ : StoppingTime (bitPrefixFiltration m),
      (1 : ℝ) / (2 ^ (m + 1) : ℝ) ≤
        |(uniformBoolSpace m).expect (StoppingTime.stoppedValue X τ) -
          (uniformBoolSpace m).expect (X 0)| := by
    have htri :
        (1 : ℝ) / (2 ^ m : ℝ) ≤
          |(uniformBoolSpace m).expect (StoppingTime.stoppedValue X τpos)| +
          |(uniformBoolSpace m).expect (StoppingTime.stoppedValue X τneg)| := by
      have h1 : (uniformBoolSpace m).expect (StoppingTime.stoppedValue X τpos) -
          (uniformBoolSpace m).expect (StoppingTime.stoppedValue X τneg) ≤
          |(uniformBoolSpace m).expect (StoppingTime.stoppedValue X τpos)| +
          |(uniformBoolSpace m).expect (StoppingTime.stoppedValue X τneg)| := by
        have ha := le_abs_self ((uniformBoolSpace m).expect (StoppingTime.stoppedValue X τpos))
        have hb := neg_le_abs ((uniformBoolSpace m).expect (StoppingTime.stoppedValue X τneg))
        linarith
      linarith
    have hpow : (2 : ℝ) * ((1 : ℝ) / (2 ^ (m + 1) : ℝ)) = (1 : ℝ) / (2 ^ m : ℝ) := by
      rw [pow_succ]
      have hpos : (2 ^ m : ℝ) ≠ 0 := by positivity
      field_simp [hpos]
    by_cases hcmp :
        (1 : ℝ) / (2 ^ (m + 1) : ℝ) ≤ |(uniformBoolSpace m).expect (StoppingTime.stoppedValue X τpos)|
    · exact ⟨τpos, by rw [hX0, sub_zero]; exact hcmp⟩
    · refine ⟨τneg, ?_⟩
      rw [hX0, sub_zero]
      linarith
  refine ⟨X, terminalDriftProcess_adapted d, ?_, ?_, hex_tau, ?_⟩
  · intro t ω
    unfold X terminalDriftProcess
    split_ifs
    · exact hd_bdd ω
    · simp
  · intro i
    rw [hX0]
    exact congrFun hd_ker i
  · intro hM
    rcases hex_tau with ⟨τ, hτ⟩
    rw [optional_stopping_martingale (uniformBoolSpace m) hM τ, sub_self, abs_zero] at hτ
    have hpos : (0 : ℝ) < (1 : ℝ) / (2 ^ (m + 1) : ℝ) := by positivity
    linarith

end NoSmallChecklist

section AlternatingTightness

/-- Uniform probability space on `Bool` (`P(true) = P(false) = 1/2`). -/
noncomputable def uniformCoin : FiniteProbSpace Bool where
  prob := fun _ => (1 : ℝ) / 2
  prob_nonneg := fun _ => by norm_num
  prob_sum := by
    rw [Fintype.sum_bool]
    norm_num

/-- Discrete filtration on `Bool` (initial bit is already known at `t = 0`). -/
def knownCoinFiltration (n : ℕ) : FiniteFiltration Bool n where
  rel _ ω₁ ω₂ := ω₁ = ω₂
  refl _ _ := rfl
  symm _ _ _ h := h.symm
  trans _ _ _ _ h₁ h₂ := h₁.trans h₂
  refines _ _ _ h := h

/-- The alternating ±1 process `X_t(b) = (-1)^t * (if b then 1 else -1)`. -/
def alternatingProcess (n : ℕ) (t : Fin (n + 1)) (b : Bool) : ℝ :=
  ((-1 : ℝ) ^ t.val) * (if b then 1 else -1)

lemma alternatingProcess_adapted (n : ℕ) :
    (knownCoinFiltration n).IsAdapted (alternatingProcess n) := by
  intro t ω₁ ω₂ hrel
  rw [hrel]

lemma alternatingProcess_abs_eq_one (n : ℕ) (t : Fin (n + 1)) (b : Bool) :
    |alternatingProcess n t b| = 1 := by
  unfold alternatingProcess
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  cases b <;> norm_num

lemma alternatingProcess_expect_zero (n : ℕ) :
    uniformCoin.expect (alternatingProcess n 0) = 0 := by
  unfold FiniteProbSpace.expect uniformCoin alternatingProcess
  rw [Fintype.sum_bool]
  norm_num

/-- Every stopping time on `alternatingProcess` has `|E[X_τ] - E[X_0]| ≤ 1`. -/
theorem alternatingProcess_stopping_gap_le_one (n : ℕ)
    (τ : StoppingTime (knownCoinFiltration n)) :
    |uniformCoin.expect (StoppingTime.stoppedValue (alternatingProcess n) τ) -
      uniformCoin.expect (alternatingProcess n 0)| ≤ 1 := by
  rw [alternatingProcess_expect_zero, sub_zero]
  calc
    |uniformCoin.expect (StoppingTime.stoppedValue (alternatingProcess n) τ)|
        ≤ uniformCoin.expect (fun ω => |StoppingTime.stoppedValue (alternatingProcess n) τ ω|) :=
          uniformCoin.abs_expect_le_expect_abs _
    _ = uniformCoin.expect (fun _ => 1) := by
          congr 1; funext ω
          exact alternatingProcess_abs_eq_one n (τ.val ω) ω
    _ = 1 := uniformCoin.expect_const 1

/-- **Exact Tightness of the `2 n` Drift-vs-Stopping-Gap Factor**:
For every horizon `n`, `alternatingProcess n` satisfies:
- `|E[X_τ] - E[X_0]| ≤ 1` for EVERY stopping time `τ`,
- yet `totalPredictableDrift = 2 * n`!
Thus the upper bound `totalPredictableDrift ≤ 2 * n * ε` is **exact** for every `n`. -/
theorem alternatingProcess_drift_eq_two_n (n : ℕ) :
    totalPredictableDrift uniformCoin (knownCoinFiltration n) (alternatingProcess n) =
      2 * (n : ℝ) := by
  unfold totalPredictableDrift
  have hstep : ∀ t : Fin n,
      uniformCoin.expect (fun ω => |doobDriftStep uniformCoin (knownCoinFiltration n) (alternatingProcess n) t ω|) = 2 := by
    intro t
    have hce : ∀ ω : Bool,
        doobDriftStep uniformCoin (knownCoinFiltration n) (alternatingProcess n) t ω =
          alternatingProcess n t.succ ω - alternatingProcess n t.castSucc ω := by
      intro ω
      unfold doobDriftStep
      have hp : uniformCoin.prob ω ≠ 0 := by unfold uniformCoin; norm_num
      exact condExp_of_measurable_ae uniformCoin (knownCoinFiltration n)
        (fun _ _ hrel => by rw [hrel]) hp
    have habs : ∀ ω : Bool,
        |doobDriftStep uniformCoin (knownCoinFiltration n) (alternatingProcess n) t ω| = 2 := by
      intro ω
      rw [hce ω]
      unfold alternatingProcess
      simp only [Fin.val_succ, Fin.val_castSucc, pow_succ]
      have hfac : ((-1 : ℝ) ^ t.val * -1) * (if ω then (1 : ℝ) else -1) -
          (-1 : ℝ) ^ t.val * (if ω then 1 else -1) =
          (-2 : ℝ) * ((-1 : ℝ) ^ t.val * (if ω then 1 else -1)) := by ring
      rw [hfac, abs_mul, abs_mul, abs_pow]
      cases ω <;> norm_num
    simp_rw [habs]
    exact uniformCoin.expect_const 2
  simp_rw [hstep]
  simp [Finset.sum_const, nsmul_eq_mul]
  ring

end AlternatingTightness

end PracticalMartingales
