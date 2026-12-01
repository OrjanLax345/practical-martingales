import PracticalMartingales.PositiveTheory

/-!
# Phase 2 OP3: Exact Linear Growth Rate `Φ(n) = Θ(n)` of `d_{∞,1}(X, M_n) / Γ(X)`

This file formalizes the complete resolution of Open Problem 3 (`notes/phase2_separations.md`,
Theorems P2-1 and P2-2):

1. **Theorem P2-1 (Sharp Linear Upper Bound via Snell-Midpoint Predictability)**:
   - `op3_snell_midpoint_dinf_upper`: for every horizon `n ≥ 1` and adapted process `X`,
     the Snell-midpoint martingale `M*` satisfies
     `E[max_{0 ≤ t ≤ n} |X_t - M*_t|] ≤ (n / 2) * (E[S_0] - E[L_0]) = (n / 2) * Osc(X)`,
     and consequently `≤ n * ε` whenever `∀ τ, |E[X_τ] - E[X_0]| ≤ ε`.
   - `op3_snell_midpoint_dinf_pinned_upper`: the pinned martingale `M^pin_t = M*_t + (X_0 - M*_0)`
     (with `M^pin_0 = X_0`) satisfies the same `(n / 2) * Osc(X)` bound for all `n ≥ 2`
     (and `≤ Osc(X)` for `n = 1`).

2. **Theorem P2-2 (Matching Linear Lower Bound via Alternating Geometric Caterpillar)**:
   On the `(n + 1)`-leaf geometric caterpillar space (`Ω = Fin (n + 1)`, trivial `F_0`)
   with parameter `ε ∈ (0, 1)`:
   - `op3_caterpillar_osc_lower` (`n ≥ 1`): `caterpillarStart n ε` is `[-1, 1]`-bounded with
     exact oscillation `E[S_0] - E[L_0] = 2 * ε ^ n`, and for EVERY martingale `M`,
     `((1 - ε) / 3) * n * (E[S_0] - E[L_0]) ≤ E[max_t |X_t - M_t|]`.
   - `op3_caterpillar_triv_lower` (`n ≥ 2`): `caterpillarTriv n ε` is `[-1, 1]`-bounded with
     trivial `F_0`, `X_0 = 0`, exact stopping gap `Γ = ε ^ n` (`∀ τ, |E[X_τ] - E[X_0]| ≤ ε ^ n`,
     attained with equality), and for EVERY martingale `M`,
     `((1 - ε) / 3) * (2 * n - 1) * ε ^ n ≤ E[max_t |X_t - M_t|]`.

Together, these prove `(2n - 1) / 3 ≤ Φ_triv(n) ≤ Φ_gen(n) ≤ n` and `n / 3 ≤ Φ_Osc(n) ≤ n / 2`
for all `n ≥ 2`, establishing `Φ(n) = Θ(n)`!
-/

namespace PracticalMartingales

open scoped BigOperators
open Classical

/-! ## Section 1: Pathwise Supremum Distance & Theorem P2-1 (Upper Bound) -/

section OP3UpperBound

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- Pathwise supremum `max_{0 ≤ t ≤ n} f_t(ω)`. -/
noncomputable def pathSup (f : Fin (n + 1) → Ω → ℝ) (ω : Ω) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun t : Fin (n + 1) => f t ω)

/-- Pathwise `ℓ_∞` error `max_{0 ≤ t ≤ n} |X_t(ω) - M_t(ω)|`. -/
noncomputable def pathSupDist (X M : Fin (n + 1) → Ω → ℝ) (ω : Ω) : ℝ :=
  pathSup (fun t ω => |X t ω - M t ω|) ω

omit [Fintype Ω] in
lemma le_pathSup (f : Fin (n + 1) → Ω → ℝ) (t : Fin (n + 1)) (ω : Ω) :
    f t ω ≤ pathSup f ω :=
  Finset.le_sup' (fun s : Fin (n + 1) => f s ω) (Finset.mem_univ t)

omit [Fintype Ω] in
lemma pathSup_le {f : Fin (n + 1) → Ω → ℝ} {ω : Ω} {b : ℝ}
    (h : ∀ t : Fin (n + 1), f t ω ≤ b) :
    pathSup f ω ≤ b :=
  Finset.sup'_le _ _ (fun t _ => h t)

omit [Fintype Ω] in
lemma le_pathSupDist (X M : Fin (n + 1) → Ω → ℝ) (t : Fin (n + 1)) (ω : Ω) :
    |X t ω - M t ω| ≤ pathSupDist X M ω :=
  le_pathSup (fun s ω' => |X s ω' - M s ω'|) t ω

omit [Fintype Ω] in
lemma pathSupDist_le {X M : Fin (n + 1) → Ω → ℝ} {ω : Ω} {b : ℝ}
    (h : ∀ t : Fin (n + 1), |X t ω - M t ω| ≤ b) :
    pathSupDist X M ω ≤ b :=
  pathSup_le h

/-- The Snell-spread martingale `N_t = M^U_t - M^L_t`. -/
private noncomputable def snellSpreadMartingale (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) (t : Fin (n + 1)) (ω : Ω) : ℝ :=
  doobMartingale P F (snell P F X) t ω - doobMartingale P F (lowerSnell P F X) t ω

private lemma snellSpreadMartingale_isMartingale (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {X : Fin (n + 1) → Ω → ℝ} (hadapt : F.IsAdapted X) :
    IsMartingale P F (snellSpreadMartingale P F X) := by
  have hMU := doobMartingale_isMartingale P F (snell_adapted P F hadapt)
  have hML := doobMartingale_isMartingale P F (lowerSnell_adapted P F hadapt)
  refine ⟨fun t ω₁ ω₂ hrel => ?_, fun t A hA => ?_⟩
  · unfold snellSpreadMartingale
    rw [hMU.1 t ω₁ ω₂ hrel, hML.1 t ω₁ ω₂ hrel]
  · have hsplit :
        P.expect (fun ω => ind A ω *
          (snellSpreadMartingale P F X t.succ ω - snellSpreadMartingale P F X t.castSucc ω)) =
        P.expect (fun ω => ind A ω *
          (doobMartingale P F (snell P F X) t.succ ω - doobMartingale P F (snell P F X) t.castSucc ω)) -
        P.expect (fun ω => ind A ω *
          (doobMartingale P F (lowerSnell P F X) t.succ ω - doobMartingale P F (lowerSnell P F X) t.castSucc ω)) := by
      rw [← P.expect_sub]
      congr 1; funext ω
      unfold snellSpreadMartingale
      ring
    rw [hsplit, hMU.2 t A hA, hML.2 t A hA, sub_self]

private lemma snellSpreadMartingale_nonneg (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {X : Fin (n + 1) → Ω → ℝ} (hadapt : F.IsAdapted X) (t : Fin (n + 1)) {ω : Ω}
    (hp : P.prob ω ≠ 0) :
    0 ≤ snellSpreadMartingale P F X t ω := by
  unfold snellSpreadMartingale
  linarith [doobMartingale_snell_ge P F hadapt t ω hp,
    doobMartingale_lowerSnell_le P F hadapt t ω hp]

private lemma snellSpreadMartingale_expect (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {X : Fin (n + 1) → Ω → ℝ} (hadapt : F.IsAdapted X) (t : Fin (n + 1)) :
    P.expect (snellSpreadMartingale P F X t) =
      P.expect (snell P F X 0) - P.expect (lowerSnell P F X 0) := by
  have hN := snellSpreadMartingale_isMartingale P F hadapt
  have hopt := optional_stopping_martingale P hN (StoppingTime.const F t)
  change P.expect (snellSpreadMartingale P F X t) = P.expect (snellSpreadMartingale P F X 0) at hopt
  rw [hopt]
  unfold snellSpreadMartingale
  rw [P.expect_sub]
  congr 1
  · congr 1; funext ω; exact doobMartingale_zero P F (snell P F X) ω
  · congr 1; funext ω; exact doobMartingale_zero P F (lowerSnell P F X) ω

/-- **Predictability Collapse at Terminal Step**:
Since `S_n = L_n = X_n`, the terminal spread `N_n = A^L_n - A^U_n` is `F_{n-1}`-measurable!
Hence `N_n = N_{n-1}` a.s. on every positive-probability outcome. -/
private lemma snellSpreadMartingale_last_eq_prev (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {X : Fin (n + 1) → Ω → ℝ} (hadapt : F.IsAdapted X) (hn : 1 ≤ n)
    {ω : Ω} (hp : P.prob ω ≠ 0) :
    let lastStep : Fin n := ⟨n - 1, by omega⟩
    snellSpreadMartingale P F X (Fin.last n) ω = snellSpreadMartingale P F X lastStep.castSucc ω := by
  intro lastStep
  have hsucc : lastStep.succ = Fin.last n := by
    apply Fin.ext; change (n - 1) + 1 = n; omega
  have hN_last_eq : ∀ ω', snellSpreadMartingale P F X lastStep.succ ω' =
      doobPredictable P F (lowerSnell P F X) lastStep.succ ω' -
      doobPredictable P F (snell P F X) lastStep.succ ω' := by
    intro ω'
    rw [hsucc]
    unfold snellSpreadMartingale doobMartingale lowerSnell
    rw [snell_last, snell_last]
    ring
  have hmeas : F.IsMeasurable lastStep.castSucc (snellSpreadMartingale P F X lastStep.succ) := by
    intro ω₁ ω₂ hrel
    rw [hN_last_eq ω₁, hN_last_eq ω₂,
      doobPredictable_predictable P F (lowerSnell P F X) lastStep ω₁ ω₂ hrel,
      doobPredictable_predictable P F (snell P F X) lastStep ω₁ ω₂ hrel]
  have hN := snellSpreadMartingale_isMartingale P F hadapt
  have hcond := (isMartingale_iff_condExp P F (snellSpreadMartingale P F X)).mp hN
  have hstep := hcond.2 lastStep ω hp
  have hmeas_ce := condExp_of_measurable_ae P F hmeas hp
  rw [← hsucc, ← hmeas_ce, hstep]

/-- **OP3 — Theorem P2-1 (Part 1, Unpinned Snell-Midpoint Predictability Bound)**:
For every horizon `n ≥ 1` and adapted process `X`, the Snell-midpoint martingale `M*` satisfies
`E[max_{0 ≤ t ≤ n} |X_t - M*_t|] ≤ (n / 2) * (E[S_0] - E[L_0]) = (n / 2) * Osc(X)`. -/
theorem op3_snell_midpoint_dinf_upper (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {X : Fin (n + 1) → Ω → ℝ} (hadapt : F.IsAdapted X) (hn : 1 ≤ n) :
    P.expect (pathSupDist X (snellMidpointMartingale P F X)) ≤
      ((n : ℝ) / 2) * (P.expect (snell P F X 0) - P.expect (lowerSnell P F X 0)) := by
  let lastStep : Fin n := ⟨n - 1, by omega⟩
  have hpt : ∀ ω, P.prob ω ≠ 0 →
      pathSupDist X (snellMidpointMartingale P F X) ω ≤
        (1 / 2 : ℝ) * ∑ s : Fin n, snellSpreadMartingale P F X s.castSucc ω := by
    intro ω hp
    refine pathSupDist_le fun t => ?_
    have hhi := doobMartingale_snell_ge P F hadapt t ω hp
    have hlo := doobMartingale_lowerSnell_le P F hadapt t ω hp
    have habs : |X t ω - snellMidpointMartingale P F X t ω| ≤
        (1 / 2 : ℝ) * snellSpreadMartingale P F X t ω := by
      unfold snellMidpointMartingale snellSpreadMartingale
      rw [abs_le]; constructor <;> linarith
    have hle_sum : snellSpreadMartingale P F X t ω ≤
        ∑ s : Fin n, snellSpreadMartingale P F X s.castSucc ω := by
      by_cases hlt : t.val < n
      · let s₀ : Fin n := ⟨t.val, hlt⟩
        have ht_eq : t = s₀.castSucc := Fin.ext rfl
        rw [ht_eq]
        exact Finset.single_le_sum
          (fun s _ => snellSpreadMartingale_nonneg P F hadapt s.castSucc hp)
          (Finset.mem_univ s₀)
      · have ht_eq : t = Fin.last n := by apply Fin.ext; change t.val = n; omega
        rw [ht_eq, snellSpreadMartingale_last_eq_prev P F hadapt hn hp]
        exact Finset.single_le_sum
          (fun s _ => snellSpreadMartingale_nonneg P F hadapt s.castSucc hp)
          (Finset.mem_univ lastStep)
    linarith
  calc
    P.expect (pathSupDist X (snellMidpointMartingale P F X))
        ≤ P.expect (fun ω => (1 / 2 : ℝ) * ∑ s : Fin n, snellSpreadMartingale P F X s.castSucc ω) :=
          P.expect_mono_ae hpt
    _ = (1 / 2 : ℝ) * ∑ s : Fin n, P.expect (snellSpreadMartingale P F X s.castSucc) := by
          rw [P.expect_const_mul, P.expect_sum]
    _ = (1 / 2 : ℝ) * ∑ _s : Fin n, (P.expect (snell P F X 0) - P.expect (lowerSnell P F X 0)) := by
          congr 1; refine Finset.sum_congr rfl fun s _ => snellSpreadMartingale_expect P F hadapt s.castSucc
    _ = ((n : ℝ) / 2) * (P.expect (snell P F X 0) - P.expect (lowerSnell P F X 0)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Corollary of Theorem P2-1 in terms of the stopping gap `Γ(X) ≤ ε`:
`E[max_{0 ≤ t ≤ n} |X_t - M*_t|] ≤ n * ε`. -/
theorem op3_snell_midpoint_dinf_upper_gamma (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {X : Fin (n + 1) → Ω → ℝ} (hadapt : F.IsAdapted X) (hn : 1 ≤ n) {ε : ℝ}
    (hgap : ∀ τ : StoppingTime F, |P.expect (τ.stoppedValue X) - P.expect (X 0)| ≤ ε) :
    P.expect (pathSupDist X (snellMidpointMartingale P F X)) ≤ (n : ℝ) * ε := by
  have h1 := op3_snell_midpoint_dinf_upper P F hadapt hn
  have hτ_max := expect_stoppedValue_optimalStoppingTime P F hadapt
  rcases exists_minimizing_stoppingTime P F hadapt with ⟨τ_min, hτ_min⟩
  have hhi : P.expect (snell P F X 0) - P.expect (X 0) ≤ ε := by
    rw [← hτ_max]; exact (abs_le.mp (hgap (optimalStoppingTime P F hadapt))).2
  have hlo : -ε ≤ P.expect (lowerSnell P F X 0) - P.expect (X 0) := by
    rw [← hτ_min]; exact (abs_le.mp (hgap τ_min)).1
  have hosc : P.expect (snell P F X 0) - P.expect (lowerSnell P F X 0) ≤ 2 * ε := by linarith
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
  calc
    P.expect (pathSupDist X (snellMidpointMartingale P F X))
        ≤ ((n : ℝ) / 2) * (P.expect (snell P F X 0) - P.expect (lowerSnell P F X 0)) := h1
    _ ≤ ((n : ℝ) / 2) * (2 * ε) := mul_le_mul_of_nonneg_left hosc hn_nonneg
    _ = (n : ℝ) * ε := by ring

/-- The pinned Snell-midpoint martingale `M^pin_t = M*_t + (X_0 - M*_0)`. -/
noncomputable def snellMidpointPinned (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) (t : Fin (n + 1)) (ω : Ω) : ℝ :=
  snellMidpointMartingale P F X t ω + (X 0 ω - snellMidpointMartingale P F X 0 ω)

@[simp]
lemma snellMidpointPinned_zero (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X : Fin (n + 1) → Ω → ℝ) (ω : Ω) :
    snellMidpointPinned P F X 0 ω = X 0 ω := by
  unfold snellMidpointPinned; ring

theorem snellMidpointPinned_isMartingale (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {X : Fin (n + 1) → Ω → ℝ} (hadapt : F.IsAdapted X) :
    IsMartingale P F (snellMidpointPinned P F X) := by
  have hM := snellMidpointMartingale_isMartingale P F hadapt
  refine ⟨fun t ω₁ ω₂ hrel => ?_, fun t A hA => ?_⟩
  · unfold snellMidpointPinned
    have h0 : F.rel 0 ω₁ ω₂ := F.refines (Fin.zero_le t) hrel
    rw [hM.1 t ω₁ ω₂ hrel, hadapt 0 ω₁ ω₂ h0, hM.1 0 ω₁ ω₂ h0]
  · have hinc : (fun ω => ind A ω *
        (snellMidpointPinned P F X t.succ ω - snellMidpointPinned P F X t.castSucc ω)) =
      fun ω => ind A ω *
        (snellMidpointMartingale P F X t.succ ω - snellMidpointMartingale P F X t.castSucc ω) := by
      funext ω; unfold snellMidpointPinned; ring
    rw [hinc]
    exact hM.2 t A hA

/-- **OP3 — Theorem P2-1 (Part 2, Pinned Snell-Midpoint Bound for `n ≥ 2`)**:
For every horizon `n ≥ 2` and adapted process `X`, the pinned martingale `M^pin`
(`M^pin_0 = X_0`) satisfies
`E[max_{0 ≤ t ≤ n} |X_t - M^pin_t|] ≤ (n / 2) * (E[S_0] - E[L_0])`. -/
theorem op3_snell_midpoint_dinf_pinned_upper (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {X : Fin (n + 1) → Ω → ℝ} (hadapt : F.IsAdapted X) (hn : 2 ≤ n) :
    P.expect (pathSupDist X (snellMidpointPinned P F X)) ≤
      ((n : ℝ) / 2) * (P.expect (snell P F X 0) - P.expect (lowerSnell P F X 0)) := by
  have hn1 : 1 ≤ n := by omega
  let zeroFin : Fin n := ⟨0, by omega⟩
  let lastStep : Fin n := ⟨n - 1, by omega⟩
  have hlast_ne : lastStep ≠ zeroFin := by
    intro h
    have : (n - 1 : ℕ) = 0 := congrArg Fin.val h
    omega
  have hpt : ∀ ω, P.prob ω ≠ 0 →
      pathSupDist X (snellMidpointPinned P F X) ω ≤
        (1 / 2 : ℝ) * ∑ s : Fin n, snellSpreadMartingale P F X s.castSucc ω := by
    intro ω hp
    refine pathSupDist_le fun t => ?_
    have hsum_nonneg : 0 ≤ ∑ s : Fin n, snellSpreadMartingale P F X s.castSucc ω :=
      Finset.sum_nonneg fun s _ => snellSpreadMartingale_nonneg P F hadapt s.castSucc hp
    by_cases ht0 : t = 0
    · rw [ht0, snellMidpointPinned_zero, sub_self, abs_zero]
      linarith
    · have hhi_t := doobMartingale_snell_ge P F hadapt t ω hp
      have hlo_t := doobMartingale_lowerSnell_le P F hadapt t ω hp
      have hhi_0 := doobMartingale_snell_ge P F hadapt 0 ω hp
      have hlo_0 := doobMartingale_lowerSnell_le P F hadapt 0 ω hp
      have hbound_t : |X t ω - snellMidpointMartingale P F X t ω| ≤
          (1 / 2 : ℝ) * snellSpreadMartingale P F X t ω := by
        unfold snellMidpointMartingale snellSpreadMartingale
        rw [abs_le]; constructor <;> linarith
      have hbound_0 : |X 0 ω - snellMidpointMartingale P F X 0 ω| ≤
          (1 / 2 : ℝ) * snellSpreadMartingale P F X 0 ω := by
        unfold snellMidpointMartingale snellSpreadMartingale
        rw [abs_le]; constructor <;> linarith
      have htri : |X t ω - snellMidpointPinned P F X t ω| ≤
          |X t ω - snellMidpointMartingale P F X t ω| +
          |X 0 ω - snellMidpointMartingale P F X 0 ω| := by
        have heq : X t ω - snellMidpointPinned P F X t ω =
            (X t ω - snellMidpointMartingale P F X t ω) -
            (X 0 ω - snellMidpointMartingale P F X 0 ω) := by
          unfold snellMidpointPinned; ring
        rw [heq]
        exact abs_sub _ _
      have hsplit_sum :
          ∑ s : Fin n, snellSpreadMartingale P F X s.castSucc ω =
            snellSpreadMartingale P F X 0 ω +
            ∑ s ∈ Finset.univ.erase zeroFin, snellSpreadMartingale P F X s.castSucc ω := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ zeroFin)]
        rfl
      have hle_rest : snellSpreadMartingale P F X t ω ≤
          ∑ s ∈ Finset.univ.erase zeroFin, snellSpreadMartingale P F X s.castSucc ω := by
        by_cases hlt : t.val < n
        · let s₀ : Fin n := ⟨t.val, hlt⟩
          have hs₀_ne : s₀ ≠ zeroFin := by
            intro h
            have hval : t.val = 0 := congrArg Fin.val h
            exact ht0 (Fin.ext hval)
          have ht_eq : t = s₀.castSucc := Fin.ext rfl
          rw [ht_eq]
          exact Finset.single_le_sum
            (fun s _ => snellSpreadMartingale_nonneg P F hadapt s.castSucc hp)
            (Finset.mem_erase.mpr ⟨hs₀_ne, Finset.mem_univ s₀⟩)
        · have ht_eq : t = Fin.last n := by apply Fin.ext; change t.val = n; omega
          rw [ht_eq, snellSpreadMartingale_last_eq_prev P F hadapt hn1 hp]
          exact Finset.single_le_sum
            (fun s _ => snellSpreadMartingale_nonneg P F hadapt s.castSucc hp)
            (Finset.mem_erase.mpr ⟨hlast_ne, Finset.mem_univ lastStep⟩)
      linarith
  calc
    P.expect (pathSupDist X (snellMidpointPinned P F X))
        ≤ P.expect (fun ω => (1 / 2 : ℝ) * ∑ s : Fin n, snellSpreadMartingale P F X s.castSucc ω) :=
          P.expect_mono_ae hpt
    _ = (1 / 2 : ℝ) * ∑ s : Fin n, P.expect (snellSpreadMartingale P F X s.castSucc) := by
          rw [P.expect_const_mul, P.expect_sum]
    _ = (1 / 2 : ℝ) * ∑ _s : Fin n, (P.expect (snell P F X 0) - P.expect (lowerSnell P F X 0)) := by
          congr 1; refine Finset.sum_congr rfl fun s _ => snellSpreadMartingale_expect P F hadapt s.castSucc
    _ = ((n : ℝ) / 2) * (P.expect (snell P F X 0) - P.expect (lowerSnell P F X 0)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end OP3UpperBound

/-! ## Section 2: Alternating Geometric Caterpillar & Theorem P2-2 (Lower Bounds) -/

section OP3CaterpillarLowerBound

/-- Geometric caterpillar probabilities on `Fin (n + 1)`:
dead leaf `k < n` has probability `ε^k (1 - ε)`, surviving leaf `Fin.last n` has probability `ε^n`. -/
def caterpillarProbFun (n : ℕ) (ε : ℝ) (ω : Fin (n + 1)) : ℝ :=
  if ω.val < n then ε ^ ω.val * (1 - ε) else ε ^ n

lemma caterpillarProbFun_pos {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (ω : Fin (n + 1)) :
    0 < caterpillarProbFun n ε ω := by
  unfold caterpillarProbFun
  split_ifs
  · exact mul_pos (pow_pos hε0 _) (by linarith)
  · exact pow_pos hε0 _

/-- Telescoping geometric sum `∑_{k < m} ε^k (1 - ε) = 1 - ε^m`. -/
private lemma geom_prefix_sum (ε : ℝ) (m : ℕ) :
    ∑ k : Fin m, ε ^ k.val * (1 - ε) = 1 - ε ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, pow_succ]
    ring

lemma caterpillarProbFun_sum (n : ℕ) (ε : ℝ) :
    ∑ ω : Fin (n + 1), caterpillarProbFun n ε ω = 1 := by
  rw [Fin.sum_univ_castSucc]
  have hlast : caterpillarProbFun n ε (Fin.last n) = ε ^ n := by
    unfold caterpillarProbFun; simp
  have hinit : ∑ k : Fin n, caterpillarProbFun n ε k.castSucc = 1 - ε ^ n := by
    have hcongr : ∑ k : Fin n, caterpillarProbFun n ε k.castSucc =
        ∑ k : Fin n, ε ^ k.val * (1 - ε) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold caterpillarProbFun
      simp only [Fin.val_castSucc, k.isLt, ↓reduceIte]
    rw [hcongr, geom_prefix_sum]
  rw [hinit, hlast]; ring

/-- The `(n + 1)`-leaf geometric caterpillar probability space. -/
noncomputable def caterpillarProb (n : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    FiniteProbSpace (Fin (n + 1)) where
  prob := caterpillarProbFun n ε
  prob_nonneg := fun ω => le_of_lt (caterpillarProbFun_pos hε0 hε1 ω)
  prob_sum := caterpillarProbFun_sum n ε

/-- The geometric caterpillar filtration:
at time `t`, outcomes with `ω ≥ t` form the surviving atom `E_t`, while exited leaves `ω < t`
are singleton atoms. In particular, `F_0` is trivial and `F_n` is discrete. -/
def caterpillarFiltration (n : ℕ) : FiniteFiltration (Fin (n + 1)) n where
  rel t ω₁ ω₂ := (t.val ≤ ω₁.val ∧ t.val ≤ ω₂.val) ∨ ω₁ = ω₂
  refl _ _ := Or.inr rfl
  symm _ _ _ h := by
    rcases h with ⟨h1, h2⟩ | rfl
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr rfl
  trans _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨ha, hb⟩ | rfl
    · rcases h₂ with ⟨_, hc⟩ | rfl
      · exact Or.inl ⟨ha, hc⟩
      · exact Or.inl ⟨ha, hb⟩
    · exact h₂
  refines hle _ _ h := by
    rcases h with ⟨h1, h2⟩ | rfl
    · exact Or.inl ⟨le_trans hle h1, le_trans hle h2⟩
    · exact Or.inr rfl

/-- `F_0` on the geometric caterpillar is trivial. -/
lemma caterpillarFiltration_trivial_zero (n : ℕ) (ω₁ ω₂ : Fin (n + 1)) :
    (caterpillarFiltration n).rel 0 ω₁ ω₂ :=
  Or.inl ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- Exact probability of the surviving atom `E_t = {ω | t ≤ ω}` is `ε^t`. -/
lemma caterpillar_surviving_sum (n : ℕ) (ε : ℝ) (t : Fin (n + 1)) :
    ∑ ω ∈ Finset.univ.filter (fun ω' : Fin (n + 1) => t.val ≤ ω'.val),
      caterpillarProbFun n ε ω = ε ^ t.val := by
  have hsplit :
      (∑ ω ∈ Finset.univ.filter (fun ω' : Fin (n + 1) => t.val ≤ ω'.val),
        caterpillarProbFun n ε ω) +
      (∑ ω ∈ Finset.univ.filter (fun ω' : Fin (n + 1) => ¬ (t.val ≤ ω'.val)),
        caterpillarProbFun n ε ω) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, caterpillarProbFun_sum]
  have hlt_sum :
      ∑ ω ∈ Finset.univ.filter (fun ω' : Fin (n + 1) => ¬ (t.val ≤ ω'.val)),
        caterpillarProbFun n ε ω = 1 - ε ^ t.val := by
    let e : Fin t.val → Fin (n + 1) := fun k => ⟨k.val, by omega⟩
    have hbij :
        ∑ ω ∈ Finset.univ.filter (fun ω' : Fin (n + 1) => ¬ (t.val ≤ ω'.val)),
          caterpillarProbFun n ε ω =
        ∑ k : Fin t.val, caterpillarProbFun n ε (e k) := by
      symm
      refine Finset.sum_bij (fun k _ => e k) ?_ ?_ ?_ ?_
      · intro k _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, e]; omega
      · intro k₁ _ k₂ _ heq
        have hval : (e k₁).val = (e k₂).val := congrArg Fin.val heq
        exact Fin.ext hval
      · intro ω hω
        have hlt : ω.val < t.val := by simp at hω; exact hω
        exact ⟨⟨ω.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    rw [hbij]
    have hcongr : ∑ k : Fin t.val, caterpillarProbFun n ε (e k) =
        ∑ k : Fin t.val, ε ^ k.val * (1 - ε) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold caterpillarProbFun e
      have hkn : k.val < n := by omega
      simp only [hkn, ↓reduceIte]
    rw [hcongr, geom_prefix_sum]
  linarith

lemma caterpillar_atom_surviving (n : ℕ) (t : Fin (n + 1)) {ω : Fin (n + 1)} (h : t.val ≤ ω.val) :
    (caterpillarFiltration n).atom t ω =
      Finset.univ.filter (fun ω' : Fin (n + 1) => t.val ≤ ω'.val) := by
  ext ω'
  rw [FiniteFiltration.mem_atom, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  change ((t.val ≤ ω.val ∧ t.val ≤ ω'.val) ∨ ω = ω') ↔ t.val ≤ ω'.val
  constructor
  · rintro (⟨_, h2⟩ | rfl)
    · exact h2
    · exact h
  · intro h2; exact Or.inl ⟨h, h2⟩

lemma caterpillar_atom_dead (n : ℕ) (t : Fin (n + 1)) {ω : Fin (n + 1)} (h : ω.val < t.val) :
    (caterpillarFiltration n).atom t ω = {ω} := by
  ext ω'
  rw [FiniteFiltration.mem_atom, Finset.mem_singleton]
  change ((t.val ≤ ω.val ∧ t.val ≤ ω'.val) ∨ ω = ω') ↔ ω' = ω
  constructor
  · rintro (⟨h1, _⟩ | rfl)
    · omega
    · rfl
  · rintro rfl; exact Or.inr rfl

lemma caterpillar_condExp_dead {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (t : Fin (n + 1)) (g : Fin (n + 1) → ℝ) {ω : Fin (n + 1)} (h : ω.val < t.val) :
    condExp (caterpillarProb n ε hε0 hε1) (caterpillarFiltration n) t g ω = g ω := by
  unfold condExp atomProb
  rw [caterpillar_atom_dead n t h, Finset.sum_singleton, Finset.sum_singleton]
  have hp : (caterpillarProb n ε hε0 hε1).prob ω ≠ 0 :=
    ne_of_gt (caterpillarProbFun_pos hε0 hε1 ω)
  field_simp [hp]

/-- Exact one-step conditional expectation on the surviving atom `E_t`:
for any `F_{t+1}`-measurable function `g`,
`E[g | F_t](v_n) = (1 - ε) * g(d_{t+1}) + ε * g(v_n)`. -/
lemma caterpillar_condExp_surviving {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (t : Fin n) {g : Fin (n + 1) → ℝ} (hg : (caterpillarFiltration n).IsMeasurable t.succ g) :
    condExp (caterpillarProb n ε hε0 hε1) (caterpillarFiltration n) t.castSucc g (Fin.last n) =
      (1 - ε) * g t.castSucc + ε * g (Fin.last n) := by
  let P := caterpillarProb n ε hε0 hε1
  let F := caterpillarFiltration n
  have ht_le : t.castSucc.val ≤ (Fin.last n).val := Nat.le_of_lt t.isLt
  have hatom : F.atom t.castSucc (Fin.last n) =
      Finset.univ.filter (fun ω' : Fin (n + 1) => t.val ≤ ω'.val) :=
    caterpillar_atom_surviving n t.castSucc ht_le
  have hap : atomProb P F t.castSucc (Fin.last n) = ε ^ t.val := by
    unfold atomProb; rw [hatom]
    exact caterpillar_surviving_sum n ε t.castSucc
  have hmem : t.castSucc ∈ Finset.univ.filter (fun ω' : Fin (n + 1) => t.val ≤ ω'.val) := by
    simp
  have herase :
      (Finset.univ.filter (fun ω' : Fin (n + 1) => t.val ≤ ω'.val)).erase t.castSucc =
      Finset.univ.filter (fun ω' : Fin (n + 1) => t.succ.val ≤ ω'.val) := by
    ext ω'
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
    constructor
    · rintro ⟨hne, hle⟩
      have hne' : ω'.val ≠ t.val := fun h => hne (Fin.ext h)
      omega
    · intro hle
      refine ⟨fun h => ?_, by omega⟩
      have := congrArg Fin.val h
      simp at this; omega
  have hnum :
      ∑ ω' ∈ F.atom t.castSucc (Fin.last n), P.prob ω' * g ω' =
        ε ^ t.val * ((1 - ε) * g t.castSucc + ε * g (Fin.last n)) := by
    rw [hatom, ← Finset.add_sum_erase _ _ hmem, herase]
    have hprob_t : P.prob t.castSucc = ε ^ t.val * (1 - ε) := by
      show caterpillarProbFun n ε t.castSucc = _
      unfold caterpillarProbFun
      simp only [Fin.val_castSucc, t.isLt, ↓reduceIte]
    have hrest :
        ∑ ω' ∈ Finset.univ.filter (fun ω' : Fin (n + 1) => t.succ.val ≤ ω'.val), P.prob ω' * g ω' =
          ε ^ (t.val + 1) * g (Fin.last n) := by
      have hcongr :
          ∑ ω' ∈ Finset.univ.filter (fun ω' : Fin (n + 1) => t.succ.val ≤ ω'.val), P.prob ω' * g ω' =
          ∑ ω' ∈ Finset.univ.filter (fun ω' : Fin (n + 1) => t.succ.val ≤ ω'.val),
            P.prob ω' * g (Fin.last n) := by
        refine Finset.sum_congr rfl fun ω' hω' => ?_
        congr 1
        have hle' : t.succ.val ≤ ω'.val := (Finset.mem_filter.mp hω').2
        have hrel : F.rel t.succ ω' (Fin.last n) := Or.inl ⟨hle', Nat.le_of_lt_succ t.succ.isLt⟩
        exact hg ω' (Fin.last n) hrel
      rw [hcongr, ← Finset.sum_mul]
      have hsum := caterpillar_surviving_sum n ε t.succ
      change (∑ ω' ∈ Finset.univ.filter (fun ω' : Fin (n + 1) => t.succ.val ≤ ω'.val),
        caterpillarProbFun n ε ω') * g (Fin.last n) = _
      rw [hsum, Fin.val_succ]
    rw [hprob_t, hrest, pow_succ]
    ring
  unfold condExp
  rw [hnum, hap]
  have hpow : ε ^ t.val ≠ 0 := ne_of_gt (pow_pos hε0 _)
  field_simp [hpow]

/-- Exact martingale recurrence along the surviving chain of the caterpillar:
`M_t(v_n) = (1 - ε) * M_{t+1}(d_{t+1}) + ε * M_{t+1}(v_n)`. -/
lemma caterpillar_martingale_recurrence {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {M : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hM : IsMartingale (caterpillarProb n ε hε0 hε1) (caterpillarFiltration n) M)
    (t : Fin n) :
    M t.castSucc (Fin.last n) =
      (1 - ε) * M t.succ t.castSucc + ε * M t.succ (Fin.last n) := by
  have hcond := (isMartingale_iff_condExp _ _ M).mp hM
  have hp : (caterpillarProb n ε hε0 hε1).prob (Fin.last n) ≠ 0 :=
    ne_of_gt (caterpillarProbFun_pos hε0 hε1 (Fin.last n))
  rw [← hcond.2 t (Fin.last n) hp]
  exact caterpillar_condExp_surviving hε0 hε1 t (hM.1 t.succ)

/-- **Core Telescoping Reduction for Any Martingale on the Geometric Caterpillar**:
For any adapted process `X` vanishing on dead leaves (`X s ω = 0` for `ω < s`) and ANY
martingale `M`, writing `x_t := X_t(v_n) / ε^{n - t}` and `a_t := M_t(v_n) / ε^{n - t}`,
`ε^n * (∑_{t < n} max((1 - ε) |x_t - a_t|, |a_t - a_{t+1}|) + |x_n - a_n|) ≤ E[max_s |X_s - M_s|]`. -/
lemma caterpillar_dinf_reduction {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {X M : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hX_adapt : (caterpillarFiltration n).IsAdapted X)
    (hX_dead : ∀ t ω, ω.val < t.val → X t ω = 0)
    (hM : IsMartingale (caterpillarProb n ε hε0 hε1) (caterpillarFiltration n) M) :
    let x : Fin (n + 1) → ℝ := fun t => X t (Fin.last n) / ε ^ (n - t.val)
    let a : Fin (n + 1) → ℝ := fun t => M t (Fin.last n) / ε ^ (n - t.val)
    ε ^ n * ((∑ t : Fin n, max ((1 - ε) * |x t.castSucc - a t.castSucc|)
      (|a t.castSucc - a t.succ|)) + |x (Fin.last n) - a (Fin.last n)|) ≤
      (caterpillarProb n ε hε0 hε1).expect (pathSupDist X M) := by
  intro x a
  let P := caterpillarProb n ε hε0 hε1
  let F := caterpillarFiltration n
  -- Expand expectation over `Fin (n + 1)` into `n` dead leaves + surviving leaf `Fin.last n`
  unfold FiniteProbSpace.expect
  rw [Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
  refine add_le_add ?_ ?_
  · -- Dead leaves `t.castSucc` (`0 ≤ t < n`)
    refine Finset.sum_le_sum fun t _ => ?_
    have hprob_t : P.prob t.castSucc = ε ^ t.val * (1 - ε) := by
      show caterpillarProbFun n ε t.castSucc = _
      unfold caterpillarProbFun; simp only [Fin.val_castSucc, t.isLt, ↓reduceIte]
    -- At time `t.castSucc`, `t.castSucc` is still in the surviving atom `E_t`, so `X_t(d_{t+1}) = X_t(v_n)` and `M_t(d_{t+1}) = M_t(v_n)`
    have hrel_t : F.rel t.castSucc t.castSucc (Fin.last n) :=
      Or.inl ⟨le_rfl, Nat.le_of_lt t.isLt⟩
    have hX_eq : X t.castSucc t.castSucc = X t.castSucc (Fin.last n) :=
      hX_adapt t.castSucc _ _ hrel_t
    have hM_eq : M t.castSucc t.castSucc = M t.castSucc (Fin.last n) :=
      hM.1 t.castSucc _ _ hrel_t
    -- At time `t.succ`, `t.castSucc` is dead so `X_{t+1}(d_{t+1}) = 0`
    have hX_zero : X t.succ t.castSucc = 0 :=
      hX_dead t.succ t.castSucc (by simp)
    -- Both time `t.castSucc` and time `t.succ` lower-bound `pathSupDist X M t.castSucc`
    have hle1 : |X t.castSucc (Fin.last n) - M t.castSucc (Fin.last n)| ≤
        pathSupDist X M t.castSucc := by
      rw [← hX_eq, ← hM_eq]; exact le_pathSupDist X M t.castSucc t.castSucc
    have hle2 : |M t.succ t.castSucc| ≤ pathSupDist X M t.castSucc := by
      have h := le_pathSupDist X M t.succ t.castSucc
      rw [hX_zero, zero_sub, abs_neg] at h
      exact h
    -- Telescoping identity: `a t - a (t+1) = (1 - ε) * M_{t+1}(d_{t+1}) / ε^{n - t}`
    have hpow_ne : ε ^ (n - t.val) ≠ 0 := ne_of_gt (pow_pos hε0 _)
    have hpow_pos : 0 < ε ^ (n - t.val) := pow_pos hε0 _
    have hpow_split : ε ^ (n - t.val) = ε * ε ^ (n - (t.val + 1)) := by
      have hsub : n - t.val = (n - (t.val + 1)) + 1 := by omega
      rw [hsub, pow_succ]; ring
    have hpow_prod : ε ^ t.val * ε ^ (n - t.val) = ε ^ n := by
      rw [← pow_add]; congr 1; omega
    have htel : a t.castSucc - a t.succ =
        (1 - ε) * M t.succ t.castSucc / ε ^ (n - t.val) := by
      have hrec := caterpillar_martingale_recurrence hε0 hε1 hM t
      dsimp only [a]
      simp only [Fin.val_castSucc, Fin.val_succ]
      rw [hrec, hpow_split]
      have h1 : ε ≠ 0 := ne_of_gt hε0
      have h2 : ε ^ (n - (t.val + 1)) ≠ 0 := ne_of_gt (pow_pos hε0 _)
      field_simp [h1, h2]; ring
    rw [hprob_t]
    have hmax_le :
        ε ^ n * max ((1 - ε) * |x t.castSucc - a t.castSucc|) (|a t.castSucc - a t.succ|) ≤
        ε ^ t.val * (1 - ε) * pathSupDist X M t.castSucc := by
      rw [mul_max_of_nonneg _ _ (le_of_lt (pow_pos hε0 n)), max_le_iff]
      constructor
      · have hlhs : ε ^ n * ((1 - ε) * |x t.castSucc - a t.castSucc|) =
            ε ^ t.val * (1 - ε) * |X t.castSucc (Fin.last n) - M t.castSucc (Fin.last n)| := by
          dsimp only [x, a]
          simp only [Fin.val_castSucc]
          rw [← sub_div, abs_div, abs_of_pos hpow_pos, ← hpow_prod]
          field_simp [hpow_ne]
        rw [hlhs]
        exact mul_le_mul_of_nonneg_left hle1 (mul_nonneg (pow_nonneg (le_of_lt hε0) _) (by linarith))
      · have hlhs : ε ^ n * |a t.castSucc - a t.succ| =
            ε ^ t.val * (1 - ε) * |M t.succ t.castSucc| := by
          rw [htel, abs_div, abs_mul, abs_of_pos (by linarith : 0 < 1 - ε),
            abs_of_pos hpow_pos, ← hpow_prod]
          field_simp [hpow_ne]
        rw [hlhs]
        exact mul_le_mul_of_nonneg_left hle2 (mul_nonneg (pow_nonneg (le_of_lt hε0) _) (by linarith))
    exact hmax_le
  · -- Surviving leaf `Fin.last n`
    have hprob_n : P.prob (Fin.last n) = ε ^ n := by
      show caterpillarProbFun n ε (Fin.last n) = _; unfold caterpillarProbFun; simp
    have hxn : x (Fin.last n) = X (Fin.last n) (Fin.last n) := by
      dsimp only [x]; simp
    have han : a (Fin.last n) = M (Fin.last n) (Fin.last n) := by
      dsimp only [a]; simp
    rw [hprob_n, hxn, han]
    exact mul_le_mul_of_nonneg_left (le_pathSupDist X M (Fin.last n) (Fin.last n))
      (pow_nonneg (le_of_lt hε0) n)

/-- Snell envelope vanishes on dead leaves for any process vanishing on dead leaves. -/
lemma caterpillar_snell_dead_zero {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {X : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hX_dead : ∀ t ω, ω.val < t.val → X t ω = 0) :
    ∀ t ω, ω.val < t.val → snell (caterpillarProb n ε hε0 hε1) (caterpillarFiltration n) X t ω = 0 := by
  let P := caterpillarProb n ε hε0 hε1
  let F := caterpillarFiltration n
  suffices h : ∀ k : ℕ, ∀ t : Fin (n + 1), n - t.val = k →
      ∀ ω, ω.val < t.val → snell P F X t ω = 0 by
    intro t ω hlt; exact h (n - t.val) t rfl ω hlt
  intro k
  induction k with
  | zero =>
    intro t ht ω hlt
    have ht_eq : t = Fin.last n := by apply Fin.ext; change t.val = n; omega
    rw [ht_eq, snell_last]
    exact hX_dead (Fin.last n) ω (by rw [← ht_eq]; exact hlt)
  | succ k ih =>
    intro t ht ω hlt
    have hlt_n : t.val < n := by omega
    let s : Fin n := ⟨t.val, hlt_n⟩
    have ht_eq : t = s.castSucc := Fin.ext rfl
    rw [ht_eq, snell_castSucc]
    have hX0 : X s.castSucc ω = 0 := hX_dead s.castSucc ω (by rw [← ht_eq]; exact hlt)
    have hce : condExp P F s.castSucc (snell P F X s.succ) ω = snell P F X s.succ ω :=
      caterpillar_condExp_dead hε0 hε1 s.castSucc _ (by rw [← ht_eq]; exact hlt)
    have hnext : snell P F X s.succ ω = 0 :=
      ih s.succ (by change n - (t.val + 1) = k; omega) ω (by change ω.val < t.val + 1; omega)
    rw [hX0, hce, hnext, max_self]

/-- Exact backward Snell recursion along the surviving chain of the caterpillar:
`S_t(v_n) = max(X_t(v_n), ε * S_{t+1}(v_n))`. -/
lemma caterpillar_snell_surviving_step {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {X : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hX_adapt : (caterpillarFiltration n).IsAdapted X)
    (hX_dead : ∀ t ω, ω.val < t.val → X t ω = 0) (t : Fin n) :
    snell (caterpillarProb n ε hε0 hε1) (caterpillarFiltration n) X t.castSucc (Fin.last n) =
      max (X t.castSucc (Fin.last n))
        (ε * snell (caterpillarProb n ε hε0 hε1) (caterpillarFiltration n) X t.succ (Fin.last n)) := by
  let P := caterpillarProb n ε hε0 hε1
  let F := caterpillarFiltration n
  rw [snell_castSucc]
  have hS_adapt := snell_adapted P F hX_adapt
  rw [caterpillar_condExp_surviving hε0 hε1 t (hS_adapt t.succ)]
  have hdead : snell P F X t.succ t.castSucc = 0 :=
    caterpillar_snell_dead_zero hε0 hε1 hX_dead t.succ t.castSucc (by simp)
  rw [hdead, mul_zero, zero_add]

/-! ### Construction (b): `Osc`-Extremal Alternating Caterpillar `caterpillarStart` (`n ≥ 1`) -/

/-- Alternating caterpillar `X_start`: `X_t(ω) = (-1)^t * ε^{n - t}` if `t ≤ ω`, else `0`. -/
def caterpillarStart (n : ℕ) (ε : ℝ) (t ω : Fin (n + 1)) : ℝ :=
  if t.val ≤ ω.val then (-1 : ℝ) ^ t.val * ε ^ (n - t.val) else 0

lemma caterpillarStart_adapted (n : ℕ) (ε : ℝ) :
    (caterpillarFiltration n).IsAdapted (caterpillarStart n ε) := by
  intro t ω₁ ω₂ hrel
  unfold caterpillarStart
  rcases hrel with ⟨h1, h2⟩ | rfl
  · simp [h1, h2]
  · rfl

lemma caterpillarStart_bounded {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (t ω : Fin (n + 1)) :
    |caterpillarStart n ε t ω| ≤ 1 := by
  unfold caterpillarStart
  split_ifs
  · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (pow_pos hε0 _)]
    exact pow_le_one₀ (le_of_lt hε0) (le_of_lt hε1)
  · simp

lemma caterpillarStart_dead (n : ℕ) (ε : ℝ) (t ω : Fin (n + 1)) (h : ω.val < t.val) :
    caterpillarStart n ε t ω = 0 := by
  unfold caterpillarStart
  have hnot : ¬ (t.val ≤ ω.val) := by omega
  simp [hnot]

/-- Exact Snell envelope on `caterpillarStart` (and `-caterpillarStart`) for all `t < n`:
`S_t(v_n) = ε^{n - t}`! -/
lemma caterpillarStart_snell_surviving {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    ∀ t : Fin n,
      snell (caterpillarProb n ε hε0 hε1) (caterpillarFiltration n)
        (fun s ω => sgn * caterpillarStart n ε s ω) t.castSucc (Fin.last n) = ε ^ (n - t.val) := by
  let P := caterpillarProb n ε hε0 hε1
  let F := caterpillarFiltration n
  let Y : Fin (n + 1) → Fin (n + 1) → ℝ := fun s ω => sgn * caterpillarStart n ε s ω
  have hY_adapt : F.IsAdapted Y := fun s ω₁ ω₂ hrel =>
    congrArg (sgn * ·) (caterpillarStart_adapted n ε s ω₁ ω₂ hrel)
  have hY_dead : ∀ s ω, ω.val < s.val → Y s ω = 0 := fun s ω hlt => by
    simp [Y, caterpillarStart_dead n ε s ω hlt]
  suffices h : ∀ k : ℕ, ∀ t : Fin n, n - 1 - t.val = k →
      snell P F Y t.castSucc (Fin.last n) = ε ^ (n - t.val) by
    intro t; exact h (n - 1 - t.val) t rfl
  intro k
  induction k with
  | zero =>
    intro t ht
    have ht_val : t.val = n - 1 := by omega
    have hsucc : t.succ = Fin.last n := by apply Fin.ext; change t.val + 1 = n; omega
    rw [caterpillar_snell_surviving_step hε0 hε1 hY_adapt hY_dead t, hsucc, snell_last]
    have hsub1 : n - t.val = 1 := by omega
    have h1 : Y t.castSucc (Fin.last n) = sgn * (-1 : ℝ) ^ (n - 1) * ε := by
      dsimp only [Y]; unfold caterpillarStart
      have hle : t.val ≤ n := Nat.le_of_lt t.isLt
      simp only [Fin.val_castSucc, Fin.val_last, hle, ↓reduceIte]
      rw [hsub1, ht_val, pow_one]
      ring
    have h2 : ε * Y (Fin.last n) (Fin.last n) = -(sgn * (-1 : ℝ) ^ (n - 1) * ε) := by
      dsimp only [Y]; unfold caterpillarStart
      simp only [Fin.val_last, le_refl, ↓reduceIte, Nat.sub_self, pow_zero, mul_one]
      have hn_eq : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn_eq, pow_succ]
      ring
    rw [h1, h2, hsub1, pow_one]
    have hval : sgn * (-1 : ℝ) ^ (n - 1) = 1 ∨ sgn * (-1 : ℝ) ^ (n - 1) = -1 := by
      rcases neg_one_pow_eq_or ℝ (n - 1) with hp | hp <;> rcases hsgn with rfl | rfl <;>
        simp [hp]
    rcases hval with hv | hv
    · rw [hv, one_mul]; exact max_eq_left (by linarith)
    · rw [hv]; simp only [neg_mul, one_mul, neg_neg]; exact max_eq_right (by linarith)
  | succ k ih =>
    intro t ht
    have hlt_n1 : t.val + 1 < n := by omega
    let t' : Fin n := ⟨t.val + 1, hlt_n1⟩
    have hsucc : t.succ = t'.castSucc := Fin.ext rfl
    rw [caterpillar_snell_surviving_step hε0 hε1 hY_adapt hY_dead t, hsucc,
      ih t' (by change n - 1 - (t.val + 1) = k; omega)]
    have hpow : ε * ε ^ (n - (t.val + 1)) = ε ^ (n - t.val) := by
      have hsub : n - t.val = (n - (t.val + 1)) + 1 := by omega
      rw [hsub, pow_succ]; ring
    change max (Y t.castSucc (Fin.last n)) (ε * ε ^ (n - (t.val + 1))) = ε ^ (n - t.val)
    rw [hpow]
    refine max_eq_right ?_
    dsimp only [Y]; unfold caterpillarStart
    have hle : t.val ≤ n := Nat.le_of_lt t.isLt
    simp only [Fin.val_castSucc, Fin.val_last, hle, ↓reduceIte]
    have hval : sgn * (-1 : ℝ) ^ t.val ≤ 1 := by
      rcases neg_one_pow_eq_or ℝ t.val with hp | hp <;> rcases hsgn with rfl | rfl <;>
        simp [hp]
    nlinarith [pow_pos hε0 (n - t.val)]

/-- **OP3 — Theorem P2-2(b) (Alternating Geometric Caterpillar `Osc` Lower Bound)**:
For EVERY horizon `n ≥ 1`, EVERY `ε ∈ (0, 1)`, and EVERY martingale `M` on the caterpillar:
1. `caterpillarStart n ε` is adapted and `[-1, 1]`-bounded;
2. `E[S_0] = ε^n` and `E[L_0] = -ε^n`, so `Osc(X) = 2 * ε^n`;
3. `((1 - ε) / 3) * n * (E[S_0] - E[L_0]) ≤ E[max_{0 ≤ t ≤ n} |X_t - M_t|]`. -/
theorem op3_caterpillar_osc_lower {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let P := caterpillarProb n ε hε0 hε1
    let F := caterpillarFiltration n
    let X := caterpillarStart n ε
    F.IsAdapted X ∧
    (∀ t ω, |X t ω| ≤ 1) ∧
    P.expect (snell P F X 0) = ε ^ n ∧
    P.expect (lowerSnell P F X 0) = -(ε ^ n) ∧
    (∀ M : Fin (n + 1) → Fin (n + 1) → ℝ,
      IsMartingale P F M →
      ((1 - ε) / 3) * (n : ℝ) * (P.expect (snell P F X 0) - P.expect (lowerSnell P F X 0)) ≤
        P.expect (pathSupDist X M)) := by
  intro P F X
  have hX_adapt := caterpillarStart_adapted n ε
  have hX_bdd := caterpillarStart_bounded (n := n) hε0 hε1
  let z0 : Fin n := ⟨0, by omega⟩
  have hS0_val : ∀ ω, snell P F X 0 ω = ε ^ n := by
    intro ω
    have hrel : F.rel 0 ω (Fin.last n) := caterpillarFiltration_trivial_zero n ω (Fin.last n)
    rw [snell_adapted P F hX_adapt 0 ω (Fin.last n) hrel]
    have h0 : (0 : Fin (n + 1)) = z0.castSucc := Fin.ext rfl
    rw [h0]
    have hs := caterpillarStart_snell_surviving (n := n) hε0 hε1 1 (Or.inl rfl) z0
    have hfun : (fun s ω' => (1 : ℝ) * caterpillarStart n ε s ω') = X := by
      funext s ω'; simp [X]
    rw [hfun] at hs
    simpa [z0] using hs
  have hL0_val : ∀ ω, lowerSnell P F X 0 ω = -(ε ^ n) := by
    intro ω
    have hrel : F.rel 0 ω (Fin.last n) := caterpillarFiltration_trivial_zero n ω (Fin.last n)
    rw [lowerSnell_adapted P F hX_adapt 0 ω (Fin.last n) hrel]
    unfold lowerSnell
    have h0 : (0 : Fin (n + 1)) = z0.castSucc := Fin.ext rfl
    rw [h0]
    have hs := caterpillarStart_snell_surviving (n := n) hε0 hε1 (-1) (Or.inr rfl) z0
    have hfun : (fun s ω' => (-1 : ℝ) * caterpillarStart n ε s ω') = fun s ω' => -X s ω' := by
      funext s ω'; simp [X]
    rw [hfun] at hs
    have : snell P F (fun s ω' => -X s ω') z0.castSucc (Fin.last n) = ε ^ n := by
      simpa [z0] using hs
    linarith
  have hES0 : P.expect (snell P F X 0) = ε ^ n := by
    rw [show snell P F X 0 = fun _ => ε ^ n from funext hS0_val, P.expect_const]
  have hEL0 : P.expect (lowerSnell P F X 0) = -(ε ^ n) := by
    rw [show lowerSnell P F X 0 = fun _ => -(ε ^ n) from funext hL0_val, P.expect_const]
  refine ⟨hX_adapt, hX_bdd, hES0, hEL0, ?_⟩
  intro M hM
  rw [hES0, hEL0]
  have hred := caterpillar_dinf_reduction hε0 hε1 hX_adapt (caterpillarStart_dead n ε) hM
  dsimp only at hred
  let x : Fin (n + 1) → ℝ := fun t => X t (Fin.last n) / ε ^ (n - t.val)
  let a : Fin (n + 1) → ℝ := fun t => M t (Fin.last n) / ε ^ (n - t.val)
  have hx_val : ∀ t : Fin (n + 1), x t = (-1 : ℝ) ^ t.val := by
    intro t
    dsimp only [x, X]; unfold caterpillarStart
    have hle : t.val ≤ n := Nat.le_of_lt_succ t.isLt
    simp only [Fin.val_last, hle, ↓reduceIte]
    have hpow : ε ^ (n - t.val) ≠ 0 := ne_of_gt (pow_pos hε0 _)
    field_simp [hpow]
  -- Algebraic lower bound: `S(a) ≥ 2 * (1 - ε) / 3 * n`
  have hS_lower :
      (2 * (1 - ε) / 3) * (n : ℝ) ≤
        (∑ t : Fin n, max ((1 - ε) * |x t.castSucc - a t.castSucc|) (|a t.castSucc - a t.succ|)) +
        |x (Fin.last n) - a (Fin.last n)| := by
    have hmax_each : ∀ t : Fin n,
        (2 * (1 - ε) / 3) * |x t.castSucc - a t.castSucc| +
          ((1 - ε) / 3) * |a t.castSucc - a t.succ| ≤
        max ((1 - ε) * |x t.castSucc - a t.castSucc|) (|a t.castSucc - a t.succ|) := by
      intro t
      have h1 : (1 - ε) * |x t.castSucc - a t.castSucc| ≤
          max ((1 - ε) * |x t.castSucc - a t.castSucc|) (|a t.castSucc - a t.succ|) := le_max_left _ _
      have h2 : |a t.castSucc - a t.succ| ≤
          max ((1 - ε) * |x t.castSucc - a t.castSucc|) (|a t.castSucc - a t.succ|) := le_max_right _ _
      have hnonneg : 0 ≤ |a t.castSucc - a t.succ| := abs_nonneg _
      nlinarith
    have hsum1 :
        ∑ t : Fin n, ((2 * (1 - ε) / 3) * |x t.castSucc - a t.castSucc| +
            ((1 - ε) / 3) * |a t.castSucc - a t.succ|) ≤
          ∑ t : Fin n, max ((1 - ε) * |x t.castSucc - a t.castSucc|) (|a t.castSucc - a t.succ|) :=
      Finset.sum_le_sum fun t _ => hmax_each t
    -- Split `2 * (1 - ε) / 3 * ∑_{t < n} |x_t - a_t| + |x_n - a_n|` into `n` full triples!
    have hshift :
        ∑ t : Fin n, |x t.castSucc - a t.castSucc| + |x (Fin.last n) - a (Fin.last n)| =
          |x 0 - a 0| + ∑ t : Fin n, |x t.succ - a t.succ| := by
      rw [← Fin.sum_univ_castSucc (f := fun t : Fin (n + 1) => |x t - a t|), Fin.sum_univ_succ]
    have htri_sum :
        (2 * (1 - ε) / 3) * (n : ℝ) ≤
          ((1 - ε) / 3) * ∑ t : Fin n,
            (|x t.castSucc - a t.castSucc| + |a t.castSucc - a t.succ| + |x t.succ - a t.succ|) := by
      have hterm : ∀ t : Fin n,
          (2 : ℝ) ≤ |x t.castSucc - a t.castSucc| + |a t.castSucc - a t.succ| + |x t.succ - a t.succ| := by
        intro t
        have hgap2 : |x t.castSucc - x t.succ| = 2 := by
          rw [hx_val, hx_val]
          simp only [Fin.val_castSucc, Fin.val_succ, pow_succ]
          rcases neg_one_pow_eq_or ℝ t.val with h | h <;> rw [h] <;> norm_num
        have htri1 : |x t.castSucc - a t.succ| ≤ |x t.castSucc - a t.castSucc| + |a t.castSucc - a t.succ| := by
          have := abs_add_le (x t.castSucc - a t.castSucc) (a t.castSucc - a t.succ)
          simpa using this
        have htri2 : |x t.castSucc - x t.succ| ≤ |x t.castSucc - a t.succ| + |x t.succ - a t.succ| := by
          have := abs_add_le (x t.castSucc - a t.succ) (a t.succ - x t.succ)
          rw [abs_sub_comm (a t.succ) (x t.succ)] at this
          simpa using this
        linarith
      have hle : ∑ _t : Fin n, (2 : ℝ) ≤
          ∑ t : Fin n, (|x t.castSucc - a t.castSucc| + |a t.castSucc - a t.succ| + |x t.succ - a t.succ|) :=
        Finset.sum_le_sum fun t _ => hterm t
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
      have hpos : 0 ≤ (1 - ε) / 3 := by linarith
      nlinarith
    have hrearr :
        ((1 - ε) / 3) * ∑ t : Fin n,
          (|x t.castSucc - a t.castSucc| + |a t.castSucc - a t.succ| + |x t.succ - a t.succ|) ≤
        (∑ t : Fin n, ((2 * (1 - ε) / 3) * |x t.castSucc - a t.castSucc| +
            ((1 - ε) / 3) * |a t.castSucc - a t.succ|)) +
          |x (Fin.last n) - a (Fin.last n)| := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      have h0 : 0 ≤ |x 0 - a 0| := abs_nonneg _
      have hn_abs : 0 ≤ |x (Fin.last n) - a (Fin.last n)| := abs_nonneg _
      nlinarith
    linarith
  have hgoal_eq :
      ((1 - ε) / 3) * (n : ℝ) * (ε ^ n - -(ε ^ n)) = ε ^ n * ((2 * (1 - ε) / 3) * (n : ℝ)) := by
    ring
  rw [hgoal_eq]
  exact le_trans (mul_le_mul_of_nonneg_left hS_lower (pow_nonneg (le_of_lt hε0) n)) hred

/-! ### Construction (a): Trivial-`F_0`, `Γ`-Extremal Alternating Caterpillar `caterpillarTriv` (`n ≥ 2`) -/

/-- Trivial-`F_0` `Γ`-extremal caterpillar: `X_0 = 0`, and `X_t = caterpillarStart n ε t` for `t ≥ 1`. -/
def caterpillarTriv (n : ℕ) (ε : ℝ) (t ω : Fin (n + 1)) : ℝ :=
  if t.val = 0 then 0 else caterpillarStart n ε t ω

lemma caterpillarTriv_adapted (n : ℕ) (ε : ℝ) :
    (caterpillarFiltration n).IsAdapted (caterpillarTriv n ε) := by
  intro t ω₁ ω₂ hrel
  unfold caterpillarTriv
  split_ifs
  · rfl
  · exact caterpillarStart_adapted n ε t ω₁ ω₂ hrel

lemma caterpillarTriv_bounded {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (t ω : Fin (n + 1)) :
    |caterpillarTriv n ε t ω| ≤ 1 := by
  unfold caterpillarTriv
  split_ifs
  · simp
  · exact caterpillarStart_bounded hε0 hε1 t ω

lemma caterpillarTriv_dead (n : ℕ) (ε : ℝ) (t ω : Fin (n + 1)) (h : ω.val < t.val) :
    caterpillarTriv n ε t ω = 0 := by
  unfold caterpillarTriv
  split_ifs
  · rfl
  · exact caterpillarStart_dead n ε t ω h

/-- For `t ≥ 1`, `caterpillarTriv` and `caterpillarStart` have identical Snell envelopes! -/
private lemma caterpillarTriv_snell_eq_start {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (sgn : ℝ) :
    ∀ t : Fin (n + 1), 1 ≤ t.val → ∀ ω,
      snell (caterpillarProb n ε hε0 hε1) (caterpillarFiltration n)
        (fun s ω' => sgn * caterpillarTriv n ε s ω') t ω =
      snell (caterpillarProb n ε hε0 hε1) (caterpillarFiltration n)
        (fun s ω' => sgn * caterpillarStart n ε s ω') t ω := by
  let P := caterpillarProb n ε hε0 hε1
  let F := caterpillarFiltration n
  suffices h : ∀ k : ℕ, ∀ t : Fin (n + 1), n - t.val = k → 1 ≤ t.val → ∀ ω,
      snell P F (fun s ω' => sgn * caterpillarTriv n ε s ω') t ω =
      snell P F (fun s ω' => sgn * caterpillarStart n ε s ω') t ω by
    intro t ht ω; exact h (n - t.val) t rfl ht ω
  intro k
  induction k with
  | zero =>
    intro t ht h1 ω
    have ht_eq : t = Fin.last n := by apply Fin.ext; change t.val = n; omega
    rw [ht_eq, snell_last, snell_last]
    unfold caterpillarTriv
    have hne : n ≠ 0 := by omega
    simp only [Fin.val_last, hne, ↓reduceIte]
  | succ k ih =>
    intro t ht h1 ω
    have hlt_n : t.val < n := by omega
    let s : Fin n := ⟨t.val, hlt_n⟩
    have ht_eq : t = s.castSucc := Fin.ext rfl
    rw [ht_eq, snell_castSucc, snell_castSucc]
    have hne : s.val ≠ 0 := by change t.val ≠ 0; omega
    have hX : sgn * caterpillarTriv n ε s.castSucc ω = sgn * caterpillarStart n ε s.castSucc ω := by
      unfold caterpillarTriv; simp only [Fin.val_castSucc, hne, ↓reduceIte]
    have hnext : snell P F (fun u ω' => sgn * caterpillarTriv n ε u ω') s.succ =
        snell P F (fun u ω' => sgn * caterpillarStart n ε u ω') s.succ := by
      funext ω'
      exact ih s.succ (by change n - (t.val + 1) = k; omega) (by change 1 ≤ t.val + 1; omega) ω'
    rw [hX, hnext]

/-- **OP3 — Theorem P2-2(a) (Trivial-`F_0` `Γ`-Extremal Alternating Geometric Caterpillar)**:
For EVERY horizon `n ≥ 2`, EVERY `ε ∈ (0, 1)`, and EVERY martingale `M` on the caterpillar:
1. `caterpillarTriv n ε` is adapted, `[-1, 1]`-bounded, has `X_0 ≡ 0`, and trivial `F_0`;
2. Exact stopping gap `Γ(X) = ε^n`: `∀ τ, |E[X_τ] - E[X_0]| ≤ ε^n` and `∃ τ, E[X_τ] - E[X_0] = ε^n`;
3. `((1 - ε) / 3) * (2 * n - 1) * ε^n ≤ E[max_{0 ≤ t ≤ n} |X_t - M_t|]`.
Letting `ε ↓ 0` yields `Φ_triv(n) ≥ (2n - 1) / 3`, matching `Φ_triv(n) ≤ n` up to a constant! -/
theorem op3_caterpillar_triv_lower {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let P := caterpillarProb n ε hε0 hε1
    let F := caterpillarFiltration n
    let X := caterpillarTriv n ε
    F.IsAdapted X ∧
    (∀ t ω, |X t ω| ≤ 1) ∧
    (∀ ω, X 0 ω = 0) ∧
    (∀ τ : StoppingTime F, |P.expect (τ.stoppedValue X) - P.expect (X 0)| ≤ ε ^ n) ∧
    (∃ τ : StoppingTime F, P.expect (τ.stoppedValue X) - P.expect (X 0) = ε ^ n) ∧
    (∀ M : Fin (n + 1) → Fin (n + 1) → ℝ,
      IsMartingale P F M →
      ((1 - ε) / 3) * (2 * (n : ℝ) - 1) * ε ^ n ≤ P.expect (pathSupDist X M)) := by
  intro P F X
  have hX_adapt := caterpillarTriv_adapted n ε
  have hX_bdd := caterpillarTriv_bounded (n := n) hε0 hε1
  have hX_zero : ∀ ω, X 0 ω = 0 := fun ω => by simp [X, caterpillarTriv]
  have hEX0 : P.expect (X 0) = 0 := by
    rw [show X 0 = fun _ => (0 : ℝ) from funext hX_zero, P.expect_const]
  -- Exact Snell values at `t = 0`: `S_0 ≡ ε^n`, `L_0 ≡ -ε^n`
  let t0 : Fin n := ⟨0, by omega⟩
  let t1 : Fin n := ⟨1, by omega⟩
  have ht0_succ : t0.succ = t1.castSucc := Fin.ext rfl
  have hS0_val : ∀ ω, snell P F X 0 ω = ε ^ n := by
    intro ω
    have hrel : F.rel 0 ω (Fin.last n) := caterpillarFiltration_trivial_zero n ω (Fin.last n)
    rw [snell_adapted P F hX_adapt 0 ω (Fin.last n) hrel]
    have h0 : (0 : Fin (n + 1)) = t0.castSucc := Fin.ext rfl
    rw [h0, caterpillar_snell_surviving_step hε0 hε1 hX_adapt (caterpillarTriv_dead n ε) t0,
      ht0_succ]
    have heq1 : snell P F X t1.castSucc (Fin.last n) =
        snell P F (caterpillarStart n ε) t1.castSucc (Fin.last n) := by
      have h := caterpillarTriv_snell_eq_start (n := n) hε0 hε1 1 t1.castSucc (by simp [t1]) (Fin.last n)
      simpa [X] using h
    have hs1 : snell P F (caterpillarStart n ε) t1.castSucc (Fin.last n) = ε ^ (n - 1) := by
      have h := caterpillarStart_snell_surviving (n := n) hε0 hε1 1 (Or.inl rfl) t1
      simpa [t1] using h
    rw [heq1, hs1, show caterpillarTriv n ε t0.castSucc (Fin.last n) = 0 from hX_zero (Fin.last n)]
    have hpow : ε * ε ^ (n - 1) = ε ^ n := by
      have hsub : n = (n - 1) + 1 := by omega
      conv_rhs => rw [hsub, pow_succ]
      ring
    rw [hpow]
    exact max_eq_right (le_of_lt (pow_pos hε0 n))
  have hL0_val : ∀ ω, lowerSnell P F X 0 ω = -(ε ^ n) := by
    intro ω
    have hrel : F.rel 0 ω (Fin.last n) := caterpillarFiltration_trivial_zero n ω (Fin.last n)
    rw [lowerSnell_adapted P F hX_adapt 0 ω (Fin.last n) hrel]
    unfold lowerSnell
    have h0 : (0 : Fin (n + 1)) = t0.castSucc := Fin.ext rfl
    rw [h0]
    have hneg_adapt : F.IsAdapted (fun s ω' => -X s ω') := fun s ω₁ ω₂ hr =>
      congrArg Neg.neg (hX_adapt s ω₁ ω₂ hr)
    have hneg_dead : ∀ s ω', ω'.val < s.val → -X s ω' = 0 := fun s ω' hlt => by
      dsimp only [X]; rw [caterpillarTriv_dead n ε s ω' hlt, neg_zero]
    rw [caterpillar_snell_surviving_step hε0 hε1 hneg_adapt hneg_dead t0, ht0_succ]
    have heq1 : snell P F (fun s ω' => -X s ω') t1.castSucc (Fin.last n) =
        snell P F (fun s ω' => -caterpillarStart n ε s ω') t1.castSucc (Fin.last n) := by
      have h := caterpillarTriv_snell_eq_start (n := n) hε0 hε1 (-1) t1.castSucc (by simp [t1]) (Fin.last n)
      simpa [X] using h
    have hs1 : snell P F (fun s ω' => -caterpillarStart n ε s ω') t1.castSucc (Fin.last n) = ε ^ (n - 1) := by
      have h := caterpillarStart_snell_surviving (n := n) hε0 hε1 (-1) (Or.inr rfl) t1
      simpa [t1] using h
    have hneg0 : -X t0.castSucc (Fin.last n) = 0 := by
      have hz : X t0.castSucc (Fin.last n) = 0 := hX_zero (Fin.last n)
      rw [hz, neg_zero]
    rw [heq1, hs1, hneg0]
    have hpow : ε * ε ^ (n - 1) = ε ^ n := by
      have hsub : n = (n - 1) + 1 := by omega
      conv_rhs => rw [hsub, pow_succ]
      ring
    rw [hpow, max_eq_right (le_of_lt (pow_pos hε0 n))]
  have hES0 : P.expect (snell P F X 0) = ε ^ n := by
    rw [show snell P F X 0 = fun _ => ε ^ n from funext hS0_val, P.expect_const]
  have hEL0 : P.expect (lowerSnell P F X 0) = -(ε ^ n) := by
    rw [show lowerSnell P F X 0 = fun _ => -(ε ^ n) from funext hL0_val, P.expect_const]
  have hgap : ∀ τ : StoppingTime F, |P.expect (τ.stoppedValue X) - P.expect (X 0)| ≤ ε ^ n := by
    intro τ
    rw [hEX0, sub_zero, abs_le]
    constructor
    · have hlo := expect_lowerSnell_zero_le_expect_stoppedValue P F hX_adapt τ
      linarith
    · have hhi := expect_stoppedValue_le_expect_snell_zero P F hX_adapt τ
      linarith
  have hattain : ∃ τ : StoppingTime F, P.expect (τ.stoppedValue X) - P.expect (X 0) = ε ^ n := by
    refine ⟨optimalStoppingTime P F hX_adapt, ?_⟩
    rw [expect_stoppedValue_optimalStoppingTime P F hX_adapt, hES0, hEX0, sub_zero]
  refine ⟨hX_adapt, hX_bdd, hX_zero, hgap, hattain, ?_⟩
  -- Lower bound on `E[pathSupDist X M]` for EVERY martingale `M`!
  intro M hM
  have hred := caterpillar_dinf_reduction hε0 hε1 hX_adapt (caterpillarTriv_dead n ε) hM
  dsimp only at hred
  let x : Fin (n + 1) → ℝ := fun t => X t (Fin.last n) / ε ^ (n - t.val)
  let a : Fin (n + 1) → ℝ := fun t => M t (Fin.last n) / ε ^ (n - t.val)
  have hx0 : x 0 = 0 := by dsimp only [x]; rw [hX_zero, zero_div]
  have hx_pos : ∀ t : Fin (n + 1), 1 ≤ t.val → x t = (-1 : ℝ) ^ t.val := by
    intro t ht
    dsimp only [x, X]; unfold caterpillarTriv caterpillarStart
    have hne : t.val ≠ 0 := by omega
    have hle : t.val ≤ n := Nat.le_of_lt_succ t.isLt
    simp only [hne, ↓reduceIte, Fin.val_last, hle]
    have hpow : ε ^ (n - t.val) ≠ 0 := ne_of_gt (pow_pos hε0 _)
    field_simp [hpow]
  -- Split the sum `∑_{t < n}` at `t = 0` (`t0`) and `1 ≤ t < n` (the remaining `n - 1` terms)
  have hS_lower :
      ((1 - ε) / 3) * (2 * (n : ℝ) - 1) ≤
        (∑ t : Fin n, max ((1 - ε) * |x t.castSucc - a t.castSucc|) (|a t.castSucc - a t.succ|)) +
        |x (Fin.last n) - a (Fin.last n)| := by
    -- Extract `t = 0` from the `Fin n` sum using `Finset.add_sum_erase`
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0)]
    -- Bound the `t = 0` term: `max((1 - ε)|a_0|, |a_0 - a_1|) ≥ ((1 - ε) / 3) * |a_1|`
    have ht0_bound : ((1 - ε) / 3) * |a t1.castSucc| ≤
        max ((1 - ε) * |x t0.castSucc - a t0.castSucc|) (|a t0.castSucc - a t0.succ|) := by
      have hx_t0 : x t0.castSucc = 0 := hx0
      rw [hx_t0, zero_sub, abs_neg, ht0_succ]
      have h1 : (1 - ε) * |a t0.castSucc| ≤
          max ((1 - ε) * |a t0.castSucc|) (|a t0.castSucc - a t1.castSucc|) := le_max_left _ _
      have h2 : |a t0.castSucc - a t1.castSucc| ≤
          max ((1 - ε) * |a t0.castSucc|) (|a t0.castSucc - a t1.castSucc|) := le_max_right _ _
      have htri : |a t1.castSucc| ≤ |a t0.castSucc| + |a t0.castSucc - a t1.castSucc| := by
        have := abs_add_le (a t0.castSucc) (a t1.castSucc - a t0.castSucc)
        rw [abs_sub_comm (a t1.castSucc) (a t0.castSucc)] at this
        simpa using this
      have hnonneg : 0 ≤ |a t0.castSucc - a t1.castSucc| := abs_nonneg _
      nlinarith
    -- Bound each `t ≠ 0` term by `(2(1-ε)/3) |x_t - a_t| + ((1-ε)/3) |a_t - a_{t+1}|`
    have hrest_each : ∀ t ∈ Finset.univ.erase t0,
        (2 * (1 - ε) / 3) * |x t.castSucc - a t.castSucc| +
          ((1 - ε) / 3) * |a t.castSucc - a t.succ| ≤
        max ((1 - ε) * |x t.castSucc - a t.castSucc|) (|a t.castSucc - a t.succ|) := by
      intro t _
      have h1 : (1 - ε) * |x t.castSucc - a t.castSucc| ≤
          max ((1 - ε) * |x t.castSucc - a t.castSucc|) (|a t.castSucc - a t.succ|) := le_max_left _ _
      have h2 : |a t.castSucc - a t.succ| ≤
          max ((1 - ε) * |x t.castSucc - a t.castSucc|) (|a t.castSucc - a t.succ|) := le_max_right _ _
      have hnonneg : 0 ≤ |a t.castSucc - a t.succ| := abs_nonneg _
      nlinarith
    have hrest_sum :
        ∑ t ∈ Finset.univ.erase t0,
          ((2 * (1 - ε) / 3) * |x t.castSucc - a t.castSucc| +
            ((1 - ε) / 3) * |a t.castSucc - a t.succ|) ≤
        ∑ t ∈ Finset.univ.erase t0,
          max ((1 - ε) * |x t.castSucc - a t.castSucc|) (|a t.castSucc - a t.succ|) :=
      Finset.sum_le_sum hrest_each
    -- Shift identity on `t ∈ univ.erase t0`:
    -- `∑_{1 ≤ t < n} |x_t - a_t| + |x_n - a_n| = |x_1 - a_1| + ∑_{1 ≤ t < n} |x_{t+1} - a_{t+1}|`
    have hshift :
        (∑ t ∈ Finset.univ.erase t0, |x t.castSucc - a t.castSucc|) + |x (Fin.last n) - a (Fin.last n)| =
          |x t1.castSucc - a t1.castSucc| +
          ∑ t ∈ Finset.univ.erase t0, |x t.succ - a t.succ| := by
      have hall :
          (∑ t : Fin n, |x t.castSucc - a t.castSucc|) + |x (Fin.last n) - a (Fin.last n)| =
            |x 0 - a 0| + ∑ t : Fin n, |x t.succ - a t.succ| := by
        rw [← Fin.sum_univ_castSucc (f := fun t : Fin (n + 1) => |x t - a t|), Fin.sum_univ_succ]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0),
        ← Finset.add_sum_erase (s := Finset.univ) (f := fun t : Fin n => |x t.succ - a t.succ|)
          (Finset.mem_univ t0)] at hall
      have h0eq : t0.castSucc = (0 : Fin (n + 1)) := Fin.ext rfl
      rw [h0eq, ht0_succ] at hall
      linarith
    -- First edge pair: `|a_1| + |x_1 - a_1| ≥ |x_1| = 1`
    have hpair1 : (1 : ℝ) ≤ |a t1.castSucc| + |x t1.castSucc - a t1.castSucc| := by
      have hx1 : x t1.castSucc = -1 := by
        rw [hx_pos t1.castSucc (by simp [t1])]; simp [t1]
      rw [hx1]
      have htri := abs_add_le (a t1.castSucc) (-1 - a t1.castSucc)
      simpa using htri
    -- Remaining `n - 1` triples for `t ∈ univ.erase t0`: each `≥ 2`
    have htri_rest :
        (2 : ℝ) * ((n : ℝ) - 1) ≤
          ∑ t ∈ Finset.univ.erase t0,
            (|x t.castSucc - a t.castSucc| + |a t.castSucc - a t.succ| + |x t.succ - a t.succ|) := by
      have hterm : ∀ t ∈ Finset.univ.erase t0,
          (2 : ℝ) ≤ |x t.castSucc - a t.castSucc| + |a t.castSucc - a t.succ| + |x t.succ - a t.succ| := by
        intro t ht
        have ht_pos : 1 ≤ t.val := by
          have hne : t ≠ t0 := (Finset.mem_erase.mp ht).1
          have : t.val ≠ 0 := fun h => hne (Fin.ext h)
          omega
        have hgap2 : |x t.castSucc - x t.succ| = 2 := by
          rw [hx_pos t.castSucc ht_pos, hx_pos t.succ (by change 1 ≤ t.val + 1; omega)]
          simp only [Fin.val_castSucc, Fin.val_succ, pow_succ]
          rcases neg_one_pow_eq_or ℝ t.val with h | h <;> rw [h] <;> norm_num
        have htri1 : |x t.castSucc - a t.succ| ≤ |x t.castSucc - a t.castSucc| + |a t.castSucc - a t.succ| := by
          have := abs_add_le (x t.castSucc - a t.castSucc) (a t.castSucc - a t.succ)
          simpa using this
        have htri2 : |x t.castSucc - x t.succ| ≤ |x t.castSucc - a t.succ| + |x t.succ - a t.succ| := by
          have := abs_add_le (x t.castSucc - a t.succ) (a t.succ - x t.succ)
          rw [abs_sub_comm (a t.succ) (x t.succ)] at this
          simpa using this
        linarith
      have hle := Finset.sum_le_sum hterm
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ t0),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_sub (by omega)
      rw [hcast] at hle
      linarith
    -- Combine everything!
    have hrearr :
        ((1 - ε) / 3) * (|a t1.castSucc| + |x t1.castSucc - a t1.castSucc|) +
        ((1 - ε) / 3) * ∑ t ∈ Finset.univ.erase t0,
          (|x t.castSucc - a t.castSucc| + |a t.castSucc - a t.succ| + |x t.succ - a t.succ|) ≤
        ((1 - ε) / 3) * |a t1.castSucc| +
        (∑ t ∈ Finset.univ.erase t0,
          ((2 * (1 - ε) / 3) * |x t.castSucc - a t.castSucc| +
            ((1 - ε) / 3) * |a t.castSucc - a t.succ|)) +
        |x (Fin.last n) - a (Fin.last n)| := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hn_abs : 0 ≤ |x (Fin.last n) - a (Fin.last n)| := abs_nonneg _
      nlinarith
    have hpos : 0 ≤ (1 - ε) / 3 := by linarith
    nlinarith
  have hgoal_eq :
      ((1 - ε) / 3) * (2 * (n : ℝ) - 1) * ε ^ n =
        ε ^ n * (((1 - ε) / 3) * (2 * (n : ℝ) - 1)) := by ring
  rw [hgoal_eq]
  exact le_trans (mul_le_mul_of_nonneg_left hS_lower (pow_nonneg (le_of_lt hε0) n)) hred

end OP3CaterpillarLowerBound

end PracticalMartingales
