import PracticalMartingales.Phase3OP1Prime
import PracticalMartingales.Phase4Frontiers
import PracticalMartingales.Phase5CFTAP

/-!
# Phase 5 (Peak B): Universal Banach-Space Geometry of Multi-Asset Practical Martingales

This module formalizes the finite-horizon discrete core of Phase 5 Peak B
(`notes/phase5_euclidean_exact.md`), establishing the exact link between multi-asset
optimal-stopping martingale approximation `d_{opt, E}`, multi-asset pathwise distance
`d_{∞, 1, E}`, weak oscillation `Osc_E^{weak}`, and the Banach `1`-summing norm
`π_1(id_E)`:

1. **Multi-Asset Pathwise-TV Weak Duality (`multiAsset_pathwise_tv_weak_duality`, Thm. P5-B1)**:
   For any seminorm `E` on `ℝ^d`, any vector martingale `M`, and any adapted zero-sum dual
   witness `W` with adapted dual-norm budgets `∑ a_t ≤ 1`, proves exact summation by parts
   to predictable `H` and `E[∑ ⟨W_t, X_t⟩] ≤ sup_T E[‖X_T - M_T‖_E]` via the Snell envelope.
2. **Universal `n = 2` Adapted Pietsch Lift (`banach_n2_adapted_lift_domination`, Thm. P5-B2(1))**:
   Formalizes the 5-line adapted lift `h₂ = h₁ / 2 + r` with `|g₀| + |g₁| + |g₂| ≤ C`,
   yielding `E[∑ ⟨W_t, X_t⟩] ≤ (C / 2) E_μ[Osc(⟨u, X⟩)]`.
3. **Deterministic All-Horizon Integral Domination (`banach_deterministic_all_n_domination`, Thm. P5-B2(3))**:
   Pure-algebra barycenter proof (via `|z_t - z_s| ≤ z_t(1 - z_s) + (1 - z_t) z_s`) of
   `E_p[‖x_t - m‖_E] ≤ (C / 2) E_μ[max ⟨u, x⟩ - min ⟨u, x⟩]` for all `n ≥ 1` and all `p`.
4. **Universal All-Horizon & Sharpened `n = 3` Pietsch Lifts (Thm. P5-B3)**:
   - `banach_all_n_pietsch_lift`: Horizon-independent `∑ |g_t| ≤ 2 C` lift giving
     `E[∑ ⟨W_t, X_t⟩] ≤ C E_μ[Osc(⟨u, X⟩)]` for every `n ≥ 1`.
   - `banach_n3_pietsch_lift`: Adaptive `n = 3` lift `∑ |g_t| ≤ (3/2) C` giving
     `E[∑ ⟨W_t, X_t⟩] ≤ (3 C / 4) E_μ[Osc(⟨u, X⟩)]`.
5. **Exact Self-Contained `ℓ_1^d` `1`-Summing Norm & Binomial Closed Form (Thm. P5-B4(3))**:
   - `l1_pietsch_domination_exact`: 3-line cyclic-shift convexity proof of
     `(K_d / d) ‖x‖_1 ≤ E_ε[|⟨ε, x⟩|]` and exact matching corner bound `E_ε[|⟨ε, u⟩|] ≤ K_d`.
   - `l1_khintchine_binomial_exact`: Exact telescoping binomial identity
     `∑_{ε ∈ {±1}^d} |∑_i ε_i| = d · C(2⌊d/2⌋, ⌊d/2⌋) · 2^{d - 2⌊d/2⌋}` for all `d ≥ 1`.
6. **Exact `n = 3` Phase Transition on `H_5 ⊂ ℓ_1^6` (Thm. P5-B5)**:
   - `phase_transition_n3_H5_subspace`: Explicit 2-atom, horizon-3 integer process `Z ∈ H_5`
     with `∑ Z^{(k)} = 0` and `Osc(Z^{(k)}) = 1` (ambient `ℓ_1^6` distance `≤ 3`), yet EVERY
     `H_5`-valued martingale `M` suffers `∑ p_t E[‖Z_t - M_t‖_1] ≥ 16/5 > 3` (`κ_3 ≥ 16/15 > 1`).
   - `phase_transition_n3_no_linear_half`: EVERY linear martingale operator `L : A_3(ℝ) → M_3(ℝ)`
     suffers `∃ k : Fin 6, ∑ p_t E[|Z_t^{(k)} - (L Z^{(k)})_t|] ≥ 8/15 > 1/2`.
7. **Multi-Asset Pathwise Distance Law (Thm. P5-B6)**:
   - `banach_pathwise_n1_and_tensor_lower`: Exact `n = 1` pointwise bound `d_{∞,1,E} ≤ (C/2) Osc_E^{weak}`
     (and `1/2` for trivial `F_0`), plus the general tensor-product lower bound
     `E[max_t ‖X_t - M_t‖_E] ≥ E[‖V‖_E] · c_Y` and coordinatewise `ℓ_∞^d` upper bound `d · α · max_i Osc(X^{(i)})`.
-/

namespace PracticalMartingales

open scoped BigOperators
open Classical

/-! ## Section 1: Finite-Dimensional Norms, Dual Bounds, and Pathwise-TV Weak Duality (Thm. P5-B1) -/

section BanachBasicsAndDuality

/-- A real norm (or seminorm) on `ℝ^d = Fin d → ℝ`. -/
structure FinNorm (d : ℕ) where
  norm : (Fin d → ℝ) → ℝ
  norm_nonneg : ∀ x, 0 ≤ norm x
  norm_zero : norm (fun _ => 0) = 0
  norm_smul : ∀ (c : ℝ) (x : Fin d → ℝ), norm (fun i => c * x i) = |c| * norm x
  norm_add_le : ∀ x y : Fin d → ℝ, norm (fun i => x i + y i) ≤ norm x + norm y

/-- Standard Euclidean pairing `⟨u, x⟩ = ∑_{i < d} u_i x_i` on `ℝ^d`. -/
def vecDot {d : ℕ} (u x : Fin d → ℝ) : ℝ := ∑ i : Fin d, u i * x i

lemma vecDot_add_left {d : ℕ} (u v x : Fin d → ℝ) :
    vecDot (fun i => u i + v i) x = vecDot u x + vecDot v x := by
  unfold vecDot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma vecDot_sub_right {d : ℕ} (u x y : Fin d → ℝ) :
    vecDot u (fun i => x i - y i) = vecDot u x - vecDot u y := by
  unfold vecDot
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma vecDot_smul_left {d : ℕ} (c : ℝ) (u x : Fin d → ℝ) :
    vecDot (fun i => c * u i) x = c * vecDot u x := by
  unfold vecDot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma vecDot_smul_right {d : ℕ} (u : Fin d → ℝ) (c : ℝ) (x : Fin d → ℝ) :
    vecDot u (fun i => c * x i) = c * vecDot u x := by
  unfold vecDot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma vecDot_sum_left {ι : Type*} {d : ℕ} (s : Finset ι) (u : ι → Fin d → ℝ) (x : Fin d → ℝ) :
    vecDot (fun i => ∑ j ∈ s, u j i) x = ∑ j ∈ s, vecDot (u j) x := by
  unfold vecDot
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

/-- Dual-norm bound `‖v‖_{E*} ≤ r`, expressed directly as `∀ x, ⟨v, x⟩ ≤ r ‖x‖_E`. -/
def IsDualBound {d : ℕ} (E : FinNorm d) (v : Fin d → ℝ) (r : ℝ) : Prop :=
  ∀ x : Fin d → ℝ, vecDot v x ≤ r * E.norm x

/-- Discrete Pietsch domination `‖x‖_E ≤ C E_μ[|⟨u, x⟩|]` on a finite support `ι`. -/
def IsPietschDom {d : ℕ} {ι : Type*} [Fintype ι] (E : FinNorm d)
    (μ : FiniteProbSpace ι) (u : ι → Fin d → ℝ) (C : ℝ) : Prop :=
  (∀ j : ι, IsDualBound E (u j) 1) ∧
  (∀ x : Fin d → ℝ, E.norm x ≤ C * μ.expect (fun j => |vecDot (u j) x|))

/-- Scalar oscillation `Osc(Y) = E[S_0(Y)] - E[L_0(Y)]` of a 1D process `Y`. -/
noncomputable def procOsc {Ω : Type*} [Fintype Ω] {n : ℕ}
    (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n) (Y : Fin (n + 1) → Ω → ℝ) : ℝ :=
  P.expect (snell P F Y 0) - P.expect (lowerSnell P F Y 0)

lemma expect_mul_martingale_diff {Ω : Type*} [Fintype Ω] {n : ℕ}
    (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {M : Fin (n + 1) → Ω → ℝ} (hM : IsMartingale P F M)
    {t : Fin n} {g : Ω → ℝ} (hg : F.IsMeasurable t.castSucc g) :
    P.expect (fun ω => g ω * (M t.succ ω - M t.castSucc ω)) = 0 := by
  have hcond := (isMartingale_iff_condExp P F M).mp hM
  rw [← expect_mul_condExp P F hg (fun ω => M t.succ ω - M t.castSucc ω)]
  have h0 : ∀ ω, P.prob ω ≠ 0 →
      g ω * condExp P F t.castSucc (fun ω' => M t.succ ω' - M t.castSucc ω') ω = 0 := by
    intro ω hp
    rw [condExp_sub, condExp_of_measurable_ae P F (hcond.1 t.castSucc) hp, hcond.2 t ω hp]
    ring
  rw [P.expect_congr_ae h0, P.expect_zero]

lemma expect_mul_supermartingale_diff {Ω : Type*} [Fintype Ω] {n : ℕ}
    (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    {S : Fin (n + 1) → Ω → ℝ} (hS : IsSupermartingale P F S)
    {t : Fin n} {g : Ω → ℝ} (hg : F.IsMeasurable t.castSucc g) (hg_nn : ∀ ω, 0 ≤ g ω) :
    P.expect (fun ω => g ω * (S t.succ ω - S t.castSucc ω)) ≤ 0 := by
  have hcond := (isSupermartingale_iff_condExp P F S).mp hS
  rw [← expect_mul_condExp P F hg (fun ω => S t.succ ω - S t.castSucc ω), ← P.expect_zero]
  refine P.expect_mono_ae fun ω hp => ?_
  rw [condExp_sub, condExp_of_measurable_ae P F (hcond.1 t.castSucc) hp]
  exact mul_nonpos_of_nonneg_of_nonpos (hg_nn ω) (by linarith [hcond.2 t ω hp])

/-- Any adapted 1D zero-sum dual witness `g` with `∑ |g_t| ≤ L` satisfies
`E[∑ g_t Y_t] ≤ (L / 2) Osc(Y)`. (Follows immediately from `pathwise_tv_trading_upper`!) -/
lemma scalar_dual_le_half_osc {Ω : Type*} [Fintype Ω] {n : ℕ}
    (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (Y : Fin (n + 1) → Ω → ℝ) (hadapt : F.IsAdapted Y)
    (g : Fin (n + 1) → Ω → ℝ)
    (hg_adapt : ∀ t : Fin (n + 1), F.IsMeasurable t (g t))
    (hg_zero : ∀ ω, ∑ t : Fin (n + 1), g t ω = 0)
    {L : ℝ} (_hL : 0 ≤ L) (hg_l1 : ∀ ω, ∑ t : Fin (n + 1), |g t ω| ≤ L) :
    P.expect (fun ω => ∑ t : Fin (n + 1), g t ω * Y t ω) ≤ (L / 2) * procOsc P F Y := by
  -- Define predictable trading strategy `H_t := -∑_{s ≤ t} g_s` (so `stratWeight H = g`)!
  let H : Fin n → Ω → ℝ := fun t ω =>
    -(∑ s : Fin (n + 1), if s.val ≤ t.val then g s ω else 0)
  have hH_pred : ∀ t : Fin n, F.IsMeasurable t.castSucc (H t) := by
    intro t ω₁ ω₂ hrel
    dsimp only [H]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hle : s.val ≤ t.val
    · simp only [hle, ↓reduceIte]
      have hst : s ≤ t.castSucc := hle
      exact hg_adapt s ω₁ ω₂ (F.refines hst hrel)
    · simp only [hle, ↓reduceIte]
  have hsw : ∀ (t : Fin (n + 1)) (ω : Ω), stratWeight H t ω = g t ω := by
    intro t ω
    unfold stratWeight H
    by_cases ht0 : 0 < t.val
    · by_cases htn : t.val < n
      · simp only [ht0, htn, ↓reduceDIte]
        have hdiff : (∑ s : Fin (n + 1), if s.val ≤ t.val then g s ω else 0) -
            (∑ s : Fin (n + 1), if s.val ≤ t.val - 1 then g s ω else 0) = g t ω := by
          rw [← Finset.sum_sub_distrib]
          have hsingle : ∀ s : Fin (n + 1),
              (if s.val ≤ t.val then g s ω else 0) - (if s.val ≤ t.val - 1 then g s ω else 0) =
                if s = t then g t ω else 0 := by
            intro s
            by_cases hst : s = t
            · subst hst
              have h1 : s.val ≤ s.val := le_refl _
              have h2 : ¬ (s.val ≤ s.val - 1) := by omega
              simp only [h1, h2, ↓reduceIte, sub_zero]
            · have hne : s.val ≠ t.val := fun h => hst (Fin.ext h)
              have hiff : s.val ≤ t.val ↔ s.val ≤ t.val - 1 := by omega
              by_cases h1 : s.val ≤ t.val
              · have h2 := hiff.mp h1
                simp only [h1, h2, hst, ↓reduceIte, sub_self]
              · have h2 := mt hiff.mpr h1
                simp only [h1, h2, hst, ↓reduceIte, sub_self]
          simp_rw [hsingle]
          simp
        linarith
      · -- `t.val = n`, so `t = Fin.last n`
        simp only [ht0, htn, ↓reduceDIte, sub_zero]
        have htn_eq : t.val = n := by have := t.isLt; omega
        have hsum : (∑ s : Fin (n + 1), if s.val ≤ t.val - 1 then g s ω else 0) + g t ω =
            ∑ s : Fin (n + 1), g s ω := by
          rw [← Finset.sum_erase_add Finset.univ (fun s => g s ω) (Finset.mem_univ t)]
          congr 1
          rw [← Finset.sum_erase_add Finset.univ
            (fun s : Fin (n + 1) => if s.val ≤ t.val - 1 then g s ω else 0) (Finset.mem_univ t)]
          have ht_not : ¬ (t.val ≤ t.val - 1) := by omega
          simp only [ht_not, ↓reduceIte, add_zero]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hne : s.val ≠ t.val := fun h => (Finset.mem_erase.mp hs).1 (Fin.ext h)
          have hle : s.val ≤ t.val - 1 := by have := s.isLt; omega
          simp only [hle, ↓reduceIte]
        have hz := hg_zero ω
        linarith
    · -- `t.val = 0`
      have ht0_eq : t.val = 0 := by omega
      by_cases htn : t.val < n
      · simp only [ht0, htn, ↓reduceDIte, zero_sub, neg_neg]
        have hsingle : ∀ s : Fin (n + 1),
            (if s.val ≤ t.val then g s ω else 0) = if s = t then g t ω else 0 := by
          intro s
          by_cases hst : s = t
          · subst hst; simp
          · have hne : s.val ≠ t.val := fun h => hst (Fin.ext h)
            have hnot : ¬ (s.val ≤ t.val) := by omega
            simp only [hnot, hst, ↓reduceIte]
        simp_rw [hsingle]; simp
      · -- `n = 0`, `t = 0`
        have hn0 : n = 0 := by omega
        simp only [ht0, htn, ↓reduceDIte, sub_self]
        have hz := hg_zero ω
        have honly : ∑ s : Fin (n + 1), g s ω = g t ω := by
          have : Finset.univ = ({t} : Finset (Fin (n + 1))) := by
            ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
            exact Fin.ext (by have := s.isLt; omega)
          rw [this, Finset.sum_singleton]
        linarith
  have hTV : ∀ ω, pathwiseTV H ω ≤ L := by
    intro ω
    unfold pathwiseTV
    have hrew : ∑ t : Fin (n + 1), |stratWeight H t ω| = ∑ t : Fin (n + 1), |g t ω| :=
      Finset.sum_congr rfl fun t _ => by rw [hsw t ω]
    rw [hrew]; exact hg_l1 ω
  have hwealth_eq : ∀ ω, ∑ t : Fin n, H t ω * (Y t.succ ω - Y t.castSucc ω) =
      ∑ t : Fin (n + 1), g t ω * Y t ω := by
    intro ω
    rw [stratWeight_sum_by_parts]
    refine Finset.sum_congr rfl fun t _ => by rw [hsw t ω]
  have hup := pathwise_tv_trading_upper P F hadapt hH_pred (L := L) (fun ω _ => hTV ω)
  have hL_eq : L * (P.expect (snell P F Y 0) - P.expect (lowerSnell P F Y 0)) / 2 =
      (L / 2) * procOsc P F Y := by unfold procOsc; ring
  have hrewrite : P.expect (fun ω => ∑ t : Fin n, H t ω * (Y t.succ ω - Y t.castSucc ω)) =
      P.expect (fun ω => ∑ t : Fin (n + 1), g t ω * Y t ω) := by
    congr 1; funext ω; exact hwealth_eq ω
  linarith

/-- **Peak B — Theorem P5-B1 (Multi-Asset Pathwise-TV Weak Duality & Summation by Parts)**:
For ANY `FinNorm d`, ANY `P`, `F`, adapted process `X : Fin (n+1) → Ω → (Fin d → ℝ)`,
ANY adapted zero-sum dual witness `W` with adapted dual-norm budgets `a_t ≥ 0` (`∑ a_t ≤ 1`),
and ANY `d`-asset martingale `M` bounded in `d_{opt, E}` by `B_opt`:
1. Exact vector summation by parts: `H_t := -∑_{s ≤ t} W_s` is predictable and
   `∑_{t ≤ n} ⟨W_t, X_t⟩ = ∑_{t < n} ⟨H_t, X_{t+1} - X_t⟩`;
2. `E[∑_{t ≤ n} ⟨W_t, X_t⟩] ≤ B_opt` (weak duality `sup_{TV_{E*}(H) ≤ 1} E[(H • X)_n] ≤ d_{opt, E}(X, M_n(E))`). -/
theorem multiAsset_pathwise_tv_weak_duality {Ω : Type*} [Fintype Ω] {n d : ℕ}
    (E : FinNorm d) (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (X M : Fin (n + 1) → Ω → (Fin d → ℝ))
    (hX_adapt : ∀ i : Fin d, F.IsAdapted (fun t ω => X t ω i))
    (hM_mart : ∀ i : Fin d, IsMartingale P F (fun t ω => M t ω i))
    (W : Fin (n + 1) → Ω → (Fin d → ℝ))
    (hW_adapt : ∀ (t : Fin (n + 1)) (i : Fin d), F.IsMeasurable t (fun ω => W t ω i))
    (hW_zero : ∀ (ω : Ω) (i : Fin d), ∑ t : Fin (n + 1), W t ω i = 0)
    (a : Fin (n + 1) → Ω → ℝ)
    (ha_adapt : F.IsAdapted a) (ha_nn : ∀ t ω, 0 ≤ a t ω)
    (ha_sum : ∀ ω, ∑ t : Fin (n + 1), a t ω ≤ 1)
    (hW_dual : ∀ t ω, IsDualBound E (W t ω) (a t ω))
    {B_opt : ℝ}
    (hB_opt : ∀ T : StoppingTime F,
      P.expect (fun ω => E.norm (fun i => X (T.val ω) ω i - M (T.val ω) ω i)) ≤ B_opt) :
    let H : Fin n → Ω → (Fin d → ℝ) := fun t ω i =>
      -(∑ s : Fin (n + 1), if s.val ≤ t.val then W s ω i else 0)
    (∀ (t : Fin n) (i : Fin d), F.IsMeasurable t.castSucc (fun ω => H t ω i)) ∧
    (∀ ω, ∑ t : Fin (n + 1), vecDot (W t ω) (X t ω) =
          ∑ t : Fin n, vecDot (H t ω) (fun i => X t.succ ω i - X t.castSucc ω i)) ∧
    P.expect (fun ω => ∑ t : Fin (n + 1), vecDot (W t ω) (X t ω)) ≤ B_opt := by
  intro H
  have hH_pred : ∀ (t : Fin n) (i : Fin d), F.IsMeasurable t.castSucc (fun ω => H t ω i) := by
    intro t i ω₁ ω₂ hrel
    dsimp only [H]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hle : s.val ≤ t.val
    · simp only [hle, ↓reduceIte]
      exact hW_adapt s i ω₁ ω₂ (F.refines hle hrel)
    · simp only [hle, ↓reduceIte]
  have hsw_coord : ∀ (i : Fin d) (t : Fin (n + 1)) (ω : Ω),
      stratWeight (fun s ω' => H s ω' i) t ω = W t ω i := by
    intro i t ω
    unfold stratWeight H
    by_cases ht0 : 0 < t.val
    · by_cases htn : t.val < n
      · simp only [ht0, htn, ↓reduceDIte]
        have hdiff : (∑ s : Fin (n + 1), if s.val ≤ t.val then W s ω i else 0) -
            (∑ s : Fin (n + 1), if s.val ≤ t.val - 1 then W s ω i else 0) = W t ω i := by
          rw [← Finset.sum_sub_distrib]
          have hsingle : ∀ s : Fin (n + 1),
              (if s.val ≤ t.val then W s ω i else 0) -
              (if s.val ≤ t.val - 1 then W s ω i else 0) = if s = t then W t ω i else 0 := by
            intro s
            by_cases hst : s = t
            · subst hst
              have h1 : s.val ≤ s.val := le_refl _
              have h2 : ¬ (s.val ≤ s.val - 1) := by omega
              simp only [h1, h2, ↓reduceIte, sub_zero]
            · have hne : s.val ≠ t.val := fun h => hst (Fin.ext h)
              have hiff : s.val ≤ t.val ↔ s.val ≤ t.val - 1 := by omega
              by_cases h1 : s.val ≤ t.val
              · have h2 := hiff.mp h1
                simp only [h1, h2, hst, ↓reduceIte, sub_self]
              · have h2 := mt hiff.mpr h1
                simp only [h1, h2, hst, ↓reduceIte, sub_self]
          simp_rw [hsingle]; simp
        linarith
      · simp only [ht0, htn, ↓reduceDIte, sub_zero]
        have htn_eq : t.val = n := by have := t.isLt; omega
        have hsum : (∑ s : Fin (n + 1), if s.val ≤ t.val - 1 then W s ω i else 0) + W t ω i =
            ∑ s : Fin (n + 1), W s ω i := by
          rw [← Finset.sum_erase_add Finset.univ (fun s => W s ω i) (Finset.mem_univ t)]
          congr 1
          rw [← Finset.sum_erase_add Finset.univ
            (fun s : Fin (n + 1) => if s.val ≤ t.val - 1 then W s ω i else 0) (Finset.mem_univ t)]
          have ht_not : ¬ (t.val ≤ t.val - 1) := by omega
          simp only [ht_not, ↓reduceIte, add_zero]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hne : s.val ≠ t.val := fun h => (Finset.mem_erase.mp hs).1 (Fin.ext h)
          have hle : s.val ≤ t.val - 1 := by have := s.isLt; omega
          simp only [hle, ↓reduceIte]
        have hz := hW_zero ω i
        linarith
    · have ht0_eq : t.val = 0 := by omega
      by_cases htn : t.val < n
      · simp only [ht0, htn, ↓reduceDIte, zero_sub, neg_neg]
        have hsingle : ∀ s : Fin (n + 1),
            (if s.val ≤ t.val then W s ω i else 0) = if s = t then W t ω i else 0 := by
          intro s
          by_cases hst : s = t
          · subst hst; simp
          · have hne : s.val ≠ t.val := fun h => hst (Fin.ext h)
            have hnot : ¬ (s.val ≤ t.val) := by omega
            simp only [hnot, hst, ↓reduceIte]
        simp_rw [hsingle]; simp
      · have hn0 : n = 0 := by omega
        simp only [ht0, htn, ↓reduceDIte, sub_self]
        have hz := hW_zero ω i
        have honly : ∑ s : Fin (n + 1), W s ω i = W t ω i := by
          have : Finset.univ = ({t} : Finset (Fin (n + 1))) := by
            ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
            exact Fin.ext (by have := s.isLt; omega)
          rw [this, Finset.sum_singleton]
        linarith
  have hsbp : ∀ (Y : Fin (n + 1) → Ω → (Fin d → ℝ)) (ω : Ω),
      ∑ t : Fin (n + 1), vecDot (W t ω) (Y t ω) =
        ∑ t : Fin n, vecDot (H t ω) (fun i => Y t.succ ω i - Y t.castSucc ω i) := by
    intro Y ω
    unfold vecDot
    rw [Finset.sum_comm]
    trans ∑ i : Fin d, ∑ t : Fin n, H t ω i * (Y t.succ ω i - Y t.castSucc ω i)
    · refine Finset.sum_congr rfl fun i _ => ?_
      have := (stratWeight_sum_by_parts (fun s ω' => H s ω' i) (fun s ω' => Y s ω' i) ω).symm
      simpa [hsw_coord i] using this
    · exact Finset.sum_comm
  -- Orthogonality of `W` to every vector martingale `M`: `E[∑ ⟨W_t, M_t⟩] = 0`
  have horth : P.expect (fun ω => ∑ t : Fin (n + 1), vecDot (W t ω) (M t ω)) = 0 := by
    simp_rw [hsbp M]
    unfold vecDot
    rw [P.expect_sum Finset.univ _]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [P.expect_sum Finset.univ _]
    refine Finset.sum_eq_zero fun i _ => ?_
    exact expect_mul_martingale_diff P F (hM_mart i) (hH_pred t i)
  -- Bound `E[∑ ⟨W_t, X_t⟩] = E[∑ ⟨W_t, X_t - M_t⟩] ≤ E[∑ a_t ‖X_t - M_t‖_E]`
  let f : Fin (n + 1) → Ω → ℝ := fun t ω => E.norm (fun i => X t ω i - M t ω i)
  have hf_adapt : F.IsAdapted f := by
    intro t ω₁ ω₂ hrel
    dsimp only [f]
    congr 1; funext i
    have hX := hX_adapt i t ω₁ ω₂ hrel
    have hM := (hM_mart i).1 t ω₁ ω₂ hrel
    dsimp only at hX hM
    rw [hX, hM]
  have hf_nn : ∀ t ω, 0 ≤ f t ω := fun t ω => E.norm_nonneg _
  have hdual_le : P.expect (fun ω => ∑ t : Fin (n + 1), vecDot (W t ω) (X t ω)) ≤
      P.expect (fun ω => ∑ t : Fin (n + 1), a t ω * f t ω) := by
    have hsub : P.expect (fun ω => ∑ t : Fin (n + 1), vecDot (W t ω) (X t ω)) =
        P.expect (fun ω => ∑ t : Fin (n + 1), vecDot (W t ω) (fun i => X t ω i - M t ω i)) := by
      have hrew : (fun ω => ∑ t : Fin (n + 1), vecDot (W t ω) (fun i => X t ω i - M t ω i)) =
          fun ω => (∑ t : Fin (n + 1), vecDot (W t ω) (X t ω)) -
            (∑ t : Fin (n + 1), vecDot (W t ω) (M t ω)) := by
        funext ω; rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => vecDot_sub_right _ _ _
      rw [hrew, P.expect_sub, horth, sub_zero]
    rw [hsub]
    refine P.expect_mono fun ω => Finset.sum_le_sum fun t _ => hW_dual t ω _
  -- Bound `E[∑ a_t f_t] ≤ E[S_0(f)] = E[f_{T*}] ≤ B_opt` via Snell supermartingale summation by parts!
  let S := snell P F f
  have hS_sup : IsSupermartingale P F S := snell_isSupermartingale P F hf_adapt
  have hS_ge_f : ∀ t ω, f t ω ≤ S t ω := fun t ω => snell_ge P F f t ω
  have hS_nn : ∀ t ω, 0 ≤ S t ω := fun t ω => le_trans (hf_nn t ω) (hS_ge_f t ω)
  -- Pad `a` to sum to `1` by adding residual `1 - ∑ a_t ≥ 0` at `t = n`
  let a' : Fin (n + 1) → Ω → ℝ := fun t ω =>
    if t = Fin.last n then a t ω + (1 - ∑ s : Fin (n + 1), a s ω) else a t ω
  have ha'_ge : ∀ t ω, a t ω ≤ a' t ω := by
    intro t ω; dsimp only [a']; split_ifs
    · linarith [ha_sum ω]
    · exact le_refl _
  have ha'_sum : ∀ ω, ∑ t : Fin (n + 1), a' t ω = 1 := by
    intro ω
    dsimp only [a']
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ (Fin.last n))]
    simp only [↓reduceIte]
    have herase : ∑ t ∈ Finset.univ.erase (Fin.last n),
        (if t = Fin.last n then a t ω + (1 - ∑ s, a s ω) else a t ω) =
        ∑ t ∈ Finset.univ.erase (Fin.last n), a t ω := by
      refine Finset.sum_congr rfl fun t ht => ?_
      simp only [Finset.ne_of_mem_erase ht, ↓reduceIte]
    rw [herase]
    have := Finset.sum_erase_add Finset.univ (fun t => a t ω) (Finset.mem_univ (Fin.last n))
    linarith
  have hsum_S : P.expect (fun ω => ∑ t : Fin (n + 1), a' t ω * S t ω) ≤ P.expect (S 0) := by
    -- Let `A t ω := 1 - ∑_{s ≤ t} a_s(ω) = ∑_{s > t} a'_s(ω)` (`F_t`-measurable and `≥ 0`)!
    let A : Fin n → Ω → ℝ := fun t ω => 1 - ∑ s : Fin (n + 1), if s.val ≤ t.val then a s ω else 0
    have hA_meas : ∀ t : Fin n, F.IsMeasurable t.castSucc (A t) := by
      intro t ω₁ ω₂ hrel
      dsimp only [A]; congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hle : s.val ≤ t.val
      · simp only [hle, ↓reduceIte]; exact ha_adapt s ω₁ ω₂ (F.refines hle hrel)
      · simp only [hle, ↓reduceIte]
    have hA_nn : ∀ t ω, 0 ≤ A t ω := by
      intro t ω; dsimp only [A]
      have hle : ∑ s : Fin (n + 1), (if s.val ≤ t.val then a s ω else 0) ≤ ∑ s : Fin (n + 1), a s ω :=
        Finset.sum_le_sum fun s _ => by split_ifs <;> [exact le_refl _; exact ha_nn s ω]
      linarith [ha_sum ω]
    have hpt_id : ∀ ω, (∑ t : Fin (n + 1), a' t ω * S t ω) - S 0 ω =
        ∑ t : Fin n, A t ω * (S t.succ ω - S t.castSucc ω) := by
      intro ω
      rw [stratWeight_sum_by_parts A S ω]
      have hcoef : ∀ t : Fin (n + 1),
          stratWeight A t ω = a' t ω - (if t = 0 then 1 else 0) := by
        intro t
        unfold stratWeight A
        by_cases ht0 : 0 < t.val
        · have ht_ne0 : t ≠ 0 := fun h => by subst h; simp at ht0
          simp only [ht_ne0, ↓reduceIte, sub_zero]
          by_cases htn : t.val < n
          · have ht_nelast : t ≠ Fin.last n := fun h => by subst h; simp at htn
            simp only [ht0, htn, ↓reduceDIte, a', ht_nelast, ↓reduceIte]
            have hdiff : (∑ s : Fin (n + 1), if s.val ≤ t.val then a s ω else 0) -
                (∑ s : Fin (n + 1), if s.val ≤ t.val - 1 then a s ω else 0) = a t ω := by
              rw [← Finset.sum_sub_distrib]
              have hsingle : ∀ s : Fin (n + 1),
                  (if s.val ≤ t.val then a s ω else 0) -
                  (if s.val ≤ t.val - 1 then a s ω else 0) = if s = t then a t ω else 0 := by
                intro s
                by_cases hst : s = t
                · subst hst; have h2 : ¬ (s.val ≤ s.val - 1) := by omega
                  simp only [le_refl, h2, ↓reduceIte, sub_zero]
                · have hne : s.val ≠ t.val := fun h => hst (Fin.ext h)
                  have hiff : s.val ≤ t.val ↔ s.val ≤ t.val - 1 := by omega
                  by_cases h1 : s.val ≤ t.val
                  · simp only [h1, hiff.mp h1, hst, ↓reduceIte, sub_self]
                  · simp only [h1, mt hiff.mpr h1, hst, ↓reduceIte, sub_self]
              simp_rw [hsingle]; simp
            linarith
          · have hteq : t = Fin.last n := Fin.ext (by have := t.isLt; simp only [Fin.val_last]; omega)
            subst hteq
            simp only [ht0, htn, ↓reduceDIte, sub_zero, a', ↓reduceIte]
            have hsum_prev : (∑ s : Fin (n + 1), if s.val ≤ (Fin.last n).val - 1 then a s ω else 0) +
                a (Fin.last n) ω = ∑ s : Fin (n + 1), a s ω := by
              rw [← Finset.sum_erase_add Finset.univ (fun s => a s ω) (Finset.mem_univ (Fin.last n))]
              congr 1
              rw [← Finset.sum_erase_add Finset.univ
                (fun s : Fin (n + 1) => if s.val ≤ (Fin.last n).val - 1 then a s ω else 0)
                (Finset.mem_univ (Fin.last n))]
              have hnot : ¬ ((Fin.last n).val ≤ (Fin.last n).val - 1) := by
                simp only [Fin.val_last] at ht0 ⊢; omega
              simp only [hnot, ↓reduceIte, add_zero]
              refine Finset.sum_congr rfl fun s hs => ?_
              have hne : s.val ≠ n := fun h => (Finset.mem_erase.mp hs).1 (Fin.ext h)
              have hle : s.val ≤ (Fin.last n).val - 1 := by
                have := s.isLt; simp only [Fin.val_last]; omega
              simp only [hle, ↓reduceIte]
            change 1 - (∑ s : Fin (n + 1), if s.val ≤ (Fin.last n).val - 1 then a s ω else 0) =
              a (Fin.last n) ω + (1 - ∑ s : Fin (n + 1), a s ω)
            linarith
        · have ht_eq0 : t = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
          subst ht_eq0
          simp only [↓reduceIte]
          by_cases htn : (0 : Fin (n + 1)).val < n
          · have h0ne : (0 : Fin (n + 1)) ≠ Fin.last n := fun h => by
              have := congrArg Fin.val h; simp at this htn; omega
            simp only [ht0, htn, ↓reduceDIte, a', h0ne, ↓reduceIte]
            have hsingle : ∑ s : Fin (n + 1), (if s.val ≤ 0 then a s ω else 0) = a 0 ω := by
              have hrew : ∀ s : Fin (n + 1),
                  (if s.val ≤ 0 then a s ω else 0) = if s = 0 then a 0 ω else 0 := by
                intro s
                by_cases hs : s = 0
                · subst hs; simp
                · have hne : s.val ≠ 0 := fun h => hs (Fin.ext h)
                  have hnot : ¬ (s.val ≤ 0) := by omega
                  simp only [hnot, hs, ↓reduceIte]
              simp_rw [hrew]; simp
            change 0 - (1 - ∑ s : Fin (n + 1), if s.val ≤ 0 then a s ω else 0) = a 0 ω - 1
            rw [hsingle]; ring
          · have hn0 : n = 0 := by simp at htn; omega
            have h0last : (0 : Fin (n + 1)) = Fin.last n := Fin.ext (by simp [hn0])
            simp only [ht0, htn, ↓reduceDIte, sub_self]
            simp only [a', h0last, ↓reduceIte]
            have honly : ∑ s : Fin (n + 1), a s ω = a (Fin.last n) ω := by
              have : Finset.univ = ({Fin.last n} : Finset (Fin (n + 1))) := by
                ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
                exact Fin.ext (by have := s.isLt; simp [hn0]; omega)
              rw [this, Finset.sum_singleton]
            linarith
      simp_rw [hcoef]
      have hsplit : ∑ t : Fin (n + 1), (a' t ω - if t = 0 then 1 else 0) * S t ω =
          (∑ t : Fin (n + 1), a' t ω * S t ω) - ∑ t : Fin (n + 1), (if t = 0 then 1 else 0) * S t ω := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun t _ => by ring
      rw [hsplit]
      have h0 : ∑ t : Fin (n + 1), (if t = 0 then (1 : ℝ) else 0) * S t ω = S 0 ω := by
        have hrew : ∀ t : Fin (n + 1), (if t = 0 then (1 : ℝ) else 0) * S t ω =
            if t = 0 then S 0 ω else 0 := fun t => by
          by_cases h : t = 0
          · subst h; simp
          · simp [h]
        simp_rw [hrew]; simp
      rw [h0]
    have hex : P.expect (fun ω => ∑ t : Fin (n + 1), a' t ω * S t ω) - P.expect (S 0) =
        ∑ t : Fin n, P.expect (fun ω => A t ω * (S t.succ ω - S t.castSucc ω)) := by
      rw [← P.expect_sub, ← P.expect_sum Finset.univ _]
      congr 1; funext ω; exact hpt_id ω
    have hnonpos : ∑ t : Fin n, P.expect (fun ω => A t ω * (S t.succ ω - S t.castSucc ω)) ≤ 0 :=
      Finset.sum_nonpos fun t _ => expect_mul_supermartingale_diff P F hS_sup (hA_meas t) (hA_nn t)
    linarith
  have hf_le_S : P.expect (fun ω => ∑ t : Fin (n + 1), a t ω * f t ω) ≤
      P.expect (fun ω => ∑ t : Fin (n + 1), a' t ω * S t ω) := by
    refine P.expect_mono fun ω => Finset.sum_le_sum fun t _ => ?_
    exact mul_le_mul (ha'_ge t ω) (hS_ge_f t ω) (hf_nn t ω) (le_trans (ha_nn t ω) (ha'_ge t ω))
  have hS0_le : P.expect (S 0) ≤ B_opt := by
    have hopt := expect_stoppedValue_optimalStoppingTime P F hf_adapt
    rw [← hopt]
    exact hB_opt (optimalStoppingTime P F hf_adapt)
  exact ⟨hH_pred, hsbp X, le_trans hdual_le (le_trans hf_le_S (le_trans hsum_S hS0_le))⟩

end BanachBasicsAndDuality

/-! ## Section 2: Universal `n = 2`, Deterministic All-`n`, All-Horizon & `n = 3` Pietsch Lifts (Thms. P5-B2 & P5-B3) -/

section PietschLifts

/-- Elementary real identity `|a| + |b| = max |a + b| |a - b|` (core of the 5-line `n = 2` lift). -/
lemma abs_add_abs_eq_max (a b : ℝ) : |a| + |b| = max |a + b| |a - b| := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (by linarith : 0 ≤ a + b)]
    exact (max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)).symm
  · have hb' : b < 0 := lt_of_not_ge hb
    have h1 : |a| + |b| = a - b := by rw [abs_of_nonneg ha, abs_of_neg hb']; ring
    rw [h1, abs_of_nonneg (by linarith : 0 ≤ a - b)]
    exact (max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)).symm
  · have ha' : a < 0 := lt_of_not_ge ha
    have h1 : |a| + |b| = b - a := by rw [abs_of_neg ha', abs_of_nonneg hb]; ring
    have h2 : |a - b| = b - a := by rw [abs_of_neg (by linarith : a - b < 0)]; ring
    rw [h1, h2]
    exact (max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)).symm
  · have ha' : a < 0 := lt_of_not_ge ha
    have hb' : b < 0 := lt_of_not_ge hb
    have h1 : |a| + |b| = -(a + b) := by rw [abs_of_neg ha', abs_of_neg hb']; ring
    rw [h1, abs_of_neg (by linarith : a + b < 0)]
    exact (max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)).symm

/-- **Peak B — Theorem P5-B2(1) (Universal Exact `n = 2` Adapted Pietsch Lift & Integral Domination)**:
Given ANY `n = 2` adapted zero-sum vector witness `(W₀, W₁, W₂)` (`H₁ = -W₀ ∈ F₀`, `H₂ = W₂ ∈ F₁`)
and ANY finite Pietsch measure `(μ, u, C)` (`C ≥ 0`) together with adapted lifts `h₁ ∈ F₀`
(`E_μ[h₁ u] = H₁`, `|h₁| ≤ C / 2`) and `r ∈ F₁` (`E_μ[r u] = H₂ - H₁ / 2`, `|r| ≤ (C - |h₁|) / 2`),
setting `h₂ := h₁ / 2 + r`, `g₀ := -h₁`, `g₁ := h₁ - h₂`, `g₂ := h₂` yields:
1. `g₀ + g₁ + g₂ = 0` and `|g₀| + |g₁| + |g₂| ≤ C` EVERYWHERE;
2. `E_P[∑_{t=0}^2 ⟨W_t, X_t⟩] ≤ (C / 2) E_μ[Osc(⟨u, X⟩)]` for EVERY adapted `X`! -/
theorem banach_n2_adapted_lift_domination {Ω ι : Type*} [Fintype Ω] [Fintype ι] {d : ℕ}
    (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω 2)
    (μ : FiniteProbSpace ι) (u : ι → Fin d → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (X : Fin 3 → Ω → (Fin d → ℝ))
    (hX_adapt : ∀ i : Fin d, F.IsAdapted (fun t ω => X t ω i))
    (W : Fin 3 → Ω → (Fin d → ℝ))
    (hW_zero : ∀ ω i, W 0 ω i + W 1 ω i + W 2 ω i = 0)
    (h₁ r : Ω → ι → ℝ)
    (hh₁_meas : ∀ j : ι, F.IsMeasurable 0 (fun ω => h₁ ω j))
    (hr_meas : ∀ j : ι, F.IsMeasurable 1 (fun ω => r ω j))
    (hh₁_lift : ∀ ω i, μ.expect (fun j => h₁ ω j * u j i) = -W 0 ω i)
    (hr_lift : ∀ ω i, μ.expect (fun j => r ω j * u j i) = W 2 ω i + W 0 ω i / 2)
    (hh₁_bdd : ∀ ω j, |h₁ ω j| ≤ C / 2)
    (hr_bdd : ∀ ω j, |r ω j| ≤ (C - |h₁ ω j|) / 2) :
    let g : Fin 3 → Ω → ι → ℝ := fun t ω j =>
      match t with
      | ⟨0, _⟩ => -h₁ ω j
      | ⟨1, _⟩ => h₁ ω j / 2 - r ω j
      | ⟨2, _⟩ => h₁ ω j / 2 + r ω j
    (∀ ω j, g 0 ω j + g 1 ω j + g 2 ω j = 0) ∧
    (∀ ω j, |g 0 ω j| + |g 1 ω j| + |g 2 ω j| ≤ C) ∧
    P.expect (fun ω => ∑ t : Fin 3, vecDot (W t ω) (X t ω)) ≤
      (C / 2) * μ.expect (fun j => procOsc P F (fun t ω => vecDot (u j) (X t ω))) := by
  intro g
  have hg_zero : ∀ ω j, g 0 ω j + g 1 ω j + g 2 ω j = 0 := by
    intro ω j; dsimp only [g]; ring
  have hg_l1 : ∀ ω j, |g 0 ω j| + |g 1 ω j| + |g 2 ω j| ≤ C := by
    intro ω j
    dsimp only [g]
    have h1 := abs_add_abs_eq_max (h₁ ω j / 2 + r ω j) (r ω j - h₁ ω j / 2)
    have heq1 : |h₁ ω j / 2 - r ω j| = |r ω j - h₁ ω j / 2| := abs_sub_comm _ _
    have hsum : (h₁ ω j / 2 + r ω j) + (r ω j - h₁ ω j / 2) = 2 * r ω j := by ring
    have hdif : (h₁ ω j / 2 + r ω j) - (r ω j - h₁ ω j / 2) = h₁ ω j := by ring
    rw [abs_neg, heq1, add_assoc, add_comm |r ω j - h₁ ω j / 2|, h1, hsum, hdif]
    have h2r : |2 * r ω j| ≤ C - |h₁ ω j| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [hr_bdd ω j]
    have hh1_le : |h₁ ω j| ≤ C - |h₁ ω j| := by linarith [hh₁_bdd ω j]
    have hmax : max |2 * r ω j| |h₁ ω j| ≤ C - |h₁ ω j| := max_le h2r hh1_le
    linarith
  have hg_lift : ∀ (t : Fin 3) (ω : Ω) (i : Fin d),
      μ.expect (fun j => g t ω j * u j i) = W t ω i := by
    intro t ω i
    fin_cases t
    · change μ.expect (fun j => (-h₁ ω j) * u j i) = W 0 ω i
      have : (fun j => (-h₁ ω j) * u j i) = fun j => -(h₁ ω j * u j i) := funext fun j => by ring
      rw [this, μ.expect_neg, hh₁_lift ω i, neg_neg]
    · change μ.expect (fun j => (h₁ ω j / 2 - r ω j) * u j i) = W 1 ω i
      have : (fun j => (h₁ ω j / 2 - r ω j) * u j i) =
          fun j => (1 / 2 : ℝ) * (h₁ ω j * u j i) - r ω j * u j i := funext fun j => by ring
      rw [this, μ.expect_sub, μ.expect_const_mul, hh₁_lift ω i, hr_lift ω i]
      linarith [hW_zero ω i]
    · change μ.expect (fun j => (h₁ ω j / 2 + r ω j) * u j i) = W 2 ω i
      have : (fun j => (h₁ ω j / 2 + r ω j) * u j i) =
          fun j => (1 / 2 : ℝ) * (h₁ ω j * u j i) + r ω j * u j i := funext fun j => by ring
      rw [this, μ.expect_add, μ.expect_const_mul, hh₁_lift ω i, hr_lift ω i]
      ring
  have hfubini : P.expect (fun ω => ∑ t : Fin 3, vecDot (W t ω) (X t ω)) =
      μ.expect (fun j => P.expect (fun ω => ∑ t : Fin 3, g t ω j * vecDot (u j) (X t ω))) := by
    have hpt : ∀ ω, ∑ t : Fin 3, vecDot (W t ω) (X t ω) =
        μ.expect (fun j => ∑ t : Fin 3, g t ω j * vecDot (u j) (X t ω)) := by
      intro ω
      rw [μ.expect_sum Finset.univ _]
      refine Finset.sum_congr rfl fun t _ => ?_
      unfold vecDot
      have hrew : (fun j => g t ω j * ∑ i : Fin d, u j i * X t ω i) =
          fun j => ∑ i : Fin d, (g t ω j * u j i) * X t ω i := by
        funext j; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hrew, μ.expect_sum Finset.univ _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [μ.expect_mul_const, hg_lift t ω i]
    simp_rw [hpt]
    unfold FiniteProbSpace.expect
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun t _ => by ring
  refine ⟨hg_zero, hg_l1, ?_⟩
  rw [hfubini, ← μ.expect_const_mul]
  refine μ.expect_mono fun j => ?_
  have hY_adapt : F.IsAdapted (fun t ω => vecDot (u j) (X t ω)) := by
    intro t ω₁ ω₂ hrel
    dsimp only; unfold vecDot
    refine Finset.sum_congr rfl fun i _ => by
      have := hX_adapt i t ω₁ ω₂ hrel; dsimp only at this; rw [this]
  have hgj_adapt : ∀ t : Fin 3, F.IsMeasurable t (fun ω => g t ω j) := by
    intro t ω₁ ω₂ hrel
    fin_cases t
    · change -h₁ ω₁ j = -h₁ ω₂ j
      have h0 := hh₁_meas j ω₁ ω₂ hrel; dsimp only at h0; rw [h0]
    · change h₁ ω₁ j / 2 - r ω₁ j = h₁ ω₂ j / 2 - r ω₂ j
      have h0 := hh₁_meas j ω₁ ω₂ (F.refines (show (0 : Fin 3) ≤ 1 by decide) hrel)
      have h1 := hr_meas j ω₁ ω₂ hrel
      dsimp only at h0 h1; rw [h0, h1]
    · change h₁ ω₁ j / 2 + r ω₁ j = h₁ ω₂ j / 2 + r ω₂ j
      have h0 := hh₁_meas j ω₁ ω₂ (F.refines (show (0 : Fin 3) ≤ 2 by decide) hrel)
      have h1 := hr_meas j ω₁ ω₂ (F.refines (show (1 : Fin 3) ≤ 2 by decide) hrel)
      dsimp only at h0 h1; rw [h0, h1]
  have hgj_zero : ∀ ω, ∑ t : Fin 3, g t ω j = 0 := by
    intro ω; rw [Fin.sum_univ_three]; exact hg_zero ω j
  have hgj_l1 : ∀ ω, ∑ t : Fin 3, |g t ω j| ≤ C := by
    intro ω; rw [Fin.sum_univ_three]; exact hg_l1 ω j
  exact scalar_dual_le_half_osc P F (fun t ω => vecDot (u j) (X t ω)) hY_adapt
    (fun t ω => g t ω j) hgj_adapt hgj_zero hC hgj_l1

/-- Elementary 1D two-copy bound (zero Tonelli/integrals!): for any finite probability
distribution `p` and any bounded real values `y : α → ℝ` in `[a, b]`,
`∑_{t, s} p_t p_s |y_t - y_s| ≤ (1 / 2) * (b - a)`. -/
lemma expect_abs_diff_le_half_range {α : Type*} [Fintype α]
    (p : FiniteProbSpace α) (y : α → ℝ) {a b : ℝ}
    (ha : ∀ t, a ≤ y t) (hb : ∀ t, y t ≤ b) :
    p.expect (fun t => p.expect (fun s => |y t - y s|)) ≤ (1 / 2 : ℝ) * (b - a) := by
  by_cases hab : b ≤ a
  · have hconst : ∀ t, y t = a := fun t => le_antisymm (le_trans (hb t) hab) (ha t)
    have h0 : p.expect (fun t => p.expect (fun s => |y t - y s|)) = 0 := by
      have : (fun t => p.expect (fun s => |y t - y s|)) = fun _ => (0 : ℝ) := by
        funext t
        have : (fun s => |y t - y s|) = fun _ => (0 : ℝ) := by
          funext s; rw [hconst t, hconst s, sub_self, abs_zero]
        rw [this, p.expect_zero]
      rw [this, p.expect_zero]
    have hle : a ≤ b := by
      rcases exists_pos_prob p with ⟨t₀, _⟩
      exact le_trans (ha t₀) (hb t₀)
    linarith
  · have hpos : 0 < b - a := by linarith
    let z : α → ℝ := fun t => (y t - a) / (b - a)
    have hz0 : ∀ t, 0 ≤ z t := fun t => div_nonneg (by linarith [ha t]) (le_of_lt hpos)
    have hz1 : ∀ t, z t ≤ 1 := fun t => (div_le_one hpos).mpr (by linarith [hb t])
    have hpt : ∀ t s, |z t - z s| ≤ z t * (1 - z s) + (1 - z t) * z s := by
      intro t s
      have hzt0 := hz0 t; have hzt1 := hz1 t; have hzs0 := hz0 s; have hzs1 := hz1 s
      by_cases hle : z s ≤ z t
      · rw [abs_of_nonneg (by linarith)]; nlinarith
      · rw [abs_of_neg (by linarith)]; nlinarith
    have hscaled : p.expect (fun t => p.expect (fun s => |z t - z s|)) ≤ 1 / 2 := by
      calc
        p.expect (fun t => p.expect (fun s => |z t - z s|))
            ≤ p.expect (fun t => p.expect (fun s => z t * (1 - z s) + (1 - z t) * z s)) :=
              p.expect_mono fun t => p.expect_mono fun s => hpt t s
        _ = 2 * p.expect z * (1 - p.expect z) := by
              have hinner : ∀ t, p.expect (fun s => z t * (1 - z s) + (1 - z t) * z s) =
                  z t * (1 - p.expect z) + (1 - z t) * p.expect z := by
                intro t
                rw [p.expect_add, p.expect_const_mul, p.expect_const_mul, p.expect_sub,
                  p.expect_const]
              simp_rw [hinner]
              rw [p.expect_add, p.expect_mul_const, p.expect_mul_const, p.expect_sub,
                p.expect_const]
              ring
        _ ≤ 1 / 2 := by nlinarith [sq_nonneg (p.expect z - 1 / 2)]
    have hres : p.expect (fun t => p.expect (fun s => |y t - y s|)) =
        (b - a) * p.expect (fun t => p.expect (fun s => |z t - z s|)) := by
      rw [← p.expect_const_mul]
      congr 1; funext t; rw [← p.expect_const_mul]
      congr 1; funext s
      dsimp only [z]
      have hsub : (y t - a) / (b - a) - (y s - a) / (b - a) = (y t - y s) / (b - a) := by
        field_simp [ne_of_gt hpos]; ring
      rw [hsub, abs_div, abs_of_pos hpos]
      field_simp [ne_of_gt hpos]
    rw [hres]; nlinarith

/-- **Peak B — Theorem P5-B2(3) (Deterministic All-Horizon Integral Domination)**:
For ANY `FinNorm d`, ANY horizon `n ≥ 0`, ANY finite Pietsch domination `(μ, u, C)` (`C ≥ 0`),
ANY deterministic trajectory `x : Fin (n + 1) → (Fin d → ℝ)`, and ANY probability distribution
`p` on `Fin (n + 1)`, the barycenter `m i := p.expect (fun t => x t i)` satisfies:
`E_p[‖x_t - m‖_E] ≤ (C / 2) E_μ[max_t ⟨u, x_t⟩ - min_t ⟨u, x_t⟩]`. -/
theorem banach_deterministic_all_n_domination {d n : ℕ} {ι : Type*} [Fintype ι]
    (E : FinNorm d) (μ : FiniteProbSpace ι) (u : ι → Fin d → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hPietsch : IsPietschDom E μ u C)
    (x : Fin (n + 1) → (Fin d → ℝ)) (p : FiniteProbSpace (Fin (n + 1))) :
    let m : Fin d → ℝ := fun i => p.expect (fun t => x t i)
    let hne : (Finset.univ : Finset (Fin (n + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
    p.expect (fun t => E.norm (fun i => x t i - m i)) ≤
      (C / 2) * μ.expect (fun j =>
        Finset.univ.sup' hne (fun t => vecDot (u j) (x t)) -
        Finset.univ.inf' hne (fun t => vecDot (u j) (x t))) := by
  intro m hne
  -- Step 1: Jensen `‖x_t - m‖_E = ‖∑_s p_s (x_t - x_s)‖_E ≤ ∑_s p_s ‖x_t - x_s‖_E`
  have htri : ∀ (s : Finset (Fin (n + 1))) (v : Fin (n + 1) → Fin d → ℝ),
      E.norm (fun i => ∑ r ∈ s, v r i) ≤ ∑ r ∈ s, E.norm (v r) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro v; simp only [Finset.sum_empty]; exact le_of_eq E.norm_zero
    | insert a s ha ih =>
      intro v
      have hrew : (fun i => ∑ r ∈ insert a s, v r i) =
          fun i => v a i + ∑ r ∈ s, v r i := funext fun i => Finset.sum_insert ha
      rw [hrew, Finset.sum_insert ha]
      exact le_trans (E.norm_add_le _ _) (add_le_add (le_refl _) (ih v))
  have hjensen : ∀ t : Fin (n + 1),
      E.norm (fun i => x t i - m i) ≤ p.expect (fun s => E.norm (fun i => x t i - x s i)) := by
    intro t
    have hrepr : (fun i => x t i - m i) =
        fun i => ∑ s : Fin (n + 1), p.prob s * (x t i - x s i) := by
      funext i
      dsimp only [m]; unfold FiniteProbSpace.expect
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.prob_sum, one_mul]
    rw [hrepr]
    calc
      E.norm (fun i => ∑ s : Fin (n + 1), p.prob s * (x t i - x s i))
          ≤ ∑ s : Fin (n + 1), E.norm (fun i => p.prob s * (x t i - x s i)) :=
            htri Finset.univ (fun s i => p.prob s * (x t i - x s i))
      _ = p.expect (fun s => E.norm (fun i => x t i - x s i)) := by
            unfold FiniteProbSpace.expect
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [E.norm_smul, abs_of_nonneg (p.prob_nonneg s)]
  -- Step 2: Apply Pietsch domination and swap sums
  have hpietsch_step : p.expect (fun t => E.norm (fun i => x t i - m i)) ≤
      C * μ.expect (fun j => p.expect (fun t => p.expect (fun s => |vecDot (u j) (x t) - vecDot (u j) (x s)|))) := by
    calc
      p.expect (fun t => E.norm (fun i => x t i - m i))
          ≤ p.expect (fun t => p.expect (fun s => E.norm (fun i => x t i - x s i))) :=
            p.expect_mono hjensen
      _ ≤ p.expect (fun t => p.expect (fun s => C * μ.expect (fun j => |vecDot (u j) (fun i => x t i - x s i)|))) :=
            p.expect_mono fun t => p.expect_mono fun s => hPietsch.2 _
      _ = C * μ.expect (fun j => p.expect (fun t => p.expect (fun s => |vecDot (u j) (x t) - vecDot (u j) (x s)|))) := by
            simp_rw [vecDot_sub_right]
            unfold FiniteProbSpace.expect
            simp_rw [Finset.mul_sum]
            trans ∑ t : Fin (n + 1), ∑ j : ι, ∑ s : Fin (n + 1),
                p.prob t * (p.prob s * (C * (μ.prob j * |vecDot (u j) (x t) - vecDot (u j) (x s)|)))
            · refine Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.sum_comm]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              refine Finset.sum_congr rfl fun t _ => ?_
              refine Finset.sum_congr rfl fun s _ => by ring
  -- Step 3: Apply the 1D two-copy bound for each direction `j`
  have hbound : μ.expect (fun j => p.expect (fun t => p.expect (fun s => |vecDot (u j) (x t) - vecDot (u j) (x s)|))) ≤
      (1 / 2 : ℝ) * μ.expect (fun j =>
        Finset.univ.sup' hne (fun t => vecDot (u j) (x t)) -
        Finset.univ.inf' hne (fun t => vecDot (u j) (x t))) := by
    rw [← μ.expect_const_mul]
    refine μ.expect_mono fun j => expect_abs_diff_le_half_range p (fun t => vecDot (u j) (x t))
      (fun t => Finset.inf'_le (fun r => vecDot (u j) (x r)) (Finset.mem_univ t))
      (fun t => Finset.le_sup' (fun r => vecDot (u j) (x r)) (Finset.mem_univ t))
  have hmul := mul_le_mul_of_nonneg_left hbound hC
  linarith

/-- **Peak B — Theorem P5-B3(1) (Universal All-Horizon `n ≥ 1` Pietsch Lift — Horizon-Independent `C`)**:
For EVERY horizon `n ≥ 1`, ANY adapted zero-sum dual witness `W` with dual-norm budgets `∑ a_t ≤ 1`,
and ANY adapted lifts `g_t` (`t < n`) with `E_μ[g_t u] = W_t` and `|g_t| ≤ C a_t`, setting
`g_n := -∑_{t < n} g_t` gives `∑_{t ≤ n} g_t = 0`, `∑_{t ≤ n} |g_t| ≤ 2 C`, and
`E_P[∑_{t ≤ n} ⟨W_t, X_t⟩] ≤ C · E_μ[Osc(⟨u, X⟩)]`! -/
theorem banach_all_n_pietsch_lift {Ω ι : Type*} [Fintype Ω] [Fintype ι] {n d : ℕ}
    (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
    (μ : FiniteProbSpace ι) (u : ι → Fin d → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (X : Fin (n + 1) → Ω → (Fin d → ℝ))
    (hX_adapt : ∀ i : Fin d, F.IsAdapted (fun t ω => X t ω i))
    (W : Fin (n + 1) → Ω → (Fin d → ℝ))
    (hW_zero : ∀ ω i, ∑ t : Fin (n + 1), W t ω i = 0)
    (a : Fin (n + 1) → Ω → ℝ) (ha_nn : ∀ t ω, 0 ≤ a t ω) (ha_sum : ∀ ω, ∑ t : Fin (n + 1), a t ω ≤ 1)
    (g_init : Fin n → Ω → ι → ℝ)
    (hg_meas : ∀ (t : Fin n) (j : ι), F.IsMeasurable t.castSucc (fun ω => g_init t ω j))
    (hg_lift : ∀ (t : Fin n) (ω : Ω) (i : Fin d), μ.expect (fun j => g_init t ω j * u j i) = W t.castSucc ω i)
    (hg_bdd : ∀ (t : Fin n) (ω : Ω) (j : ι), |g_init t ω j| ≤ C * a t.castSucc ω) :
    let g : Fin (n + 1) → Ω → ι → ℝ := fun t ω j =>
      if h : t.val < n then g_init ⟨t.val, h⟩ ω j else -(∑ s : Fin n, g_init s ω j)
    (∀ ω j, ∑ t : Fin (n + 1), g t ω j = 0) ∧
    (∀ ω j, ∑ t : Fin (n + 1), |g t ω j| ≤ 2 * C) ∧
    P.expect (fun ω => ∑ t : Fin (n + 1), vecDot (W t ω) (X t ω)) ≤
      C * μ.expect (fun j => procOsc P F (fun t ω => vecDot (u j) (X t ω))) := by
  intro g
  have hg_cast : ∀ (t : Fin n) (ω : Ω) (j : ι), g t.castSucc ω j = g_init t ω j := by
    intro t ω j; dsimp only [g]; simp [t.isLt]
  have hg_last : ∀ (ω : Ω) (j : ι), g (Fin.last n) ω j = -(∑ s : Fin n, g_init s ω j) := by
    intro ω j; dsimp only [g]; simp
  have hg_zero : ∀ ω j, ∑ t : Fin (n + 1), g t ω j = 0 := by
    intro ω j
    rw [Fin.sum_univ_castSucc, hg_last]
    simp_rw [hg_cast]; ring
  have hg_l1 : ∀ ω j, ∑ t : Fin (n + 1), |g t ω j| ≤ 2 * C := by
    intro ω j
    rw [Fin.sum_univ_castSucc, hg_last, abs_neg]
    simp_rw [hg_cast]
    have htri : |∑ s : Fin n, g_init s ω j| ≤ ∑ s : Fin n, |g_init s ω j| :=
      Finset.abs_sum_le_sum_abs _ _
    have hsum_bdd : ∑ s : Fin n, |g_init s ω j| ≤ C := by
      calc
        ∑ s : Fin n, |g_init s ω j|
            ≤ ∑ s : Fin n, C * a s.castSucc ω := Finset.sum_le_sum fun s _ => hg_bdd s ω j
        _ = C * ∑ s : Fin n, a s.castSucc ω := (Finset.mul_sum _ _ _).symm
        _ ≤ C * ∑ t : Fin (n + 1), a t ω := by
              refine mul_le_mul_of_nonneg_left ?_ hC
              rw [Fin.sum_univ_castSucc]; linarith [ha_nn (Fin.last n) ω]
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left (ha_sum ω) hC
        _ = C := mul_one C
    linarith
  have hg_lift_all : ∀ (t : Fin (n + 1)) (ω : Ω) (i : Fin d),
      μ.expect (fun j => g t ω j * u j i) = W t ω i := by
    intro t ω i
    refine Fin.lastCases ?_ ?_ t
    · simp_rw [hg_last]
      have hrew : (fun j => -(∑ s : Fin n, g_init s ω j) * u j i) =
          fun j => -(∑ s : Fin n, g_init s ω j * u j i) := by
        funext j; rw [neg_mul, Finset.sum_mul]
      rw [hrew, μ.expect_neg, μ.expect_sum Finset.univ _]
      simp_rw [hg_lift]
      have hz := hW_zero ω i
      rw [Fin.sum_univ_castSucc] at hz
      linarith
    · intro s; simp_rw [hg_cast]; exact hg_lift s ω i
  have hfubini : P.expect (fun ω => ∑ t : Fin (n + 1), vecDot (W t ω) (X t ω)) =
      μ.expect (fun j => P.expect (fun ω => ∑ t : Fin (n + 1), g t ω j * vecDot (u j) (X t ω))) := by
    have hpt : ∀ ω, ∑ t : Fin (n + 1), vecDot (W t ω) (X t ω) =
        μ.expect (fun j => ∑ t : Fin (n + 1), g t ω j * vecDot (u j) (X t ω)) := by
      intro ω
      rw [μ.expect_sum Finset.univ _]
      refine Finset.sum_congr rfl fun t _ => ?_
      unfold vecDot
      have hrew : (fun j => g t ω j * ∑ i : Fin d, u j i * X t ω i) =
          fun j => ∑ i : Fin d, (g t ω j * u j i) * X t ω i := by
        funext j; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hrew, μ.expect_sum Finset.univ _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [μ.expect_mul_const, hg_lift_all t ω i]
    simp_rw [hpt]
    unfold FiniteProbSpace.expect
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun t _ => by ring
  refine ⟨hg_zero, hg_l1, ?_⟩
  rw [hfubini, ← μ.expect_const_mul]
  refine μ.expect_mono fun j => ?_
  have hY_adapt : F.IsAdapted (fun t ω => vecDot (u j) (X t ω)) := by
    intro t ω₁ ω₂ hrel; dsimp only; unfold vecDot
    refine Finset.sum_congr rfl fun i _ => by
      have := hX_adapt i t ω₁ ω₂ hrel; dsimp only at this; rw [this]
  have hgj_adapt : ∀ t : Fin (n + 1), F.IsMeasurable t (fun ω => g t ω j) := by
    intro t
    refine Fin.lastCases ?_ ?_ t
    · intro ω₁ ω₂ hrel
      simp_rw [hg_last]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      have hle : s.castSucc ≤ Fin.last n := Fin.le_last _
      exact hg_meas s j ω₁ ω₂ (F.refines hle hrel)
    · intro s; simp_rw [hg_cast]; exact hg_meas s j
  have hup := scalar_dual_le_half_osc P F (fun t ω => vecDot (u j) (X t ω)) hY_adapt
    (fun t ω => g t ω j) hgj_adapt (fun ω => hg_zero ω j) (by linarith) (fun ω => hg_l1 ω j)
  have h2C : 2 * C / 2 = C := by ring
  rwa [h2C] at hup

/-- **Peak B — Theorem P5-B3(2) (Sharpened `n = 3` Adaptive Pietsch Lift — Factor `3/4`)**:
At horizon `n = 3`, combining the balanced `t = 0, 1` lift (`h₂ = h₁/2 + r`) with the
adaptive `t = 2` branch (`a₂ ≤ a₃` vs `a₃ < a₂`) yields `∑_{t=0}^3 |g_t| ≤ (3/2) C`
everywhere, and hence `E_P[∑_{t=0}^3 ⟨W_t, X_t⟩] ≤ (3 C / 4) E_μ[Osc(⟨u, X⟩)]`! -/
theorem banach_n3_pietsch_lift {Ω ι : Type*} [Fintype Ω] [Fintype ι] {d : ℕ}
    (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω 3)
    (μ : FiniteProbSpace ι) (u : ι → Fin d → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (X : Fin 4 → Ω → (Fin d → ℝ))
    (hX_adapt : ∀ i : Fin d, F.IsAdapted (fun t ω => X t ω i))
    (W : Fin 4 → Ω → (Fin d → ℝ))
    (hW_zero : ∀ ω i, W 0 ω i + W 1 ω i + W 2 ω i + W 3 ω i = 0)
    (a : Fin 4 → Ω → ℝ) (b₂ : Ω → ℝ)
    (_ha_nn : ∀ t ω, 0 ≤ a t ω)
    (ha_sum : ∀ ω, a 0 ω + a 1 ω + a 2 ω + a 3 ω ≤ 1)
    (ha₂_meas : F.IsMeasurable 2 (a 2)) (ha₃_meas : F.IsMeasurable 2 (a 3))
    (hb₂_lo : ∀ ω, a 0 ω ≤ a 1 ω + b₂ ω)
    (hb₂_hi1 : ∀ ω, b₂ ω ≤ a 0 ω + a 1 ω) (hb₂_hi2 : ∀ ω, b₂ ω ≤ a 2 ω + a 3 ω)
    (h₁ r g₂_alt g₃_alt : Ω → ι → ℝ)
    (hh₁_meas : ∀ j, F.IsMeasurable 0 (fun ω => h₁ ω j))
    (hr_meas : ∀ j, F.IsMeasurable 1 (fun ω => r ω j))
    (hg₂_meas : ∀ j, F.IsMeasurable 2 (fun ω => g₂_alt ω j))
    (hg₃_meas : ∀ j, F.IsMeasurable 2 (fun ω => g₃_alt ω j))
    (hh₁_lift : ∀ ω i, μ.expect (fun j => h₁ ω j * u j i) = -W 0 ω i)
    (hr_lift : ∀ ω i, μ.expect (fun j => r ω j * u j i) = W 2 ω i + W 3 ω i + W 0 ω i / 2)
    (hg₂_lift : ∀ ω i, μ.expect (fun j => g₂_alt ω j * u j i) = W 2 ω i)
    (hg₃_lift : ∀ ω i, μ.expect (fun j => g₃_alt ω j * u j i) = W 3 ω i)
    (hh₁_bdd : ∀ ω j, |h₁ ω j| ≤ C * a 0 ω)
    (hr_bdd : ∀ ω j, |r ω j| ≤ (C * (a 0 ω + a 1 ω + b₂ ω) - |h₁ ω j|) / 2)
    (hg₂_bdd : ∀ ω j, |g₂_alt ω j| ≤ C * a 2 ω)
    (hg₃_bdd : ∀ ω j, |g₃_alt ω j| ≤ C * a 3 ω) :
    let h₂ : Ω → ι → ℝ := fun ω j => h₁ ω j / 2 + r ω j
    let g : Fin 4 → Ω → ι → ℝ := fun t ω j =>
      match t with
      | ⟨0, _⟩ => -h₁ ω j
      | ⟨1, _⟩ => h₁ ω j - h₂ ω j
      | ⟨2, _⟩ => if a 2 ω ≤ a 3 ω then g₂_alt ω j else h₂ ω j - g₃_alt ω j
      | ⟨3, _⟩ => if a 2 ω ≤ a 3 ω then h₂ ω j - g₂_alt ω j else g₃_alt ω j
    (∀ ω j, g 0 ω j + g 1 ω j + g 2 ω j + g 3 ω j = 0) ∧
    (∀ ω j, |g 0 ω j| + |g 1 ω j| + |g 2 ω j| + |g 3 ω j| ≤ (3 / 2 : ℝ) * C) ∧
    P.expect (fun ω => ∑ t : Fin 4, vecDot (W t ω) (X t ω)) ≤
      (3 * C / 4) * μ.expect (fun j => procOsc P F (fun t ω => vecDot (u j) (X t ω))) := by
  intro h₂ g
  have hg_zero : ∀ ω j, g 0 ω j + g 1 ω j + g 2 ω j + g 3 ω j = 0 := by
    intro ω j; dsimp only [g, h₂]; split_ifs <;> ring
  have hg_l1 : ∀ ω j, |g 0 ω j| + |g 1 ω j| + |g 2 ω j| + |g 3 ω j| ≤ (3 / 2 : ℝ) * C := by
    intro ω j
    -- Step A: `|g_0| + |g_1| + |h_2| ≤ C (a_0 + a_1 + b_2)`
    have h012 : |g 0 ω j| + |g 1 ω j| + |h₂ ω j| ≤ C * (a 0 ω + a 1 ω + b₂ ω) := by
      dsimp only [g, h₂]
      have h1 := abs_add_abs_eq_max (h₁ ω j / 2 + r ω j) (r ω j - h₁ ω j / 2)
      have heq1 : |h₁ ω j - (h₁ ω j / 2 + r ω j)| = |r ω j - h₁ ω j / 2| := by
        rw [show h₁ ω j - (h₁ ω j / 2 + r ω j) = -(r ω j - h₁ ω j / 2) by ring, abs_neg]
      have hsum : (h₁ ω j / 2 + r ω j) + (r ω j - h₁ ω j / 2) = 2 * r ω j := by ring
      have hdif : (h₁ ω j / 2 + r ω j) - (r ω j - h₁ ω j / 2) = h₁ ω j := by ring
      rw [abs_neg, heq1, add_assoc, add_comm |r ω j - h₁ ω j / 2|, h1, hsum, hdif]
      have h2r : |2 * r ω j| ≤ C * (a 0 ω + a 1 ω + b₂ ω) - |h₁ ω j| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [hr_bdd ω j]
      have hh1_le : |h₁ ω j| ≤ C * (a 0 ω + a 1 ω + b₂ ω) - |h₁ ω j| := by
        have := mul_le_mul_of_nonneg_left (hb₂_lo ω) hC
        linarith [hh₁_bdd ω j]
      have hmax := max_le h2r hh1_le
      linarith
    -- Step B: `|g_2| + |g_3| ≤ |h_2| + 2 C min(a_2, a_3)`
    have h23 : |g 2 ω j| + |g 3 ω j| ≤ |h₂ ω j| + 2 * C * min (a 2 ω) (a 3 ω) := by
      dsimp only [g]
      by_cases hcmp : a 2 ω ≤ a 3 ω
      · simp only [hcmp, ↓reduceIte, min_eq_left hcmp]
        have htri : |h₂ ω j - g₂_alt ω j| ≤ |h₂ ω j| + |g₂_alt ω j| := by
          have := abs_add_le (h₂ ω j) (-g₂_alt ω j)
          rw [← sub_eq_add_neg, abs_neg] at this; exact this
        linarith [hg₂_bdd ω j]
      · simp only [hcmp, ↓reduceIte, min_eq_right (le_of_not_ge hcmp)]
        have htri : |h₂ ω j - g₃_alt ω j| ≤ |h₂ ω j| + |g₃_alt ω j| := by
          have := abs_add_le (h₂ ω j) (-g₃_alt ω j)
          rw [← sub_eq_add_neg, abs_neg] at this; exact this
        linarith [hg₃_bdd ω j]
    -- Step C: `a_0 + a_1 + b_2 + 2 min(a_2, a_3) ≤ 3/2`
    have h32 : a 0 ω + a 1 ω + b₂ ω + 2 * min (a 2 ω) (a 3 ω) ≤ 3 / 2 := by
      have hmin2 : 2 * min (a 2 ω) (a 3 ω) ≤ a 2 ω + a 3 ω := by
        linarith [min_le_left (a 2 ω) (a 3 ω), min_le_right (a 2 ω) (a 3 ω)]
      have hb_half : b₂ ω ≤ 1 / 2 := by linarith [hb₂_hi1 ω, hb₂_hi2 ω, ha_sum ω]
      linarith [ha_sum ω]
    have hmul := mul_le_mul_of_nonneg_left h32 hC
    linarith
  have hg_lift : ∀ (t : Fin 4) (ω : Ω) (i : Fin d),
      μ.expect (fun j => g t ω j * u j i) = W t ω i := by
    have hh₂_lift : ∀ ω i, μ.expect (fun j => h₂ ω j * u j i) = W 2 ω i + W 3 ω i := by
      intro ω i
      have hrew : (fun j => h₂ ω j * u j i) =
          fun j => (1 / 2 : ℝ) * (h₁ ω j * u j i) + r ω j * u j i := by
        funext j; dsimp only [h₂]; ring
      rw [hrew, μ.expect_add, μ.expect_const_mul, hh₁_lift ω i, hr_lift ω i]; ring
    intro t ω i
    fin_cases t
    · change μ.expect (fun j => (-h₁ ω j) * u j i) = W 0 ω i
      have hrew : (fun j => (-h₁ ω j) * u j i) = fun j => -(h₁ ω j * u j i) := funext fun j => by ring
      rw [hrew, μ.expect_neg, hh₁_lift ω i, neg_neg]
    · change μ.expect (fun j => (h₁ ω j - h₂ ω j) * u j i) = W 1 ω i
      have hrew : (fun j => (h₁ ω j - h₂ ω j) * u j i) =
          fun j => h₁ ω j * u j i - h₂ ω j * u j i := funext fun j => by ring
      rw [hrew, μ.expect_sub, hh₁_lift ω i, hh₂_lift ω i]
      linarith [hW_zero ω i]
    · change μ.expect (fun j => (if a 2 ω ≤ a 3 ω then g₂_alt ω j else h₂ ω j - g₃_alt ω j) * u j i) = W 2 ω i
      by_cases hcmp : a 2 ω ≤ a 3 ω
      · simp only [hcmp, ↓reduceIte]; exact hg₂_lift ω i
      · simp only [hcmp, ↓reduceIte]
        have hrew : (fun j => (h₂ ω j - g₃_alt ω j) * u j i) =
            fun j => h₂ ω j * u j i - g₃_alt ω j * u j i := funext fun j => by ring
        rw [hrew, μ.expect_sub, hh₂_lift ω i, hg₃_lift ω i]; ring
    · change μ.expect (fun j => (if a 2 ω ≤ a 3 ω then h₂ ω j - g₂_alt ω j else g₃_alt ω j) * u j i) = W 3 ω i
      by_cases hcmp : a 2 ω ≤ a 3 ω
      · simp only [hcmp, ↓reduceIte]
        have hrew : (fun j => (h₂ ω j - g₂_alt ω j) * u j i) =
            fun j => h₂ ω j * u j i - g₂_alt ω j * u j i := funext fun j => by ring
        rw [hrew, μ.expect_sub, hh₂_lift ω i, hg₂_lift ω i]; ring
      · simp only [hcmp, ↓reduceIte]; exact hg₃_lift ω i
  have hfubini : P.expect (fun ω => ∑ t : Fin 4, vecDot (W t ω) (X t ω)) =
      μ.expect (fun j => P.expect (fun ω => ∑ t : Fin 4, g t ω j * vecDot (u j) (X t ω))) := by
    have hpt : ∀ ω, ∑ t : Fin 4, vecDot (W t ω) (X t ω) =
        μ.expect (fun j => ∑ t : Fin 4, g t ω j * vecDot (u j) (X t ω)) := by
      intro ω
      rw [μ.expect_sum Finset.univ _]
      refine Finset.sum_congr rfl fun t _ => ?_
      unfold vecDot
      have hrew : (fun j => g t ω j * ∑ i : Fin d, u j i * X t ω i) =
          fun j => ∑ i : Fin d, (g t ω j * u j i) * X t ω i := by
        funext j; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hrew, μ.expect_sum Finset.univ _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [μ.expect_mul_const, hg_lift t ω i]
    simp_rw [hpt]
    unfold FiniteProbSpace.expect
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun t _ => by ring
  refine ⟨hg_zero, hg_l1, ?_⟩
  rw [hfubini, ← μ.expect_const_mul]
  refine μ.expect_mono fun j => ?_
  have hY_adapt : F.IsAdapted (fun t ω => vecDot (u j) (X t ω)) := by
    intro t ω₁ ω₂ hrel; dsimp only; unfold vecDot
    refine Finset.sum_congr rfl fun i _ => by
      have := hX_adapt i t ω₁ ω₂ hrel; dsimp only at this; rw [this]
  have hgj_adapt : ∀ t : Fin 4, F.IsMeasurable t (fun ω => g t ω j) := by
    intro t ω₁ ω₂ hrel
    fin_cases t
    · change -h₁ ω₁ j = -h₁ ω₂ j
      have h0 := hh₁_meas j ω₁ ω₂ hrel; dsimp only at h0; rw [h0]
    · change h₁ ω₁ j - (h₁ ω₁ j / 2 + r ω₁ j) = h₁ ω₂ j - (h₁ ω₂ j / 2 + r ω₂ j)
      have h0 := hh₁_meas j ω₁ ω₂ (F.refines (show (0 : Fin 4) ≤ 1 by decide) hrel)
      have h1 := hr_meas j ω₁ ω₂ hrel
      dsimp only at h0 h1; rw [h0, h1]
    · change (if a 2 ω₁ ≤ a 3 ω₁ then g₂_alt ω₁ j else h₁ ω₁ j / 2 + r ω₁ j - g₃_alt ω₁ j) =
             (if a 2 ω₂ ≤ a 3 ω₂ then g₂_alt ω₂ j else h₁ ω₂ j / 2 + r ω₂ j - g₃_alt ω₂ j)
      have ha2 := ha₂_meas ω₁ ω₂ hrel; have ha3 := ha₃_meas ω₁ ω₂ hrel
      have hg2 := hg₂_meas j ω₁ ω₂ hrel; have hg3 := hg₃_meas j ω₁ ω₂ hrel
      have h0 := hh₁_meas j ω₁ ω₂ (F.refines (show (0 : Fin 4) ≤ 2 by decide) hrel)
      have h1 := hr_meas j ω₁ ω₂ (F.refines (show (1 : Fin 4) ≤ 2 by decide) hrel)
      dsimp only at ha2 ha3 hg2 hg3 h0 h1
      rw [ha2, ha3, hg2, hg3, h0, h1]
    · change (if a 2 ω₁ ≤ a 3 ω₁ then h₁ ω₁ j / 2 + r ω₁ j - g₂_alt ω₁ j else g₃_alt ω₁ j) =
             (if a 2 ω₂ ≤ a 3 ω₂ then h₁ ω₂ j / 2 + r ω₂ j - g₂_alt ω₂ j else g₃_alt ω₂ j)
      have h2 := F.refines (show (2 : Fin 4) ≤ 3 by decide) hrel
      have ha2 := ha₂_meas ω₁ ω₂ h2; have ha3 := ha₃_meas ω₁ ω₂ h2
      have hg2 := hg₂_meas j ω₁ ω₂ h2; have hg3 := hg₃_meas j ω₁ ω₂ h2
      have h0 := hh₁_meas j ω₁ ω₂ (F.refines (show (0 : Fin 4) ≤ 3 by decide) hrel)
      have h1 := hr_meas j ω₁ ω₂ (F.refines (show (1 : Fin 4) ≤ 3 by decide) hrel)
      dsimp only at ha2 ha3 hg2 hg3 h0 h1
      rw [ha2, ha3, hg2, hg3, h0, h1]
  have hgj_zero : ∀ ω, ∑ t : Fin 4, g t ω j = 0 := by
    intro ω; rw [Fin.sum_univ_four]; exact hg_zero ω j
  have hgj_l1 : ∀ ω, ∑ t : Fin 4, |g t ω j| ≤ (3 / 2 : ℝ) * C := by
    intro ω; rw [Fin.sum_univ_four]; exact hg_l1 ω j
  have hup := scalar_dual_le_half_osc P F (fun t ω => vecDot (u j) (X t ω)) hY_adapt
    (fun t ω => g t ω j) hgj_adapt hgj_zero (by positivity) hgj_l1
  have h34 : (3 / 2 : ℝ) * C / 2 = 3 * C / 4 := by ring
  rwa [h34] at hup

end PietschLifts

/-! ## Section 3: Exact Closed-Form `ℓ_1^d` `1`-Summing Constant & Binomial Identity (Thm. P5-B4(3)) -/

section L1KhintchineExact

/-- Unnormalized Rademacher sum `S_d = ∑_{ε ∈ {±1}^d} |∑_{i < d} ε_i|`. -/
def radAbsSum (d : ℕ) : ℝ :=
  ∑ ε : Fin d → Bool, |∑ i : Fin d, parityBitSign (ε i)|

/-- Khintchine constant `K_d = E_{ε ~ Unif{±1}^d}[|∑_{i < d} ε_i|] = S_d / 2^d`. -/
noncomputable def khintchineL1 (d : ℕ) : ℝ := radAbsSum d / (2 : ℝ) ^ d

/-- **Peak B — Theorem P5-B4(3)a (Exact `ℓ_1^d` Pietsch Domination & Matching Lower Bound)**:
For EVERY dimension `d ≥ 1`:
1. **(3-line Cyclic-Shift Convexity Upper Bound)**: For EVERY `x : Fin d → ℝ`,
   `(K_d / d) * (∑_i |x_i|) ≤ (1 / 2^d) * ∑_{ε ∈ {±1}^d} |∑_i ε_i x_i|`,
   so `‖x‖_1 ≤ (d / K_d) E_ε[|⟨ε, x⟩|]` (proving `π_1(id_{ℓ_1^d}) ≤ d / K_d`);
2. **(Exact Matching Rademacher Corner Bound)**: For EVERY `u : Fin d → ℝ` with `|u_i| ≤ 1`,
   `(1 / 2^d) * ∑_{ε ∈ {±1}^d} |∑_i ε_i u_i| ≤ K_d` (proving `π_1(id_{ℓ_1^d}) ≥ d / K_d`). -/
theorem l1_pietsch_domination_exact {d : ℕ} (hd : 1 ≤ d) :
    (∀ x : Fin d → ℝ,
      (khintchineL1 d / (d : ℝ)) * (∑ i : Fin d, |x i|) ≤
        (1 / (2 : ℝ) ^ d) * ∑ ε : Fin d → Bool, |∑ i : Fin d, parityBitSign (ε i) * x i|) ∧
    (∀ u : Fin d → ℝ, (∀ i, |u i| ≤ 1) →
      (1 / (2 : ℝ) ^ d) * ∑ ε : Fin d → Bool, |∑ i : Fin d, parityBitSign (ε i) * u i| ≤
        khintchineL1 d) := by
  have : NeZero d := ⟨by omega⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  -- Sign-flip invariance: multiplying each coordinate by `parityBitSign (s i)` preserves the Rademacher sum!
  have hsign_inv : ∀ (s : Fin d → Bool) (y : Fin d → ℝ),
      ∑ ε : Fin d → Bool, |∑ i : Fin d, parityBitSign (ε i) * (parityBitSign (s i) * y i)| =
      ∑ ε : Fin d → Bool, |∑ i : Fin d, parityBitSign (ε i) * y i| := by
    intro s y
    let flip : (Fin d → Bool) → (Fin d → Bool) := fun ε i => if s i then ε i else !ε i
    have hinv : Function.Involutive flip := by
      intro ε; funext i; dsimp only [flip]; cases s i <;> simp
    have hpt : ∀ ε i, parityBitSign (flip ε i) * y i =
        parityBitSign (ε i) * (parityBitSign (s i) * y i) := by
      intro ε i; dsimp only [flip, parityBitSign]; cases s i <;> cases ε i <;> norm_num
    calc
      ∑ ε : Fin d → Bool, |∑ i : Fin d, parityBitSign (ε i) * (parityBitSign (s i) * y i)|
          = ∑ ε : Fin d → Bool, |∑ i : Fin d, parityBitSign (flip ε i) * y i| := by
            refine Finset.sum_congr rfl fun ε _ => congrArg abs (Finset.sum_congr rfl fun i _ => (hpt ε i).symm)
      _ = ∑ ε : Fin d → Bool, |∑ i : Fin d, parityBitSign (ε i) * y i| :=
            Fintype.sum_equiv (Equiv.ofBijective flip hinv.bijective) _ _ (fun _ => rfl)
  -- Cyclic-shift invariance on `Fin d`
  have hshift_inv : ∀ (k : Fin d) (y : Fin d → ℝ),
      ∑ ε : Fin d → Bool, |∑ i : Fin d, parityBitSign (ε i) * y (i + k)| =
      ∑ ε : Fin d → Bool, |∑ i : Fin d, parityBitSign (ε i) * y i| := by
    intro k y
    let rot : (Fin d → Bool) → (Fin d → Bool) := fun ε i => ε (i - k)
    let rotInv : (Fin d → Bool) → (Fin d → Bool) := fun ε i => ε (i + k)
    have hbij : Function.Bijective rot := Function.bijective_iff_has_inverse.mpr
      ⟨rotInv, fun ε => by funext i; simp [rot, rotInv], fun ε => by funext i; simp [rot, rotInv]⟩
    have hinner : ∀ ε : Fin d → Bool,
        ∑ i : Fin d, parityBitSign (rot ε i) * y i =
        ∑ i : Fin d, parityBitSign (ε i) * y (i + k) := by
      intro ε
      refine (Fintype.sum_equiv (Equiv.addRight k)
        (fun i => parityBitSign (ε i) * y (i + k))
        (fun i => parityBitSign (rot ε i) * y i) (fun i => ?_)).symm
      simp [rot]
    calc
      ∑ ε : Fin d → Bool, |∑ i : Fin d, parityBitSign (ε i) * y (i + k)|
          = ∑ ε : Fin d → Bool, |∑ i : Fin d, parityBitSign (rot ε i) * y i| :=
            Finset.sum_congr rfl fun ε _ => congrArg abs (hinner ε).symm
      _ = ∑ ε : Fin d → Bool, |∑ i : Fin d, parityBitSign (ε i) * y i| :=
            Fintype.sum_equiv (Equiv.ofBijective rot hbij) _ _ (fun _ => rfl)
  constructor
  · -- Part 1: Replace `x_i` by `|x_i|` via sign flip, average over cyclic shifts `k : Fin d`, apply triangle inequality!
    intro x
    let s : Fin d → Bool := fun i => decide (0 ≤ x i)
    have habs_eq : ∀ i : Fin d, parityBitSign (s i) * x i = |x i| := by
      intro i; dsimp only [s, parityBitSign]
      by_cases h : 0 ≤ x i
      · simp [h, abs_of_nonneg h]
      · simp [h, abs_of_neg (lt_of_not_ge h)]
    have h1 : ∑ ε : Fin d → Bool, |∑ i : Fin d, parityBitSign (ε i) * x i| =
        ∑ ε : Fin d → Bool, |∑ i : Fin d, parityBitSign (ε i) * (|x i|)| := by
      rw [← hsign_inv s x]
      refine Finset.sum_congr rfl fun ε _ => congrArg abs (Finset.sum_congr rfl fun i _ => by rw [habs_eq i])
    have havg : (d : ℝ) * ∑ ε : Fin d → Bool, |∑ i : Fin d, parityBitSign (ε i) * (|x i|)| =
        ∑ ε : Fin d → Bool, ∑ k : Fin d, |∑ i : Fin d, parityBitSign (ε i) * (|x (i + k)|)| := by
      rw [Finset.sum_comm]
      have hterm : ∀ k : Fin d,
          ∑ ε : Fin d → Bool, |∑ i : Fin d, parityBitSign (ε i) * (|x (i + k)|)| =
          ∑ ε : Fin d → Bool, |∑ i : Fin d, parityBitSign (ε i) * (|x i|)| :=
        fun k => hshift_inv k (fun i => |x i|)
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have htri : (∑ i : Fin d, |x i|) * radAbsSum d ≤
        ∑ ε : Fin d → Bool, ∑ k : Fin d, |∑ i : Fin d, parityBitSign (ε i) * (|x (i + k)|)| := by
      unfold radAbsSum
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ε _ => ?_
      have hsum_k : ∑ k : Fin d, ∑ i : Fin d, parityBitSign (ε i) * (|x (i + k)|) =
          (∑ j : Fin d, |x j|) * ∑ i : Fin d, parityBitSign (ε i) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]
        have hrot : ∑ k : Fin d, |x (i + k)| = ∑ j : Fin d, |x j| :=
          Fintype.sum_equiv (Equiv.addLeft i) _ _ (fun _ => rfl)
        rw [hrot, mul_comm]
      have hsum_nn : 0 ≤ ∑ j : Fin d, |x j| := Finset.sum_nonneg fun j _ => abs_nonneg (x j)
      calc
        (∑ j : Fin d, |x j|) * |∑ i : Fin d, parityBitSign (ε i)|
            = |(∑ j : Fin d, |x j|) * ∑ i : Fin d, parityBitSign (ε i)| := by
              rw [abs_mul, abs_of_nonneg hsum_nn]
        _ = |∑ k : Fin d, ∑ i : Fin d, parityBitSign (ε i) * (|x (i + k)|)| := by rw [hsum_k]
        _ ≤ ∑ k : Fin d, |∑ i : Fin d, parityBitSign (ε i) * (|x (i + k)|)| :=
              Finset.abs_sum_le_sum_abs _ _
    rw [h1]
    unfold khintchineL1
    have hle : (∑ i : Fin d, |x i|) * radAbsSum d ≤
        (d : ℝ) * ∑ ε : Fin d → Bool, |∑ i : Fin d, parityBitSign (ε i) * (|x i|)| := by
      linarith
    have hdiv := (div_le_div_iff_of_pos_right (mul_pos hd_pos h2d_pos)).mpr hle
    have hlhs : (∑ i : Fin d, |x i|) * radAbsSum d / ((d : ℝ) * (2 : ℝ) ^ d) =
        radAbsSum d / (2 : ℝ) ^ d / (d : ℝ) * ∑ i : Fin d, |x i| := by
      field_simp [ne_of_gt hd_pos, ne_of_gt h2d_pos]
    have hrhs : (d : ℝ) * (∑ ε : Fin d → Bool, |∑ i : Fin d, parityBitSign (ε i) * (|x i|)|) /
          ((d : ℝ) * (2 : ℝ) ^ d) =
        1 / (2 : ℝ) ^ d * ∑ ε : Fin d → Bool, |∑ i : Fin d, parityBitSign (ε i) * (|x i|)| := by
      field_simp [ne_of_gt hd_pos, ne_of_gt h2d_pos]
    linarith
  · -- Part 2: Convexity in each coordinate reduces `u ∈ [-1, 1]^d` to a corner `s ∈ {±1}^d`!
    intro u hu
    have hstep : ∀ (j : Fin d) (v : Fin d → ℝ), |v j| ≤ 1 →
        ∃ b : Bool,
          ∑ ε : Fin d → Bool, |∑ i : Fin d, parityBitSign (ε i) * v i| ≤
          ∑ ε : Fin d → Bool, |∑ i : Fin d, parityBitSign (ε i) * Function.update v j (parityBitSign b) i| := by
      intro j v hvj
      set t : ℝ := (1 + v j) / 2
      have ht0 : 0 ≤ t := by dsimp only [t]; linarith [(abs_le.mp hvj).1]
      have ht1 : t ≤ 1 := by dsimp only [t]; linarith [(abs_le.mp hvj).2]
      have hconv : ∑ ε : Fin d → Bool, |∑ i : Fin d, parityBitSign (ε i) * v i| ≤
          t * (∑ ε : Fin d → Bool, |∑ i : Fin d, parityBitSign (ε i) * Function.update v j (parityBitSign true) i|) +
          (1 - t) * (∑ ε : Fin d → Bool, |∑ i : Fin d, parityBitSign (ε i) * Function.update v j (parityBitSign false) i|) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ε _ => ?_
        have hlin : ∑ i : Fin d, parityBitSign (ε i) * v i =
            t * (∑ i : Fin d, parityBitSign (ε i) * Function.update v j (parityBitSign true) i) +
            (1 - t) * (∑ i : Fin d, parityBitSign (ε i) * Function.update v j (parityBitSign false) i) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hij : i = j
          · subst hij; simp only [Function.update_self, parityBitSign, ↓reduceIte, Bool.false_eq_true]
            dsimp only [t]; ring
          · simp only [Function.update_of_ne hij]; ring
        rw [hlin]
        calc
          |t * (∑ i : Fin d, parityBitSign (ε i) * Function.update v j (parityBitSign true) i) +
           (1 - t) * (∑ i : Fin d, parityBitSign (ε i) * Function.update v j (parityBitSign false) i)|
              ≤ |t * (∑ i : Fin d, parityBitSign (ε i) * Function.update v j (parityBitSign true) i)| +
                |(1 - t) * (∑ i : Fin d, parityBitSign (ε i) * Function.update v j (parityBitSign false) i)| :=
                abs_add_le _ _
          _ = t * |∑ i : Fin d, parityBitSign (ε i) * Function.update v j (parityBitSign true) i| +
              (1 - t) * |∑ i : Fin d, parityBitSign (ε i) * Function.update v j (parityBitSign false) i| := by
              have h1mt : 0 ≤ 1 - t := by linarith
              rw [abs_mul t, abs_mul (1 - t), abs_of_nonneg ht0, abs_of_nonneg h1mt]
      by_cases hcmp :
          (∑ ε : Fin d → Bool, |∑ i : Fin d, parityBitSign (ε i) * Function.update v j (parityBitSign true) i|) ≤
          (∑ ε : Fin d → Bool, |∑ i : Fin d, parityBitSign (ε i) * Function.update v j (parityBitSign false) i|)
      · exact ⟨false, by nlinarith⟩
      · exact ⟨true, by nlinarith⟩
    have hcorner : ∀ r : ℕ, r ≤ d → ∀ v : Fin d → ℝ,
        (∀ i : Fin d, |v i| ≤ 1) →
        (∀ i : Fin d, i.val < d - r → v i = 1 ∨ v i = -1) →
        ∃ s : Fin d → Bool,
          ∑ ε : Fin d → Bool, |∑ i : Fin d, parityBitSign (ε i) * v i| ≤
          ∑ ε : Fin d → Bool, |∑ i : Fin d, parityBitSign (ε i) * parityBitSign (s i)| := by
      intro r
      induction r with
      | zero =>
        intro _ v _ hall
        refine ⟨fun i => decide (v i = 1), le_of_eq ?_⟩
        refine Finset.sum_congr rfl fun ε _ => congrArg abs (Finset.sum_congr rfl fun i _ => ?_)
        congr 1
        rcases hall i (by have := i.isLt; omega) with h | h <;> simp [parityBitSign, h]
      | succ r ih =>
        intro hrd v hv hprev
        let j : Fin d := ⟨d - (r + 1), by omega⟩
        rcases hstep j v (hv j) with ⟨b, hb⟩
        let v' := Function.update v j (parityBitSign b)
        have hv' : ∀ i : Fin d, |v' i| ≤ 1 := by
          intro i; dsimp only [v']
          by_cases hij : i = j
          · subst hij; rw [Function.update_self]; unfold parityBitSign; cases b <;> norm_num
          · rw [Function.update_of_ne hij]; exact hv i
        have hprev' : ∀ i : Fin d, i.val < d - r → v' i = 1 ∨ v' i = -1 := by
          intro i hi; dsimp only [v']
          by_cases hij : i = j
          · subst hij; rw [Function.update_self]; unfold parityBitSign; cases b <;> simp
          · rw [Function.update_of_ne hij]
            have hilt : i.val < d - (r + 1) := by
              have hne : i.val ≠ d - (r + 1) := fun h => hij (Fin.ext h)
              omega
            exact hprev i hilt
        rcases ih (by omega) v' hv' hprev' with ⟨s, hs⟩
        exact ⟨s, le_trans hb hs⟩
    rcases hcorner d (le_refl d) u hu (fun i hi => by omega) with ⟨s, hs⟩
    have hcorn_eq : ∑ ε : Fin d → Bool, |∑ i : Fin d, parityBitSign (ε i) * parityBitSign (s i)| =
        radAbsSum d := by
      have := hsign_inv s (fun _ => (1 : ℝ))
      simpa [radAbsSum] using this
    unfold khintchineL1
    rw [hcorn_eq] at hs
    have hmul := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ d)
    have hrhs : 1 / (2 : ℝ) ^ d * radAbsSum d = radAbsSum d / (2 : ℝ) ^ d := by ring
    linarith

/-- Number of `true` coordinates in `ε : Fin d → Bool`. -/
def countTrue {d : ℕ} (ε : Fin d → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin d => ε i = true)).card

lemma sum_parityBitSign_eq_countTrue {d : ℕ} (ε : Fin d → Bool) :
    ∑ i : Fin d, parityBitSign (ε i) = 2 * (countTrue ε : ℝ) - (d : ℝ) := by
  have hrew : ∀ i : Fin d, parityBitSign (ε i) = (if ε i = true then (2 : ℝ) else 0) - 1 := by
    intro i; unfold parityBitSign; cases ε i <;> norm_num
  simp_rw [hrew]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  unfold countTrue; ring

lemma sum_boolFun_eq_choose {d : ℕ} (f : ℕ → ℝ) :
    ∑ ε : Fin d → Bool, f (countTrue ε) =
      ∑ k ∈ Finset.range (d + 1), (Nat.choose d k : ℝ) * f k := by
  induction d generalizing f with
  | zero =>
    have huniq : ∑ ε : Fin 0 → Bool, f (countTrue ε) = f 0 := by
      have : Finset.univ = ({Fin.elim0} : Finset (Fin 0 → Bool)) := by
        ext ε; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext i; exact Fin.elim0 i
      rw [this, Finset.sum_singleton]
      simp [countTrue]
    rw [huniq]; simp
  | succ d ih =>
    have hcons : ∀ (b : Bool) (ε : Fin d → Bool),
        countTrue (Fin.cons b ε) = (if b = true then 1 else 0) + countTrue ε := by
      intro b ε
      unfold countTrue
      rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter,
        Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    have hsplit : ∑ ε : Fin (d + 1) → Bool, f (countTrue ε) =
        (∑ ε : Fin d → Bool, f (countTrue ε + 1)) + ∑ ε : Fin d → Bool, f (countTrue ε) := by
      rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (d + 1) => Bool))
          (fun p => f (countTrue (Fin.cons p.1 p.2))) (fun ε => f (countTrue ε)) (fun _ => rfl)]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      congr 1
      · refine Finset.sum_congr rfl fun ε _ => by rw [hcons true ε]; simp [add_comm]
      · refine Finset.sum_congr rfl fun ε _ => by rw [hcons false ε]; simp
    rw [hsplit, ih (fun k => f (k + 1)), ih f]
    rw [Finset.sum_range_succ' (fun k => (Nat.choose (d + 1) k : ℝ) * f k) (d + 1),
        Nat.choose_zero_right, Nat.cast_one, one_mul]
    rw [Finset.sum_range_succ' (fun k => (Nat.choose d k : ℝ) * f k) d,
        Nat.choose_zero_right, Nat.cast_one, one_mul]
    have hadd : (∑ k ∈ Finset.range (d + 1), (Nat.choose d k : ℝ) * f (k + 1)) +
        (∑ k ∈ Finset.range d, (Nat.choose d (k + 1) : ℝ) * f (k + 1)) =
        ∑ k ∈ Finset.range (d + 1), (Nat.choose (d + 1) (k + 1) : ℝ) * f (k + 1) := by
      rw [Finset.sum_range_succ (fun k => (Nat.choose d k : ℝ) * f (k + 1)) d,
          Finset.sum_range_succ (fun k => (Nat.choose (d + 1) (k + 1) : ℝ) * f (k + 1)) d]
      have hmain : (∑ k ∈ Finset.range d, (Nat.choose d k : ℝ) * f (k + 1)) +
          (∑ k ∈ Finset.range d, (Nat.choose d (k + 1) : ℝ) * f (k + 1)) =
          ∑ k ∈ Finset.range d, (Nat.choose (d + 1) (k + 1) : ℝ) * f (k + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.choose_succ_succ, Nat.cast_add]; ring
      rw [Nat.choose_self, Nat.choose_self]; linarith
    linarith

/-- **Peak B — Theorem P5-B4(3)b (Exact Binomial Closed Form for `ℓ_1^d` Khintchine & `π_1`)**:
For EVERY dimension `d ≥ 1`:
`∑_{ε ∈ {±1}^d} |∑_{i < d} ε_i| = d · C(2⌊d/2⌋, ⌊d/2⌋) · 2^{d - 2⌊d/2⌋}`,
and hence `d / K_d = 2^{2⌊d/2⌋} / C(2⌊d/2⌋, ⌊d/2⌋)`! -/
theorem l1_khintchine_binomial_exact {d : ℕ} (hd : 1 ≤ d) :
    radAbsSum d =
      (d : ℝ) * (Nat.choose (2 * (d / 2)) (d / 2) : ℝ) * (2 : ℝ) ^ (d - 2 * (d / 2)) ∧
    (d : ℝ) / khintchineL1 d =
      (2 : ℝ) ^ (2 * (d / 2)) / (Nat.choose (2 * (d / 2)) (d / 2) : ℝ) := by
  have hsum_choose : radAbsSum d =
      ∑ k ∈ Finset.range (d + 1), (Nat.choose d k : ℝ) * |2 * (k : ℝ) - (d : ℝ)| := by
    unfold radAbsSum
    simp_rw [sum_parityBitSign_eq_countTrue]
    exact sum_boolFun_eq_choose (fun k => |2 * (k : ℝ) - (d : ℝ)|)
  -- Key telescoping identity for `d = d' + 1`: `(2k - d) C(d, k) = d C(d-1, k-1) - d C(d-1, k)`
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  set m : ℕ := (d' + 1) / 2
  have hm_le : m ≤ d' := by omega
  have hm1_le : m + 1 ≤ d' + 1 := by omega
  have hident : ∀ k : ℕ, 1 ≤ k →
      (2 * (k : ℝ) - ((d' + 1 : ℕ) : ℝ)) * (Nat.choose (d' + 1) k : ℝ) =
        ((d' + 1 : ℕ) : ℝ) * ((Nat.choose d' (k - 1) : ℝ) - (Nat.choose d' k : ℝ)) := by
    have hmul_choose : ∀ a b : ℕ, (b + 1) * Nat.choose (a + 1) (b + 1) = (a + 1) * Nat.choose a b := by
      intro a
      induction a with
      | zero =>
        intro b
        cases b with
        | zero => simp
        | succ b => simp [Nat.choose_eq_zero_of_lt (show 1 < b + 2 by omega)]
      | succ a ih =>
        intro b
        cases b with
        | zero => simp
        | succ b =>
          have hstep : Nat.choose (a + 2) (b + 2) = Nat.choose (a + 1) (b + 1) + Nat.choose (a + 1) (b + 2) :=
            Nat.choose_succ_succ (a + 1) (b + 1)
          have hstep2 : Nat.choose (a + 1) (b + 1) = Nat.choose a b + Nat.choose a (b + 1) :=
            Nat.choose_succ_succ a b
          have h1 : (b + 1) * Nat.choose (a + 1) (b + 1) = (a + 1) * Nat.choose a b := ih b
          have h2 : (b + 2) * Nat.choose (a + 1) (b + 2) = (a + 1) * Nat.choose a (b + 1) := ih (b + 1)
          rw [show a + 1 + 1 = a + 2 from rfl, show b + 1 + 1 = b + 2 from rfl, hstep]
          calc
            (b + 2) * (Nat.choose (a + 1) (b + 1) + Nat.choose (a + 1) (b + 2))
                = (b + 1) * Nat.choose (a + 1) (b + 1) + Nat.choose (a + 1) (b + 1) +
                  (b + 2) * Nat.choose (a + 1) (b + 2) := by ring
            _ = (a + 1) * Nat.choose a b + (Nat.choose a b + Nat.choose a (b + 1)) +
                  (a + 1) * Nat.choose a (b + 1) := by rw [h1, h2, hstep2]
            _ = (a + 2) * (Nat.choose a b + Nat.choose a (b + 1)) := by ring
            _ = (a + 2) * Nat.choose (a + 1) (b + 1) := by rw [← hstep2]
    intro k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h1 : (k' + 1) * Nat.choose (d' + 1) (k' + 1) = (d' + 1) * Nat.choose d' k' :=
      hmul_choose d' k'
    have h2 : Nat.choose (d' + 1) (k' + 1) = Nat.choose d' k' + Nat.choose d' (k' + 1) :=
      Nat.choose_succ_succ d' k'
    have h1r : ((k' : ℝ) + 1) * (Nat.choose (d' + 1) (k' + 1) : ℝ) =
        ((d' : ℝ) + 1) * (Nat.choose d' k' : ℝ) := by
      have : ((k' + 1 : ℕ) : ℝ) * (Nat.choose (d' + 1) (k' + 1) : ℝ) =
          ((d' + 1 : ℕ) : ℝ) * (Nat.choose d' k' : ℝ) := by exact_mod_cast h1
      push_cast at this; exact this
    have h2r : (Nat.choose (d' + 1) (k' + 1) : ℝ) =
        (Nat.choose d' k' : ℝ) + (Nat.choose d' (k' + 1) : ℝ) := by exact_mod_cast h2
    simp only [Nat.add_sub_cancel]
    push_cast
    calc
      (2 * ((k' : ℝ) + 1) - ((d' : ℝ) + 1)) * (Nat.choose (d' + 1) (k' + 1) : ℝ)
          = 2 * (((k' : ℝ) + 1) * (Nat.choose (d' + 1) (k' + 1) : ℝ)) -
            ((d' : ℝ) + 1) * (Nat.choose (d' + 1) (k' + 1) : ℝ) := by ring
      _ = 2 * (((d' : ℝ) + 1) * (Nat.choose d' k' : ℝ)) -
            ((d' : ℝ) + 1) * ((Nat.choose d' k' : ℝ) + (Nat.choose d' (k' + 1) : ℝ)) := by
            rw [h1r, h2r]
      _ = ((d' : ℝ) + 1) * ((Nat.choose d' k' : ℝ) - (Nat.choose d' (k' + 1) : ℝ)) := by ring
  -- Split `range (d' + 2)` into `[0 .. m]` (`2k ≤ d'+1`) and `[m+1 .. d'+1]` (`2k > d'+1`)
  have hsplit : ∑ k ∈ Finset.range (d' + 2),
        (Nat.choose (d' + 1) k : ℝ) * |2 * (k : ℝ) - ((d' + 1 : ℕ) : ℝ)| =
      (∑ k ∈ Finset.range (m + 1),
        (Nat.choose (d' + 1) k : ℝ) * (((d' + 1 : ℕ) : ℝ) - 2 * (k : ℝ))) +
      (∑ k ∈ Finset.Ico (m + 1) (d' + 2),
        (Nat.choose (d' + 1) k : ℝ) * (2 * (k : ℝ) - ((d' + 1 : ℕ) : ℝ))) := by
    have hdecomp := (Finset.sum_range_add_sum_Ico
      (f := fun k => (Nat.choose (d' + 1) k : ℝ) * |2 * (k : ℝ) - ((d' + 1 : ℕ) : ℝ)|)
      (by omega : m + 1 ≤ d' + 2)).symm
    rw [hdecomp]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : 2 * k ≤ d' + 1 := by have := Finset.mem_range.mp hk; omega
      have hle : 2 * (k : ℝ) ≤ ((d' + 1 : ℕ) : ℝ) := by exact_mod_cast hkm
      rw [abs_of_nonpos (by linarith)]; ring
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : d' + 1 ≤ 2 * k := by have := (Finset.mem_Ico.mp hk).1; omega
      have hge : ((d' + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hkm
      rw [abs_of_nonneg (by linarith)]
  -- Telescope lower half `[0 .. m]` to `(d' + 1) * C(d', m)`
  have hlo : ∑ k ∈ Finset.range (m + 1),
      (Nat.choose (d' + 1) k : ℝ) * (((d' + 1 : ℕ) : ℝ) - 2 * (k : ℝ)) =
      ((d' + 1 : ℕ) : ℝ) * (Nat.choose d' m : ℝ) := by
    have hind : ∀ r : ℕ, ∑ k ∈ Finset.range (r + 1),
        (Nat.choose (d' + 1) k : ℝ) * (((d' + 1 : ℕ) : ℝ) - 2 * (k : ℝ)) =
        ((d' + 1 : ℕ) : ℝ) * (Nat.choose d' r : ℝ) := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, ih]
        have hi := hident (r + 1) (Nat.succ_pos r)
        simp only [Nat.add_sub_cancel] at hi
        linarith
    exact hind m
  -- Telescope upper half `[m + 1 .. d' + 1]` to `(d' + 1) * C(d', m)`
  have hhi : ∑ k ∈ Finset.Ico (m + 1) (d' + 2),
      (Nat.choose (d' + 1) k : ℝ) * (2 * (k : ℝ) - ((d' + 1 : ℕ) : ℝ)) =
      ((d' + 1 : ℕ) : ℝ) * (Nat.choose d' m : ℝ) := by
    have hshift : ∑ k ∈ Finset.Ico (m + 1) (d' + 2),
        (Nat.choose (d' + 1) k : ℝ) * (2 * (k : ℝ) - ((d' + 1 : ℕ) : ℝ)) =
        ∑ k ∈ Finset.Ico (m + 1) (d' + 2),
          (((d' + 1 : ℕ) : ℝ) * (Nat.choose d' (k - 1) : ℝ) -
           ((d' + 1 : ℕ) : ℝ) * (Nat.choose d' k : ℝ)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : 1 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
      linarith [hident k hk1]
    rw [hshift]
    have hind : ∀ r : ℕ, m + 1 ≤ r →
        ∑ k ∈ Finset.Ico (m + 1) r,
          (((d' + 1 : ℕ) : ℝ) * (Nat.choose d' (k - 1) : ℝ) -
           ((d' + 1 : ℕ) : ℝ) * (Nat.choose d' k : ℝ)) =
        ((d' + 1 : ℕ) : ℝ) * (Nat.choose d' m : ℝ) -
        ((d' + 1 : ℕ) : ℝ) * (Nat.choose d' (r - 1) : ℝ) := by
      intro r
      induction r with
      | zero => intro h; omega
      | succ r ih =>
        intro hmr
        by_cases heq : r = m
        · subst heq; simp
        · have hmr' : m + 1 ≤ r := by omega
          rw [Finset.sum_Ico_succ_top hmr', ih hmr']
          have hr1 : r - 1 + 1 = r := by omega
          simp only [Nat.add_sub_cancel]
          have : r - 1 < r := by omega
          have hsub : ((d' + 1 : ℕ) : ℝ) * (Nat.choose d' m : ℝ) -
              ((d' + 1 : ℕ) : ℝ) * (Nat.choose d' (r - 1) : ℝ) +
              (((d' + 1 : ℕ) : ℝ) * (Nat.choose d' (r - 1) : ℝ) -
               ((d' + 1 : ℕ) : ℝ) * (Nat.choose d' r : ℝ)) =
              ((d' + 1 : ℕ) : ℝ) * (Nat.choose d' m : ℝ) -
              ((d' + 1 : ℕ) : ℝ) * (Nat.choose d' r : ℝ) := by ring
          exact hsub
    have hfinal := hind (d' + 2) (by omega)
    rw [show d' + 2 - 1 = d' + 1 from rfl] at hfinal
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self d'), Nat.cast_zero, mul_zero, sub_zero] at hfinal
    exact hfinal
  -- Combine: `radAbsSum (d' + 1) = 2 * (d' + 1) * C(d', m)`
  have h2C : 2 * (Nat.choose d' m : ℝ) =
      (Nat.choose (2 * m) m : ℝ) * (2 : ℝ) ^ (d' + 1 - 2 * m) := by
    by_cases hpar : d' + 1 = 2 * m
    · have hpow : d' + 1 - 2 * m = 0 := by omega
      rw [hpow, pow_zero, mul_one]
      have hnat : 2 * Nat.choose d' m = Nat.choose (2 * m) m := by
        have hm_pos : 1 ≤ m := by omega
        obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have hd'' : d' = 2 * m' + 1 := by omega
        rw [hm', hd'']
        have hpascal : Nat.choose (2 * (m' + 1)) (m' + 1) =
            Nat.choose (2 * m' + 1) m' + Nat.choose (2 * m' + 1) (m' + 1) :=
          Nat.choose_succ_succ (2 * m' + 1) m'
        have hsymm : Nat.choose (2 * m' + 1) m' = Nat.choose (2 * m' + 1) (m' + 1) := by
          have h := Nat.choose_symm (show m' ≤ 2 * m' + 1 by omega)
          have hsub : 2 * m' + 1 - m' = m' + 1 := by omega
          rw [hsub] at h
          exact h.symm
        omega
      exact_mod_cast hnat
    · have hpow : d' + 1 - 2 * m = 1 := by omega
      have hd'_eq : d' = 2 * m := by omega
      rw [hpow, hd'_eq, pow_one]; ring
  have hrad : radAbsSum (d' + 1) =
      ((d' + 1 : ℕ) : ℝ) * (Nat.choose (2 * m) m : ℝ) * (2 : ℝ) ^ (d' + 1 - 2 * m) := by
    rw [hsum_choose, hsplit, hlo, hhi]
    calc
      ((d' + 1 : ℕ) : ℝ) * (Nat.choose d' m : ℝ) + ((d' + 1 : ℕ) : ℝ) * (Nat.choose d' m : ℝ)
          = ((d' + 1 : ℕ) : ℝ) * (2 * (Nat.choose d' m : ℝ)) := by ring
      _ = ((d' + 1 : ℕ) : ℝ) * ((Nat.choose (2 * m) m : ℝ) * (2 : ℝ) ^ (d' + 1 - 2 * m)) := by
            rw [h2C]
      _ = ((d' + 1 : ℕ) : ℝ) * (Nat.choose (2 * m) m : ℝ) * (2 : ℝ) ^ (d' + 1 - 2 * m) := by ring
  refine ⟨hrad, ?_⟩
  unfold khintchineL1
  rw [hrad]
  have hc_pos : (0 : ℝ) < (Nat.choose (2 * m) m : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m ≤ 2 * m)
  have hd_pos : (0 : ℝ) < ((d' + 1 : ℕ) : ℝ) := by positivity
  have hpow_split : (2 : ℝ) ^ (d' + 1) = (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (d' + 1 - 2 * m) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow_split]
  have h2a : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
  have h2b : (2 : ℝ) ^ (d' + 1 - 2 * m) ≠ 0 := by positivity
  field_simp [ne_of_gt hd_pos, ne_of_gt hc_pos, h2a, h2b]

end L1KhintchineExact

/-! ## Section 4: Exact `n = 3` Phase Transition on `H_5 ⊂ ℓ_1^6` (Theorem P5-B5) -/

section PhaseTransitionH5

/-- Fair 2-atom probability space on `Bool` (`P(true) = P(false) = 1/2`). -/
noncomputable def h5Prob : FiniteProbSpace Bool where
  prob _ := 1 / 2
  prob_nonneg _ := by norm_num
  prob_sum := by rw [Fintype.sum_bool]; norm_num

/-- Horizon-3 filtration on `Bool`: `F_0` trivial, `F_1 = F_2 = F_3 = 2^Bool`. -/
def h5Filtration : FiniteFiltration Bool 3 where
  rel t a b := if t.val = 0 then True else a = b
  refl t a := by by_cases ht : t.val = 0 <;> simp [ht]
  symm t a b h := by
    by_cases ht : t.val = 0
    · simp only [ht, ↓reduceIte]
    · simp only [ht, ↓reduceIte] at h ⊢; exact h.symm
  trans t a b c h1 h2 := by
    by_cases ht : t.val = 0
    · simp only [ht, ↓reduceIte]
    · simp only [ht, ↓reduceIte] at h1 h2 ⊢; exact h1.trans h2
  refines {s t} hst a b h := by
    by_cases hs : s.val = 0
    · simp only [hs, ↓reduceIte]
    · have ht : t.val ≠ 0 := by
        have : s.val ≤ t.val := hst
        omega
      simp only [hs, ht, ↓reduceIte] at h ⊢
      exact h

/-- Explicit 6-coordinate, horizon-3 integer process `Z ∈ A_3(H_5)` from Theorem P5-B5
(`true` = atom 0, `false` = atom 1). -/
def h5Proc (k : Fin 6) (t : Fin 4) (ω : Bool) : ℝ :=
  match k with
  | ⟨0, _⟩ => match t with
    | ⟨0, _⟩ => 0 | ⟨1, _⟩ => -1 | ⟨2, _⟩ => -1 | ⟨3, _⟩ => if ω then 1 else -1
  | ⟨1, _⟩ => match t with
    | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => if ω then 1 else -1
  | ⟨2, _⟩ => match t with
    | ⟨0, _⟩ => 0 | ⟨1, _⟩ => -1 | ⟨2, _⟩ => if ω then 1 else -1 | ⟨3, _⟩ => -1
  | ⟨3, _⟩ => match t with
    | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => if ω then 1 else -1 | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => match t with
    | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => if ω then -2 else 0 | ⟨3, _⟩ => if ω then -2 else 0
  | ⟨5, _⟩ => match t with
    | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => if ω then 0 else 2 | ⟨3, _⟩ => if ω then 0 else 2

/-- Explicit `±1` dual sign certificate `U_{k, t}(ω)` from Theorem P5-B5. -/
def h5Sign (k : Fin 6) (t : Fin 4) (ω : Bool) : ℝ :=
  match k with
  | ⟨0, _⟩ => match t with
    | ⟨0, _⟩ => 1 | ⟨1, _⟩ => -1 | ⟨2, _⟩ => -1 | ⟨3, _⟩ => if ω then 1 else -1
  | ⟨1, _⟩ => match t with
    | ⟨0, _⟩ => -1 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => if ω then 1 else -1
  | ⟨2, _⟩ => match t with
    | ⟨0, _⟩ => 1 | ⟨1, _⟩ => -1 | ⟨2, _⟩ => if ω then 1 else -1 | ⟨3, _⟩ => -1
  | ⟨3, _⟩ => match t with
    | ⟨0, _⟩ => -1 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => if ω then 1 else -1 | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => match t with
    | ⟨0, _⟩ => 1 | ⟨1, _⟩ => if ω then 1 else -1 | ⟨2, _⟩ => -1 | ⟨3, _⟩ => -1
  | ⟨5, _⟩ => match t with
    | ⟨0, _⟩ => -1 | ⟨1, _⟩ => if ω then 1 else -1 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 1

/-- Deterministic stopping-time weights `p = (2/5, 1/5, 1/5, 1/5)` on `Fin 4`. -/
noncomputable def h5Weight (t : Fin 4) : ℝ := if t.val = 0 then 2 / 5 else 1 / 5

lemma h5Filtration_condExp_pos (t : Fin 4) (ht : t.val ≠ 0) (g : Bool → ℝ) (ω : Bool) :
    condExp h5Prob h5Filtration t g ω = g ω := by
  have hatom : h5Filtration.atom t ω = {ω} := by
    ext b; rw [FiniteFiltration.mem_atom]
    simp only [h5Filtration, ht, ↓reduceIte, Finset.mem_singleton]
    exact eq_comm
  unfold condExp atomProb
  rw [hatom, Finset.sum_singleton, Finset.sum_singleton]
  have hp : h5Prob.prob ω ≠ 0 := by simp [h5Prob]
  field_simp [hp]

lemma h5Filtration_condExp_zero (g : Bool → ℝ) (ω : Bool) :
    condExp h5Prob h5Filtration 0 g ω = (1 / 2 : ℝ) * g true + (1 / 2 : ℝ) * g false := by
  have hatom : h5Filtration.atom 0 ω = Finset.univ := by
    ext b; rw [FiniteFiltration.mem_atom]; simp [h5Filtration]
  unfold condExp atomProb
  rw [hatom, h5Prob.prob_sum, div_one, Fintype.sum_bool]
  simp [h5Prob]

/-- **Peak B — Theorem P5-B5(1)&(2) (Exact `n = 3` Phase Transition on `H_5 ⊂ ℓ_1^6`)**:
On the 2-atom, horizon-3 filtered space `(h5Prob, h5Filtration)`, the explicit integer process
`Z := h5Proc` satisfies:
1. `Z` is adapted and zero-sum (`∀ t ω, ∑ k : Fin 6, Z k t ω = 0`, so `Z ∈ A_3(H_5)`);
2. Every coordinate has exact oscillation `Osc(Z^{(k)}) = 1` (`∀ k : Fin 6`), hence the
   coordinatewise Snell-midpoint martingale `M_amb ∈ M_3(ℓ_1^6)` satisfies
   `∀ T : StoppingTime h5Filtration, E[‖Z_T - M_{amb, T}‖_1] ≤ 3`;
3. Yet EVERY `H_5`-valued martingale `M ∈ M_3(H_5)` (`∀ t ω, ∑ k : Fin 6, M k t ω = 0`)
   satisfies `16 / 5 ≤ ∑ t : Fin 4, h5Weight t * E[‖Z_t - M_t‖_1]` (strictly exceeding `3`,
   establishing `κ_3(H_5 ↪ ℓ_1^6) ≥ 16/15 > 1 = κ_2`)! -/
theorem phase_transition_n3_H5_subspace :
    let P := h5Prob
    let F := h5Filtration
    let Z := h5Proc
    (∀ k : Fin 6, F.IsAdapted (Z k)) ∧
    (∀ (t : Fin 4) (ω : Bool), ∑ k : Fin 6, Z k t ω = 0) ∧
    (∀ k : Fin 6, procOsc P F (Z k) = 1) ∧
    (∃ M_amb : Fin 6 → Fin 4 → Bool → ℝ,
      (∀ k : Fin 6, IsMartingale P F (M_amb k)) ∧
      (∀ T : StoppingTime F,
        P.expect (fun ω => ∑ k : Fin 6, |Z k (T.val ω) ω - M_amb k (T.val ω) ω|) ≤ 3)) ∧
    (∀ M : Fin 6 → Fin 4 → Bool → ℝ,
      (∀ k : Fin 6, IsMartingale P F (M k)) →
      (∀ t ω, ∑ k : Fin 6, M k t ω = 0) →
      (16 / 5 : ℝ) ≤ ∑ t : Fin 4, h5Weight t *
        P.expect (fun ω => ∑ k : Fin 6, |Z k t ω - M k t ω|)) := by
  intro P F Z
  have hadapt : ∀ k : Fin 6, F.IsAdapted (Z k) := by
    intro k t a b hrel
    by_cases ht : t.val = 0
    · have ht0 : t = 0 := Fin.ext ht
      subst ht0; fin_cases k <;> rfl
    · simp only [F, h5Filtration, ht, ↓reduceIte] at hrel
      rw [hrel]
  have hzerosum : ∀ (t : Fin 4) (ω : Bool), ∑ k : Fin 6, Z k t ω = 0 := by
    intro t ω
    rw [Fin.sum_univ_six]
    fin_cases t <;> cases ω <;> norm_num [Z, h5Proc]
  -- Helper: on `h5Filtration`, for any process `Y` with `Y 0 _ = 0`, `snell P F Y 0` is
  -- `max 0 ((1/2) max(Y_1(T), Y_2(T), Y_3(T)) + (1/2) max(Y_1(F), Y_2(F), Y_3(F)))`!
  have hsnell_eval : ∀ (Y : Fin 4 → Bool → ℝ), (∀ b, Y 0 b = 0) →
      P.expect (snell P F Y 0) =
        max 0 ((1 / 2 : ℝ) * max (Y 1 true) (max (Y 2 true) (Y 3 true)) +
               (1 / 2 : ℝ) * max (Y 1 false) (max (Y 2 false) (Y 3 false))) := by
    intro Y hY0
    have hS2 : ∀ b, snell P F Y 2 b = max (Y 2 b) (Y 3 b) := by
      intro b
      rw [show (2 : Fin 4) = (2 : Fin 3).castSucc from rfl, snell_castSucc,
        show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl,
        h5Filtration_condExp_pos 2 (by decide),
        show (2 : Fin 3).succ = Fin.last 3 from rfl, snell_last]
      rfl
    have hS1 : ∀ b, snell P F Y 1 b = max (Y 1 b) (max (Y 2 b) (Y 3 b)) := by
      intro b
      rw [show (1 : Fin 4) = (1 : Fin 3).castSucc from rfl, snell_castSucc,
        show (1 : Fin 3).castSucc = (1 : Fin 4) from rfl,
        h5Filtration_condExp_pos 1 (by decide),
        show (1 : Fin 3).succ = 2 from rfl, hS2]
    have hS0 : ∀ b, snell P F Y 0 b =
        max 0 ((1 / 2 : ℝ) * max (Y 1 true) (max (Y 2 true) (Y 3 true)) +
               (1 / 2 : ℝ) * max (Y 1 false) (max (Y 2 false) (Y 3 false))) := by
      intro b
      rw [show (0 : Fin 4) = (0 : Fin 3).castSucc from rfl, snell_castSucc,
        show (0 : Fin 3).castSucc = (0 : Fin 4) from rfl,
        show (0 : Fin 3).succ = 1 from rfl, h5Filtration_condExp_zero, hY0 b, hS1 true, hS1 false]
    rw [show snell P F Y 0 = fun _ => _ from funext hS0, P.expect_const]
  have hosc : ∀ k : Fin 6, procOsc P F (Z k) = 1 := by
    intro k
    have hZ0 : ∀ b, Z k 0 b = 0 := fun _ => by fin_cases k <;> rfl
    unfold procOsc lowerSnell
    have hneg_e : P.expect (fun ω => -snell P F (fun t b => -Z k t b) 0 ω) =
        -P.expect (snell P F (fun t b => -Z k t b) 0) := P.expect_neg _
    rw [hneg_e, hsnell_eval (Z k) hZ0,
        hsnell_eval (fun t b => -Z k t b) (fun b => by rw [hZ0 b, neg_zero])]
    fin_cases k <;> norm_num [Z, h5Proc]
  -- Ambient `ℓ_1^6` upper bound `≤ 3` via coordinatewise Snell-midpoint martingales
  have hamb : ∃ M_amb : Fin 6 → Fin 4 → Bool → ℝ,
      (∀ k : Fin 6, IsMartingale P F (M_amb k)) ∧
      (∀ T : StoppingTime F,
        P.expect (fun ω => ∑ k : Fin 6, |Z k (T.val ω) ω - M_amb k (T.val ω) ω|) ≤ 3) := by
    refine ⟨fun k => snellMidpointMartingale P F (Z k),
      fun k => snellMidpointMartingale_isMartingale P F (hadapt k), fun T => ?_⟩
    rw [P.expect_sum Finset.univ _]
    calc
      ∑ k : Fin 6, P.expect (fun ω => |Z k (T.val ω) ω - snellMidpointMartingale P F (Z k) (T.val ω) ω|)
          ≤ ∑ k : Fin 6, (1 / 2 : ℝ) * procOsc P F (Z k) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hup := snell_midpoint_martingale_upper P F (hadapt k) T
            unfold StoppingTime.stoppedValue at hup
            unfold procOsc; linarith
      _ = ∑ _k : Fin 6, (1 / 2 : ℝ) := by
            refine Finset.sum_congr rfl fun k _ => by rw [hosc k, mul_one]
      _ = 3 := by norm_num
  -- Lower bound `≥ 16/5` for EVERY `H_5`-valued martingale `M` via the explicit `±1` certificate `h5Sign`!
  have hlb : ∀ M : Fin 6 → Fin 4 → Bool → ℝ,
      (∀ k : Fin 6, IsMartingale P F (M k)) →
      (∀ t ω, ∑ k : Fin 6, M k t ω = 0) →
      (16 / 5 : ℝ) ≤ ∑ t : Fin 4, h5Weight t *
        P.expect (fun ω => ∑ k : Fin 6, |Z k t ω - M k t ω|) := by
    intro M hM hM_zero
    -- On `h5Filtration`, any martingale `M k` has `M k 1 ω = M k 2 ω = M k 3 ω` and `M k 0 ω = (M k 1 T + M k 1 F)/2`
    have hM_struct : ∀ (k : Fin 6) (ω : Bool),
        M k 2 ω = M k 1 ω ∧ M k 3 ω = M k 1 ω ∧
        M k 0 ω = (1 / 2 : ℝ) * M k 1 true + (1 / 2 : ℝ) * M k 1 false := by
      intro k ω
      have hcond := (isMartingale_iff_condExp P F (M k)).mp (hM k)
      have hp : P.prob ω ≠ 0 := by simp [P, h5Prob]
      have h12 : M k 2 ω = M k 1 ω := by
        have h := hcond.2 (1 : Fin 3) ω hp
        change condExp P F 1 (M k 2) ω = M k 1 ω at h
        rwa [h5Filtration_condExp_pos 1 (by decide)] at h
      have h23 : M k 3 ω = M k 2 ω := by
        have h := hcond.2 (2 : Fin 3) ω hp
        change condExp P F 2 (M k 3) ω = M k 2 ω at h
        rwa [h5Filtration_condExp_pos 2 (by decide)] at h
      have h01 : M k 0 ω = (1 / 2 : ℝ) * M k 1 true + (1 / 2 : ℝ) * M k 1 false := by
        have h := hcond.2 (0 : Fin 3) ω hp
        change condExp P F 0 (M k 1) ω = M k 0 ω at h
        rw [h5Filtration_condExp_zero] at h
        exact h.symm
      exact ⟨h12, by rw [h23, h12], h01⟩
    -- Key row cancellation: for every `k : Fin 6`, `∑_t h5Weight t * E[h5Sign k t * M k t] = (1/10) (M k 1 T - M k 1 F)`!
    have hM_cancel : ∀ k : Fin 6,
        ∑ t : Fin 4, h5Weight t * P.expect (fun ω => h5Sign k t ω * M k t ω) =
          (1 / 10 : ℝ) * (M k 1 true - M k 1 false) := by
      intro k
      rw [Fin.sum_univ_four]
      unfold FiniteProbSpace.expect
      simp_rw [Fintype.sum_bool]
      have ⟨h2T, h3T, h0T⟩ := hM_struct k true
      have ⟨h2F, h3F, h0F⟩ := hM_struct k false
      rw [h2T, h3T, h0T, h2F, h3F, h0F]
      fin_cases k <;> norm_num [h5Weight, h5Sign, P, h5Prob] <;> ring
    have hM_total : ∑ k : Fin 6, ∑ t : Fin 4, h5Weight t * P.expect (fun ω => h5Sign k t ω * M k t ω) = 0 := by
      simp_rw [hM_cancel]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hM_zero 1 true, hM_zero 1 false]
      ring
    -- Exact evaluation of `∑_k ∑_t h5Weight t * E[h5Sign k t * Z k t] = 16 / 5` (row-by-row for speed!)
    have hZ_row : ∀ k : Fin 6,
        ∑ t : Fin 4, h5Weight t * P.expect (fun ω => h5Sign k t ω * Z k t ω) =
          if k.val < 4 then 3 / 5 else 2 / 5 := by
      intro k
      rw [Fin.sum_univ_four]
      unfold FiniteProbSpace.expect
      simp_rw [Fintype.sum_bool]
      fin_cases k <;> norm_num [h5Weight, h5Sign, Z, h5Proc, P, h5Prob]
    have hZ_eval : ∑ k : Fin 6, ∑ t : Fin 4, h5Weight t * P.expect (fun ω => h5Sign k t ω * Z k t ω) = 16 / 5 := by
      simp_rw [hZ_row]
      rw [Fin.sum_univ_six]; norm_num
    -- Pointwise `h5Sign k t ω * (Z k t ω - M k t ω) ≤ |Z k t ω - M k t ω|` since `|h5Sign| = 1`
    have hsign_bdd : ∀ (k : Fin 6) (t : Fin 4) (ω : Bool),
        h5Sign k t ω * (Z k t ω - M k t ω) ≤ |Z k t ω - M k t ω| := by
      intro k t ω
      have habs1 : |h5Sign k t ω| = 1 := by
        fin_cases k <;> fin_cases t <;> cases ω <;> norm_num [h5Sign]
      have h1 := le_abs_self (h5Sign k t ω * (Z k t ω - M k t ω))
      rw [abs_mul, habs1, one_mul] at h1
      exact h1
    have hw_nn : ∀ t : Fin 4, 0 ≤ h5Weight t := fun t => by unfold h5Weight; split_ifs <;> norm_num
    calc
      (16 / 5 : ℝ)
          = (∑ k : Fin 6, ∑ t : Fin 4, h5Weight t * P.expect (fun ω => h5Sign k t ω * Z k t ω)) -
            (∑ k : Fin 6, ∑ t : Fin 4, h5Weight t * P.expect (fun ω => h5Sign k t ω * M k t ω)) := by
              rw [hZ_eval, hM_total, sub_zero]
      _ = ∑ t : Fin 4, h5Weight t *
            P.expect (fun ω => ∑ k : Fin 6, h5Sign k t ω * (Z k t ω - M k t ω)) := by
              rw [← Finset.sum_sub_distrib]
              trans ∑ k : Fin 6, ∑ t : Fin 4, h5Weight t *
                  P.expect (fun ω => h5Sign k t ω * (Z k t ω - M k t ω))
              · refine Finset.sum_congr rfl fun k _ => ?_
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [← mul_sub, ← P.expect_sub]
                congr 2; funext ω; ring
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [← Finset.mul_sum, ← P.expect_sum Finset.univ _]
      _ ≤ ∑ t : Fin 4, h5Weight t * P.expect (fun ω => ∑ k : Fin 6, |Z k t ω - M k t ω|) :=
            Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
              (P.expect_mono fun ω => Finset.sum_le_sum fun k _ => hsign_bdd k t ω) (hw_nn t)
  exact ⟨hadapt, hzerosum, hosc, hamb, hlb⟩

/-- **Peak B — Theorem P5-B5(3) (Impossibility of a `1/2`-Optimal Linear Martingale Operator at `n = 3`)**:
For EVERY linear operator `L : (Fin 4 → Bool → ℝ) → (Fin 4 → Bool → ℝ)` mapping adapted processes
on `(h5Prob, h5Filtration)` to martingales, there exists a coordinate `k : Fin 6` (with `Osc(Z^{(k)}) = 1`)
suffering weighted `L^1` error `≥ 8/15 > 1/2`! -/
theorem phase_transition_n3_no_linear_half
    (L : (Fin 4 → Bool → ℝ) → (Fin 4 → Bool → ℝ))
    (hL_add : ∀ f g, L (fun t ω => f t ω + g t ω) = fun t ω => L f t ω + L g t ω)
    (hL_zero : L (fun _ _ => 0) = fun _ _ => 0)
    (hL_mart : ∀ f, h5Filtration.IsAdapted f → IsMartingale h5Prob h5Filtration (L f)) :
    ∃ k : Fin 6,
      procOsc h5Prob h5Filtration (h5Proc k) = 1 ∧
      (8 / 15 : ℝ) ≤ ∑ t : Fin 4, h5Weight t *
        h5Prob.expect (fun ω => |h5Proc k t ω - L (h5Proc k) t ω|) := by
  have ⟨hadapt, hzerosum, hosc, _, hlb⟩ := phase_transition_n3_H5_subspace
  -- Linearity of `L` preserves finite sums
  have hL_sum : ∀ (s : Finset (Fin 6)) (f : Fin 6 → Fin 4 → Bool → ℝ) (t : Fin 4) (ω : Bool),
      L (fun r b => ∑ k ∈ s, f k r b) t ω = ∑ k ∈ s, L (f k) t ω := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro f t ω; simp [hL_zero]
    | insert a s ha ih =>
      intro f t ω
      have hrew : (fun r b => ∑ k ∈ insert a s, f k r b) =
          fun r b => f a r b + ∑ k ∈ s, f k r b := funext fun r => funext fun b => Finset.sum_insert ha
      rw [hrew, hL_add]
      dsimp only
      rw [ih, Finset.sum_insert ha]
  have hM_zero : ∀ t ω, ∑ k : Fin 6, L (h5Proc k) t ω = 0 := by
    intro t ω
    rw [← hL_sum Finset.univ h5Proc t ω]
    have hz : (fun r b => ∑ k : Fin 6, h5Proc k r b) = fun _ _ => (0 : ℝ) :=
      funext fun r => funext fun b => hzerosum r b
    rw [hz, hL_zero]
  have htotal := hlb (fun k => L (h5Proc k)) (fun k => hL_mart _ (hadapt k)) hM_zero
  -- Swap sums: `16/5 ≤ ∑_{k : Fin 6} err(k)` -> some `k` has `err(k) ≥ (16/5)/6 = 8/15`!
  have hswap : ∑ t : Fin 4, h5Weight t *
        h5Prob.expect (fun ω => ∑ k : Fin 6, |h5Proc k t ω - L (h5Proc k) t ω|) =
      ∑ k : Fin 6, ∑ t : Fin 4, h5Weight t *
        h5Prob.expect (fun ω => |h5Proc k t ω - L (h5Proc k) t ω|) := by
    trans ∑ t : Fin 4, ∑ k : Fin 6, h5Weight t *
        h5Prob.expect (fun ω => |h5Proc k t ω - L (h5Proc k) t ω|)
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [h5Prob.expect_sum Finset.univ _, Finset.mul_sum]
    · exact Finset.sum_comm
  rw [hswap] at htotal
  by_contra hno
  push Not at hno
  have hlt : ∑ k : Fin 6, ∑ t : Fin 4, h5Weight t *
        h5Prob.expect (fun ω => |h5Proc k t ω - L (h5Proc k) t ω|) <
      ∑ _k : Fin 6, (8 / 15 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ 0⟩ fun k _ => hno k (hosc k)
  have hsum8 : (∑ _k : Fin 6, (8 / 15 : ℝ)) = 16 / 5 := by norm_num
  linarith

end PhaseTransitionH5

/-! ## Section 5: Multi-Asset Pathwise Distance Law (Theorem P5-B6) -/

section MultiAssetPathwiseLaw

/-- **Peak B — Theorem P5-B6 (Exact `n = 1` Pointwise Law, Tensor-Product Lower Bound & `ℓ_∞^d` Upper Bound)**:
1. **(Exact `n = 1` Pointwise Law)**: For ANY `FinNorm d`, ANY horizon-1 adapted `X`, and
   ANY discrete Pietsch domination `(μ, u, C)` (`C ≥ 0`), the explicit martingale
   `M_0 := (X_0 + E[X_1 | F_0]) / 2`, `M_1 := X_1 - (E[X_1 | F_0] - X_0) / 2` satisfies
   `‖X_0 - M_0‖_E = ‖X_1 - M_1‖_E = (1/2) ‖E[X_1 | F_0] - X_0‖_E` pointwise and
   `E[max(‖X_0 - M_0‖_E, ‖X_1 - M_1‖_E)] ≤ (C / 2) E_μ[Osc(⟨u, X⟩)]`;
2. **(Universal Tensor-Product Pathwise Lower Bound)**: For ANY `FinNorm d`, ANY finitely
   supported random vector `(P_V, V)` on `ι` with norming functionals `u_norm`
   (`IsDualBound E (u_norm j) 1`, `⟨u_norm j, V j⟩ = ‖V j‖_E`), and ANY 1D process `(P_Y, F_Y, Y)`
   whose 1D pathwise martingale distance is `≥ c_Y`, the product process `X_t(j, ω) := Y_t(ω) V(j)`
   satisfies `E[max_t ‖X_t - M_t‖_E] ≥ E[‖V‖_E] · c_Y` for EVERY `d`-asset martingale `M`;
3. **(Coordinatewise `ℓ_∞^d` Pathwise Upper Bound)**: For EVERY `d ≥ 1` and horizon `n`,
   if each coordinate `i : Fin d` admits a 1D martingale `M i` with `E[max_t |X i t - M i t|] ≤ α · Osc(X i)`,
   then `E[max_t max_i |X i t - M i t|] ≤ d · α · max_i Osc(X i)`! -/
theorem banach_pathwise_n1_and_tensor_lower :
    -- Part 1: Exact `n = 1` pointwise law
    (∀ {Ω ι : Type} [Fintype Ω] [Fintype ι] {d : ℕ}
      (E : FinNorm d) (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω 1)
      (μ : FiniteProbSpace ι) (u : ι → Fin d → ℝ) {C : ℝ}, 0 ≤ C →
      IsPietschDom E μ u C →
      ∀ (X : Fin 2 → Ω → (Fin d → ℝ)),
      (∀ i : Fin d, F.IsAdapted (fun t ω => X t ω i)) →
      ∃ M : Fin 2 → Ω → (Fin d → ℝ),
        (∀ i : Fin d, IsMartingale P F (fun t ω => M t ω i)) ∧
        P.expect (fun ω => max (E.norm (fun i => X 0 ω i - M 0 ω i))
                               (E.norm (fun i => X 1 ω i - M 1 ω i))) ≤
          (C / 2) * μ.expect (fun j => procOsc P F (fun t ω => vecDot (u j) (X t ω)))) ∧
    -- Part 2: Universal tensor-product pathwise lower bound
    (∀ {Ω ι : Type} [Fintype Ω] [Fintype ι] {n d : ℕ}
      (E : FinNorm d) (P_V : FiniteProbSpace ι) (V u_norm : ι → Fin d → ℝ),
      (∀ j, IsDualBound E (u_norm j) 1) →
      (∀ j, vecDot (u_norm j) (V j) = E.norm (V j)) →
      ∀ (P_Y : FiniteProbSpace Ω) (F_Y : FiniteFiltration Ω n)
        (Y : Fin (n + 1) → Ω → ℝ) (c_Y : ℝ),
      (∀ M1 : Fin (n + 1) → Ω → ℝ, IsMartingale P_Y F_Y M1 →
        c_Y ≤ P_Y.expect (fun ω => Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun t => |Y t ω - M1 t ω|))) →
      let P_prod : FiniteProbSpace (ι × Ω) := {
        prob := fun p => P_V.prob p.1 * P_Y.prob p.2
        prob_nonneg := fun p => mul_nonneg (P_V.prob_nonneg p.1) (P_Y.prob_nonneg p.2)
        prob_sum := by
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, P_Y.prob_sum, mul_one, P_V.prob_sum]
      }
      let F_prod : FiniteFiltration (ι × Ω) n := {
        rel := fun t p₁ p₂ => p₁.1 = p₂.1 ∧ F_Y.rel t p₁.2 p₂.2
        refl := fun t p => ⟨rfl, F_Y.refl t p.2⟩
        symm := fun t _ _ h => ⟨h.1.symm, F_Y.symm t h.2⟩
        trans := fun t _ _ _ h1 h2 => ⟨h1.1.trans h2.1, F_Y.trans t h1.2 h2.2⟩
        refines := fun hst _ _ h => ⟨h.1, F_Y.refines hst h.2⟩
      }
      ∀ (M : Fin (n + 1) → (ι × Ω) → (Fin d → ℝ)),
      (∀ i : Fin d, IsMartingale P_prod F_prod (fun t p => M t p i)) →
      P_V.expect (fun j => E.norm (V j)) * c_Y ≤
        P_prod.expect (fun p => Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩
          (fun t => E.norm (fun i => Y t p.2 * V p.1 i - M t p i)))) ∧
    -- Part 3: Coordinatewise `ℓ_∞^d` pathwise upper bound
    (∀ {Ω : Type} [Fintype Ω] {n d : ℕ} (hd : 1 ≤ d)
      (P : FiniteProbSpace Ω) (F : FiniteFiltration Ω n)
      (X M : Fin d → Fin (n + 1) → Ω → ℝ) {α : ℝ}, 0 ≤ α →
      (∀ i : Fin d, P.expect (fun ω => Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun t => |X i t ω - M i t ω|)) ≤
        α * procOsc P F (X i)) →
      let hne_d : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      let hne_t : (Finset.univ : Finset (Fin (n + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
      P.expect (fun ω => Finset.univ.sup' hne_t (fun t => Finset.univ.sup' hne_d (fun i => |X i t ω - M i t ω|))) ≤
        (d : ℝ) * α * Finset.univ.sup' hne_d (fun i => procOsc P F (X i))) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Exact `n = 1` pointwise law
    intro Ω ι _ _ d E P F μ u C hC hPietsch X hX_adapt
    let Z : Ω → (Fin d → ℝ) := fun ω i => condExp P F 0 (fun ω' => X 1 ω' i) ω - X 0 ω i
    let M : Fin 2 → Ω → (Fin d → ℝ) := fun t ω i =>
      if t = 0 then X 0 ω i + Z ω i / 2 else X 1 ω i - Z ω i / 2
    have hZ_meas : ∀ i : Fin d, F.IsMeasurable 0 (fun ω => Z ω i) := by
      intro i ω₁ ω₂ hrel
      dsimp only [Z]
      have h1 := condExp_measurable P F 0 (fun ω' => X 1 ω' i) ω₁ ω₂ hrel
      have h2 := hX_adapt i 0 ω₁ ω₂ hrel
      dsimp only at h1 h2
      rw [h1, h2]
    have hM_mart : ∀ i : Fin d, IsMartingale P F (fun t ω => M t ω i) := by
      intro i
      rw [isMartingale_iff_condExp]
      refine ⟨?_, ?_⟩
      · intro t ω₁ ω₂ hrel
        fin_cases t
        · change X 0 ω₁ i + Z ω₁ i / 2 = X 0 ω₂ i + Z ω₂ i / 2
          have h1 := hX_adapt i 0 ω₁ ω₂ hrel
          have h2 := hZ_meas i ω₁ ω₂ hrel
          dsimp only at h1 h2; rw [h1, h2]
        · change X 1 ω₁ i - Z ω₁ i / 2 = X 1 ω₂ i - Z ω₂ i / 2
          have h1 := hX_adapt i 1 ω₁ ω₂ hrel
          have h2 := hZ_meas i ω₁ ω₂ (F.refines (show (0 : Fin 2) ≤ 1 by decide) hrel)
          dsimp only at h1 h2; rw [h1, h2]
      · intro t ω hω
        fin_cases t
        change condExp P F 0 (fun ω' => X 1 ω' i - Z ω' i / 2) ω = X 0 ω i + Z ω i / 2
        have hce_sub : condExp P F 0 (fun ω' => X 1 ω' i - Z ω' i / 2) ω =
            condExp P F 0 (fun ω' => X 1 ω' i) ω - condExp P F 0 (fun ω' => Z ω' i / 2) ω := by
          unfold condExp
          simp_rw [mul_sub, Finset.sum_sub_distrib, sub_div]
        have hce_Z : condExp P F 0 (fun ω' => Z ω' i / 2) ω = Z ω i / 2 := by
          have hatom_pos : atomProb P F 0 ω ≠ 0 := by
            have hmem : ω ∈ F.atom 0 ω := (F.mem_atom).mpr (F.refl 0 ω)
            have hle : P.prob ω ≤ atomProb P F 0 ω :=
              Finset.single_le_sum (fun ω' _ => P.prob_nonneg ω') hmem
            have hpos : 0 < P.prob ω := lt_of_le_of_ne (P.prob_nonneg ω) (Ne.symm hω)
            linarith
          unfold condExp atomProb
          have hconst : ∑ ω' ∈ F.atom 0 ω, P.prob ω' * (Z ω' i / 2) =
              (∑ ω' ∈ F.atom 0 ω, P.prob ω') * (Z ω i / 2) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ω' hω' => ?_
            have hrel := (F.mem_atom).mp hω'
            have hZeq := hZ_meas i ω ω' hrel; dsimp only at hZeq
            rw [hZeq]
          rw [hconst]
          exact mul_div_cancel_left₀ _ hatom_pos
        rw [hce_sub, hce_Z]; dsimp only [Z]; ring
    refine ⟨M, hM_mart, ?_⟩
    have hpt_eq : ∀ ω, max (E.norm (fun i => X 0 ω i - M 0 ω i))
                           (E.norm (fun i => X 1 ω i - M 1 ω i)) =
        (1 / 2 : ℝ) * E.norm (Z ω) := by
      intro ω
      have h0 : E.norm (fun i => X 0 ω i - M 0 ω i) = (1 / 2 : ℝ) * E.norm (Z ω) := by
        have hrew : (fun i => X 0 ω i - M 0 ω i) = fun i => (-1 / 2 : ℝ) * Z ω i := by
          funext i; dsimp only [M]; simp only [↓reduceIte]; ring
        rw [hrew, E.norm_smul]; norm_num
      have h1 : E.norm (fun i => X 1 ω i - M 1 ω i) = (1 / 2 : ℝ) * E.norm (Z ω) := by
        have hrew : (fun i => X 1 ω i - M 1 ω i) = fun i => (1 / 2 : ℝ) * Z ω i := by
          funext i; dsimp only [M]; simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; ring
        rw [hrew, E.norm_smul]; norm_num
      rw [h0, h1, max_self]
    simp_rw [hpt_eq]
    rw [P.expect_const_mul]
    -- Apply Pietsch domination to `E[‖Z‖_E]` and bound `E[|⟨u j, Z⟩|] ≤ Osc(⟨u j, X⟩)` via `T_±`!
    have hpietsch : P.expect (fun ω => E.norm (Z ω)) ≤
        C * μ.expect (fun j => P.expect (fun ω => |vecDot (u j) (Z ω)|)) := by
      calc
        P.expect (fun ω => E.norm (Z ω))
            ≤ P.expect (fun ω => C * μ.expect (fun j => |vecDot (u j) (Z ω)|)) :=
              P.expect_mono fun ω => hPietsch.2 (Z ω)
        _ = C * μ.expect (fun j => P.expect (fun ω => |vecDot (u j) (Z ω)|)) := by
              rw [P.expect_const_mul]
              congr 1
              unfold FiniteProbSpace.expect
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              refine Finset.sum_congr rfl fun ω _ => by ring
    have hosc_dir : ∀ j : ι, P.expect (fun ω => |vecDot (u j) (Z ω)|) ≤
        procOsc P F (fun t ω => vecDot (u j) (X t ω)) := by
      intro j
      let Y : Fin 2 → Ω → ℝ := fun t ω => vecDot (u j) (X t ω)
      have hY_adapt : F.IsAdapted Y := by
        intro t ω₁ ω₂ hrel; dsimp only [Y]; unfold vecDot
        refine Finset.sum_congr rfl fun i _ => by
          have := hX_adapt i t ω₁ ω₂ hrel; dsimp only at this; rw [this]
      have hZj_meas : F.IsMeasurable 0 (fun ω => vecDot (u j) (Z ω)) := by
        intro ω₁ ω₂ hrel; dsimp only; unfold vecDot
        refine Finset.sum_congr rfl fun i _ => by
          have := hZ_meas i ω₁ ω₂ hrel; dsimp only at this; rw [this]
      let Tpos : StoppingTime F := {
        val := fun ω => if 0 ≤ vecDot (u j) (Z ω) then 1 else 0
        measurable_le := fun t ω₁ ω₂ hrel => by
          have h0 := hZj_meas ω₁ ω₂ (F.refines (Fin.zero_le t) hrel)
          dsimp only at h0
          simp only [h0]
      }
      let Tneg : StoppingTime F := {
        val := fun ω => if 0 ≤ vecDot (u j) (Z ω) then 0 else 1
        measurable_le := fun t ω₁ ω₂ hrel => by
          have h0 := hZj_meas ω₁ ω₂ (F.refines (Fin.zero_le t) hrel)
          dsimp only at h0
          simp only [h0]
      }
      have hdiff_eq : P.expect (Tpos.stoppedValue Y) - P.expect (Tneg.stoppedValue Y) =
          P.expect (fun ω => |vecDot (u j) (Z ω)|) := by
        -- `Y_{Tpos} - Y_{Tneg} = (if 0 ≤ ⟨u, Z⟩ then 1 else -1) * (Y_1 - Y_0)`!
        let s : Ω → ℝ := fun ω => if 0 ≤ vecDot (u j) (Z ω) then 1 else -1
        have hs_meas : F.IsMeasurable 0 s := by
          intro ω₁ ω₂ hrel; dsimp only [s]
          have h0 := hZj_meas ω₁ ω₂ hrel; dsimp only at h0; rw [h0]
        have hpt : ∀ ω, Tpos.stoppedValue Y ω - Tneg.stoppedValue Y ω =
            s ω * (Y 1 ω - Y 0 ω) := by
          intro ω; unfold StoppingTime.stoppedValue; dsimp only [Tpos, Tneg, s]
          split_ifs <;> ring
        rw [← P.expect_sub]
        simp_rw [hpt]
        have hce : P.expect (fun ω => s ω * (Y 1 ω - Y 0 ω)) =
            P.expect (fun ω => s ω * vecDot (u j) (Z ω)) := by
          have h1 : P.expect (fun ω => s ω * Y 1 ω) =
              P.expect (fun ω => s ω * condExp P F 0 (Y 1) ω) :=
            (expect_mul_condExp P F hs_meas (Y 1)).symm
          have hce_lin : ∀ ω, condExp P F 0 (Y 1) ω - Y 0 ω = vecDot (u j) (Z ω) := by
            intro ω
            dsimp only [Y, Z]; unfold vecDot condExp
            have hsum_num : ∑ ω' ∈ F.atom 0 ω, P.prob ω' * (∑ i : Fin d, u j i * X 1 ω' i) =
                ∑ i : Fin d, u j i * (∑ ω' ∈ F.atom 0 ω, P.prob ω' * X 1 ω' i) := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              refine Finset.sum_congr rfl fun ω' _ => by ring
            rw [hsum_num, Finset.sum_div, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
          have hsub1 : P.expect (fun ω => s ω * (Y 1 ω - Y 0 ω)) =
              P.expect (fun ω => s ω * Y 1 ω) - P.expect (fun ω => s ω * Y 0 ω) := by
            rw [← P.expect_sub]; congr 1; funext ω; ring
          rw [hsub1, h1, ← P.expect_sub]
          congr 1; funext ω; rw [← mul_sub, hce_lin ω]
        rw [hce]
        congr 1; funext ω; dsimp only [s]
        by_cases hnn : 0 ≤ vecDot (u j) (Z ω)
        · simp only [hnn, ↓reduceIte, one_mul, abs_of_nonneg hnn]
        · simp only [hnn, ↓reduceIte, neg_one_mul, abs_of_neg (lt_of_not_ge hnn)]
      have h1 := expect_stoppedValue_le_expect_snell_zero P F hY_adapt Tpos
      have h2 := expect_lowerSnell_zero_le_expect_stoppedValue P F hY_adapt Tneg
      unfold procOsc; linarith
    have hμ_le : μ.expect (fun j => P.expect (fun ω => |vecDot (u j) (Z ω)|)) ≤
        μ.expect (fun j => procOsc P F (fun t ω => vecDot (u j) (X t ω))) :=
      μ.expect_mono hosc_dir
    have hmul := mul_le_mul_of_nonneg_left hμ_le hC
    linarith
  · -- Part 2: Universal tensor-product pathwise lower bound
    intro Ω ι _ _ n d E P_V V u_norm hu_dual hu_norm P_Y F_Y Y c_Y hc_Y P_prod F_prod M hM_mart
    -- On every fiber `j : ι` with `P_V.prob j > 0`, `M1_j t ω := ⟨u_norm j, M t (j, ω)⟩ / ‖V j‖_E`
    -- (or better: `M1_j` unscaled vs `‖V j‖_E * Y`, using scaling of 1D martingales!)
    have hfiber : ∀ j : ι, P_V.prob j ≠ 0 →
        E.norm (V j) * c_Y ≤
          P_Y.expect (fun ω => Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩
            (fun t => E.norm (fun i => Y t ω * V j i - M t (j, ω) i))) := by
      intro j hj
      by_cases hV0 : E.norm (V j) = 0
      · rw [hV0, zero_mul]
        exact P_Y.expect_nonneg fun ω =>
          le_trans (E.norm_nonneg _) (Finset.le_sup' (fun t => E.norm (fun i => Y t ω * V j i - M t (j, ω) i))
            (Finset.mem_univ 0))
      · have hVpos : 0 < E.norm (V j) := lt_of_le_of_ne (E.norm_nonneg _) (Ne.symm hV0)
        let M1 : Fin (n + 1) → Ω → ℝ := fun t ω => vecDot (u_norm j) (M t (j, ω)) / E.norm (V j)
        have hM1_mart : IsMartingale P_Y F_Y M1 := by
          refine ⟨?_, ?_⟩
          · intro t ω₁ ω₂ hrel
            dsimp only [M1]; congr 1; unfold vecDot
            refine Finset.sum_congr rfl fun i _ => ?_
            have h := (hM_mart i).1 t (j, ω₁) (j, ω₂) ⟨rfl, hrel⟩
            dsimp only at h; rw [h]
          · intro t A hA
            -- Lift event `A` to `A_prod (j', ω) := j' = j ∧ A ω` (`F_prod`-measurable event at `t.castSucc`)!
            let A_prod : ι × Ω → Prop := fun p => p.1 = j ∧ A p.2
            have hA_prod : F_prod.IsMeasurableEvent t.castSucc A_prod := by
              intro p₁ p₂ hrel
              dsimp only [A_prod]
              rw [hrel.1, hA p₁.2 p₂.2 hrel.2]
            have hcoord : ∀ i : Fin d,
                P_Y.expect (fun ω => ind A ω * (M t.succ (j, ω) i - M t.castSucc (j, ω) i)) = 0 := by
              intro i
              have h0 := (hM_mart i).2 t A_prod hA_prod
              have hfact : P_prod.expect (fun p => ind A_prod p * (M t.succ p i - M t.castSucc p i)) =
                  P_V.prob j * P_Y.expect (fun ω => ind A ω * (M t.succ (j, ω) i - M t.castSucc (j, ω) i)) := by
                unfold FiniteProbSpace.expect
                rw [Fintype.sum_prod_type]
                have hsingle : ∀ j' : ι,
                    ∑ ω : Ω, P_prod.prob (j', ω) * (ind A_prod (j', ω) * (M t.succ (j', ω) i - M t.castSucc (j', ω) i)) =
                    if j' = j then P_V.prob j * ∑ ω : Ω, P_Y.prob ω * (ind A ω * (M t.succ (j, ω) i - M t.castSucc (j, ω) i)) else 0 := by
                  intro j'
                  by_cases hjj : j' = j
                  · subst hjj; simp only [↓reduceIte, P_prod]
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun ω _ => ?_
                    have hind : ind A_prod (j', ω) = ind A ω := by
                      unfold ind A_prod; simp
                    rw [hind]; ring
                  · simp only [hjj, ↓reduceIte]
                    refine Finset.sum_eq_zero fun ω _ => ?_
                    have hind : ind A_prod (j', ω) = 0 := by
                      unfold ind A_prod; simp [hjj]
                    rw [hind]; ring
                simp_rw [hsingle]; simp
              rw [hfact] at h0
              exact (mul_eq_zero.mp h0).resolve_left hj
            have hrew : (fun ω => ind A ω * (M1 t.succ ω - M1 t.castSucc ω)) =
                fun ω => (1 / E.norm (V j)) * ∑ i : Fin d, u_norm j i * (ind A ω * (M t.succ (j, ω) i - M t.castSucc (j, ω) i)) := by
              funext ω; dsimp only [M1]; unfold vecDot
              rw [← sub_div, ← Finset.sum_sub_distrib, Finset.mul_sum, mul_div_assoc',
                Finset.mul_sum, Finset.sum_div]
              refine Finset.sum_congr rfl fun i _ => by ring
            rw [hrew, P_Y.expect_const_mul, P_Y.expect_sum Finset.univ _]
            simp_rw [P_Y.expect_const_mul, hcoord, mul_zero, Finset.sum_const_zero, mul_zero]
        have h1d := hc_Y M1 hM1_mart
        have hmul := mul_le_mul_of_nonneg_left h1d (le_of_lt hVpos)
        rw [← P_Y.expect_const_mul] at hmul
        refine le_trans hmul (P_Y.expect_mono fun ω => ?_)
        let hne_t : (Finset.univ : Finset (Fin (n + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
        have hsup_mul : E.norm (V j) * Finset.univ.sup' hne_t (fun t => |Y t ω - M1 t ω|) =
            Finset.univ.sup' hne_t (fun t => E.norm (V j) * |Y t ω - M1 t ω|) := by
          apply le_antisymm
          · rcases Finset.exists_mem_eq_sup' hne_t (fun t => |Y t ω - M1 t ω|) with ⟨t₀, ht₀, hteq⟩
            rw [hteq]
            exact Finset.le_sup' (fun t => E.norm (V j) * |Y t ω - M1 t ω|) ht₀
          · refine Finset.sup'_le _ _ fun t _ => mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun r => |Y r ω - M1 r ω|) (Finset.mem_univ t)) (le_of_lt hVpos)
        change E.norm (V j) * Finset.univ.sup' hne_t (fun t => |Y t ω - M1 t ω|) ≤
          Finset.univ.sup' hne_t (fun t => E.norm (fun i => Y t ω * V j i - M t (j, ω) i))
        rw [hsup_mul]
        refine Finset.sup'_le _ _ fun t _ => ?_
        have hpt : E.norm (V j) * |Y t ω - M1 t ω| ≤ E.norm (fun i => Y t ω * V j i - M t (j, ω) i) := by
          have hpair : vecDot (u_norm j) (fun i => Y t ω * V j i - M t (j, ω) i) =
              E.norm (V j) * (Y t ω - M1 t ω) := by
            rw [vecDot_sub_right, vecDot_smul_right, hu_norm j]
            dsimp only [M1]; field_simp [ne_of_gt hVpos]
          have hneg_pair : vecDot (u_norm j) (fun i => -(Y t ω * V j i - M t (j, ω) i)) =
              -(E.norm (V j) * (Y t ω - M1 t ω)) := by
            have : (fun i => -(Y t ω * V j i - M t (j, ω) i)) =
                fun i => (-1 : ℝ) * (Y t ω * V j i - M t (j, ω) i) := funext fun i => by ring
            rw [this, vecDot_smul_right, hpair]; ring
          have hpos_b := hu_dual j (fun i => Y t ω * V j i - M t (j, ω) i)
          have hneg_b := hu_dual j (fun i => -(Y t ω * V j i - M t (j, ω) i))
          have hnorm_neg : E.norm (fun i => -(Y t ω * V j i - M t (j, ω) i)) =
              E.norm (fun i => Y t ω * V j i - M t (j, ω) i) := by
            have : (fun i => -(Y t ω * V j i - M t (j, ω) i)) =
                fun i => (-1 : ℝ) * (Y t ω * V j i - M t (j, ω) i) := funext fun i => by ring
            rw [this, E.norm_smul]; norm_num
          rw [hpair, one_mul] at hpos_b
          rw [hneg_pair, hnorm_neg, one_mul] at hneg_b
          have habs : |E.norm (V j) * (Y t ω - M1 t ω)| ≤ E.norm (fun i => Y t ω * V j i - M t (j, ω) i) :=
            abs_le.mpr ⟨by linarith, hpos_b⟩
          rwa [abs_mul, abs_of_pos hVpos] at habs
        exact le_trans hpt (Finset.le_sup' (fun r => E.norm (fun i => Y r ω * V j i - M r (j, ω) i))
          (Finset.mem_univ t))
    -- Average `hfiber` over `j ~ P_V`
    have hprod_split : P_prod.expect (fun p => Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩
          (fun t => E.norm (fun i => Y t p.2 * V p.1 i - M t p i))) =
        P_V.expect (fun j => P_Y.expect (fun ω => Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩
          (fun t => E.norm (fun i => Y t ω * V j i - M t (j, ω) i)))) := by
      unfold FiniteProbSpace.expect
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => by dsimp only [P_prod]; ring
    rw [hprod_split, ← P_V.expect_mul_const]
    exact P_V.expect_mono_ae hfiber
  · -- Part 3: Coordinatewise `ℓ_∞^d` pathwise upper bound
    intro Ω _ n d hd P F X M α hα hcoord hne_d hne_t
    have hpt : ∀ ω, Finset.univ.sup' hne_t (fun t => Finset.univ.sup' hne_d (fun i => |X i t ω - M i t ω|)) ≤
        ∑ i : Fin d, Finset.univ.sup' hne_t (fun t => |X i t ω - M i t ω|) := by
      intro ω
      refine Finset.sup'_le _ _ fun t _ => Finset.sup'_le _ _ fun i _ => ?_
      have h1 : |X i t ω - M i t ω| ≤ Finset.univ.sup' hne_t (fun s => |X i s ω - M i s ω|) :=
        Finset.le_sup' (fun s => |X i s ω - M i s ω|) (Finset.mem_univ t)
      have h2 : Finset.univ.sup' hne_t (fun s => |X i s ω - M i s ω|) ≤
          ∑ j : Fin d, Finset.univ.sup' hne_t (fun s => |X j s ω - M j s ω|) :=
        Finset.single_le_sum (fun j _ => le_trans (abs_nonneg _)
          (Finset.le_sup' (fun s => |X j s ω - M j s ω|) (Finset.mem_univ 0))) (Finset.mem_univ i)
      exact le_trans h1 h2
    calc
      P.expect (fun ω => Finset.univ.sup' hne_t (fun t => Finset.univ.sup' hne_d (fun i => |X i t ω - M i t ω|)))
          ≤ P.expect (fun ω => ∑ i : Fin d, Finset.univ.sup' hne_t (fun t => |X i t ω - M i t ω|)) :=
            P.expect_mono hpt
      _ = ∑ i : Fin d, P.expect (fun ω => Finset.univ.sup' hne_t (fun t => |X i t ω - M i t ω|)) :=
            P.expect_sum Finset.univ _
      _ ≤ ∑ i : Fin d, α * procOsc P F (X i) := Finset.sum_le_sum fun i _ => hcoord i
      _ ≤ ∑ _i : Fin d, α * Finset.univ.sup' hne_d (fun i => procOsc P F (X i)) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun j => procOsc P F (X j)) (Finset.mem_univ i)) hα
      _ = (d : ℝ) * α * Finset.univ.sup' hne_d (fun i => procOsc P F (X i)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end MultiAssetPathwiseLaw

end PracticalMartingales
