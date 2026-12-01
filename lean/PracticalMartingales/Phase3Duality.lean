import PracticalMartingales.Phase2Positive
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Phase 3: Finite-Horizon Distributional Superhedging & Game-Theoretic Duality

This file formalizes the finite-horizon distributional superhedging framework
(Theorem 8.6 `thm:superhedge` in `paper/main.tex`, foundation for Phase 3 `OP3'`):

1. **Canonical Path Space & Martingale Laws**:
   - `Path G n := Fin (n + 1) → G`, `coordProcess val`, canonical filtration `pathFiltration G n`,
     and `IsMartingaleLaw val ν`.
   - `constPathLaw`: Dirac mass on a constant path is always a martingale law (`constPathLaw_isMartingaleLaw`),
     ensuring nonemptiness of `IsMartingaleLaw val` whenever `Nonempty G`.

2. **Predictable Trading Strategies & Wealth Process**:
   - `TradingStrategy G n` (`predictable` stakes `H_t(y_0, ..., y_t)`), closed under zero,
     addition, and scalar multiplication.
   - `wealth val H y = ∑_{t < n} H_t(y) * (val (y_{t+1}) - val (y_t))`.
   - `martingaleLaw_expect_wealth_zero`: `E_ν[wealth val H] = 0` for EVERY martingale law `ν`
     and EVERY predictable trading strategy `H`.

3. **Superhedging Price, Weak Duality & Limited-Liability Extraction**:
   - `Superhedges val c H f` (`∀ y, f y ≤ c + wealth val H y`) and `superhedgePrice val f`.
   - `weak_superhedging_duality`: `E_ν[f] ≤ c` for every martingale law `ν` and superhedge `(c, H)`.
   - `martingaleLaw_expect_le_superhedgePrice`: `E_ν[f] ≤ π_sup(f)` for every martingale law `ν`.
   - `superhedgePrice_add_le`, `superhedgePrice_nonneg_smul_le`, `superhedgePrice_le_of_le`:
     sublinearity and monotonicity of the superhedging functional `π_sup`.
   - `distributional_weak_duality`: for any martingale law `ν` matching `μ` within `r` on a test
     class `D`, every convex combination `f ∈ conv(±D)` satisfies `E_μ[f] - π_sup(f) ≤ r`.
   - `limited_liability_trading_extraction`: if `f ∈ [-1, 1]` satisfies `E_μ[f] - π_sup(f) > ε`
     (`ε ≥ 0`), then there exists a predictable **limited-liability** trading strategy `H` whose
     wealth satisfies `wealth val H y ≥ -2` on EVERY path `y` while achieving expected profit
     `E_μ[wealth val H] > ε`!
-/

namespace PracticalMartingales

open scoped BigOperators
open Classical

section DistributionalSuperhedging

variable {G : Type*} [Fintype G] {n : ℕ}

/-- Canonical finite path space `G^{n + 1}` over a finite state grid `G`. -/
abbrev Path (G : Type*) (n : ℕ) : Type _ := Fin (n + 1) → G

/-- Coordinate process `Y_t(y) = val (y t)` on `Path G n`. -/
def coordProcess (val : G → ℝ) (t : Fin (n + 1)) (y : Path G n) : ℝ :=
  val (y t)

/-- Canonical coordinate filtration on `Path G n`: two paths agree up to time `t`
iff their coordinates match for all `s ≤ t`. -/
def pathFiltration (G : Type*) (n : ℕ) : FiniteFiltration (Path G n) n where
  rel t y₁ y₂ := ∀ s : Fin (n + 1), s ≤ t → y₁ s = y₂ s
  refl _ _ _ _ := rfl
  symm _ _ _ h s hs := (h s hs).symm
  trans _ _ _ _ h₁ h₂ s hs := (h₁ s hs).trans (h₂ s hs)
  refines hle _ _ h s hs := h s (le_trans hs hle)

omit [Fintype G] in
lemma coordProcess_adapted (val : G → ℝ) :
    (pathFiltration G n).IsAdapted (coordProcess val) :=
  fun t _ _ hrel => congrArg val (hrel t le_rfl)

/-- A probability measure `ν` on `Path G n` is a martingale law (for `val : G → ℝ`)
iff the coordinate process `Y_t(y) = val (y t)` is a martingale under `(ν, pathFiltration G n)`. -/
def IsMartingaleLaw (val : G → ℝ) (ν : FiniteProbSpace (Path G n)) : Prop :=
  IsMartingale ν (pathFiltration G n) (coordProcess val)

/-- Point mass (Dirac law) on the constant path `t ↦ g`. -/
noncomputable def constPathLaw (g : G) : FiniteProbSpace (Path G n) where
  prob y := if y = (fun _ => g) then 1 else 0
  prob_nonneg y := by split_ifs <;> norm_num
  prob_sum := by simp

lemma constPathLaw_expect (g : G) (f : Path G n → ℝ) :
    (constPathLaw (n := n) g).expect f = f (fun _ => g) := by
  unfold FiniteProbSpace.expect constPathLaw
  simp

/-- Every constant-path Dirac law is a true martingale law! -/
theorem constPathLaw_isMartingaleLaw (val : G → ℝ) (g : G) :
    IsMartingaleLaw val (constPathLaw (n := n) g) := by
  refine ⟨coordProcess_adapted val, fun t A _ => ?_⟩
  rw [constPathLaw_expect]
  unfold coordProcess
  simp

/-- A predictable trading strategy `H` on `Path G n`: at each step `t < n`,
the stake `H.stake t` is `F_t`-measurable (depends only on `y_0, ..., y_t`). -/
structure TradingStrategy (G : Type*) (n : ℕ) where
  stake : Fin n → Path G n → ℝ
  predictable : ∀ t : Fin n, (pathFiltration G n).IsMeasurable t.castSucc (stake t)

namespace TradingStrategy

/-- The identically zero trading strategy. -/
def zero : TradingStrategy G n where
  stake := fun _ _ => 0
  predictable := fun _ _ _ _ => rfl

/-- Pointwise sum of two predictable trading strategies. -/
def add (H₁ H₂ : TradingStrategy G n) : TradingStrategy G n where
  stake := fun t y => H₁.stake t y + H₂.stake t y
  predictable := fun t y₁ y₂ hrel => by
    dsimp only
    rw [H₁.predictable t y₁ y₂ hrel, H₂.predictable t y₁ y₂ hrel]

/-- Scalar multiple of a predictable trading strategy. -/
def smul (c : ℝ) (H : TradingStrategy G n) : TradingStrategy G n where
  stake := fun t y => c * H.stake t y
  predictable := fun t y₁ y₂ hrel => by
    dsimp only
    rw [H.predictable t y₁ y₂ hrel]

end TradingStrategy

/-- Cumulative trading wealth `W_H(y) = ∑_{t < n} H_t(y) * (val (y_{t+1}) - val (y_t))`. -/
def wealth (val : G → ℝ) (H : TradingStrategy G n) (y : Path G n) : ℝ :=
  ∑ t : Fin n, H.stake t y * (val (y t.succ) - val (y t.castSucc))

omit [Fintype G] in
@[simp]
lemma wealth_zero (val : G → ℝ) (y : Path G n) :
    wealth val (TradingStrategy.zero (G := G) (n := n)) y = 0 := by
  unfold wealth TradingStrategy.zero
  simp

omit [Fintype G] in
lemma wealth_add (val : G → ℝ) (H₁ H₂ : TradingStrategy G n) (y : Path G n) :
    wealth val (TradingStrategy.add H₁ H₂) y = wealth val H₁ y + wealth val H₂ y := by
  unfold wealth TradingStrategy.add
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => by ring

omit [Fintype G] in
lemma wealth_smul (val : G → ℝ) (c : ℝ) (H : TradingStrategy G n) (y : Path G n) :
    wealth val (TradingStrategy.smul c H) y = c * wealth val H y := by
  unfold wealth TradingStrategy.smul
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => by ring

/-- **Zero-Expectation Trading Identity**:
Under EVERY martingale law `ν`, EVERY predictable trading strategy `H` has exact
expected wealth `E_ν[wealth val H] = 0`. -/
theorem martingaleLaw_expect_wealth_zero (val : G → ℝ)
    {ν : FiniteProbSpace (Path G n)} (hν : IsMartingaleLaw val ν)
    (H : TradingStrategy G n) :
    ν.expect (wealth val H) = 0 := by
  unfold wealth
  rw [ν.expect_sum]
  have hterm : ∀ t : Fin n,
      ν.expect (fun y => H.stake t y * (val (y t.succ) - val (y t.castSucc))) = 0 := by
    intro t
    have hcond := (isMartingale_iff_condExp ν (pathFiltration G n) (coordProcess val)).mp hν
    have hce_zero : ∀ y, ν.prob y ≠ 0 →
        condExp ν (pathFiltration G n) t.castSucc
          (fun y' => coordProcess val t.succ y' - coordProcess val t.castSucc y') y = 0 := by
      intro y hp
      rw [condExp_sub, hcond.2 t y hp,
        condExp_of_measurable_ae ν (pathFiltration G n) (coordProcess_adapted val t.castSucc) hp,
        sub_self]
    have hpair := expect_mul_condExp ν (pathFiltration G n) (H.predictable t)
      (fun y' => coordProcess val t.succ y' - coordProcess val t.castSucc y')
    change ν.expect (fun y => H.stake t y *
      (coordProcess val t.succ y - coordProcess val t.castSucc y)) = 0
    rw [← hpair]
    have hcongr : ν.expect (fun y => H.stake t y *
        condExp ν (pathFiltration G n) t.castSucc
          (fun y' => coordProcess val t.succ y' - coordProcess val t.castSucc y') y) =
        ν.expect (fun _ => (0 : ℝ)) := by
      refine ν.expect_congr_ae fun y hp => ?_
      rw [hce_zero y hp, mul_zero]
    rw [hcongr, ν.expect_const]
  simp [hterm]

/-- `(c, H)` superhedges payoff `f` iff `f(y) ≤ c + wealth val H y` for EVERY path `y`. -/
def Superhedges (val : G → ℝ) (c : ℝ) (H : TradingStrategy G n) (f : Path G n → ℝ) : Prop :=
  ∀ y : Path G n, f y ≤ c + wealth val H y

/-- **Weak Superhedging Duality**:
If `(c, H)` superhedges `f` pointwise, then `E_ν[f] ≤ c` for EVERY martingale law `ν`. -/
theorem weak_superhedging_duality (val : G → ℝ)
    {ν : FiniteProbSpace (Path G n)} (hν : IsMartingaleLaw val ν)
    {c : ℝ} {H : TradingStrategy G n} {f : Path G n → ℝ}
    (hsup : Superhedges val c H f) :
    ν.expect f ≤ c := by
  calc
    ν.expect f ≤ ν.expect (fun y => c + wealth val H y) := ν.expect_mono hsup
    _ = ν.expect (fun _ => c) + ν.expect (wealth val H) := ν.expect_add _ _
    _ = c := by rw [ν.expect_const, martingaleLaw_expect_wealth_zero val hν H, add_zero]

/-- Discrete superhedging price `π_sup(f) := inf { c : ∃ H, ∀ y, f y ≤ c + wealth val H y }`. -/
noncomputable def superhedgePrice (val : G → ℝ) (f : Path G n → ℝ) : ℝ :=
  sInf { c : ℝ | ∃ H : TradingStrategy G n, Superhedges val c H f }

lemma superhedgeSet_nonempty (val : G → ℝ) (f : Path G n → ℝ) :
    { c : ℝ | ∃ H : TradingStrategy G n, Superhedges val c H f }.Nonempty := by
  refine ⟨∑ y' : Path G n, |f y'|, TradingStrategy.zero, fun y => ?_⟩
  rw [wealth_zero, add_zero]
  exact le_trans (le_abs_self (f y))
    (Finset.single_le_sum (f := fun y' : Path G n => |f y'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y))

lemma superhedgeSet_bddBelow [Nonempty G] (val : G → ℝ) (f : Path G n → ℝ) :
    BddBelow { c : ℝ | ∃ H : TradingStrategy G n, Superhedges val c H f } := by
  obtain ⟨g⟩ := ‹Nonempty G›
  refine ⟨f (fun _ => g), fun c hc => ?_⟩
  rcases hc with ⟨H, hsup⟩
  have h := weak_superhedging_duality val (constPathLaw_isMartingaleLaw (n := n) val g) hsup
  rw [constPathLaw_expect] at h
  exact h

/-- Every martingale law expectation is bounded above by the superhedging price:
`E_ν[f] ≤ π_sup(f)`. -/
theorem martingaleLaw_expect_le_superhedgePrice [Nonempty G] (val : G → ℝ)
    {ν : FiniteProbSpace (Path G n)} (hν : IsMartingaleLaw val ν)
    (f : Path G n → ℝ) :
    ν.expect f ≤ superhedgePrice val f := by
  unfold superhedgePrice
  refine le_csInf (superhedgeSet_nonempty val f) fun c hc => ?_
  rcases hc with ⟨H, hsup⟩
  exact weak_superhedging_duality val hν hsup

lemma superhedgePrice_le_of_superhedges [Nonempty G] (val : G → ℝ)
    {c : ℝ} {H : TradingStrategy G n} {f : Path G n → ℝ}
    (hsup : Superhedges val c H f) :
    superhedgePrice val f ≤ c :=
  csInf_le (superhedgeSet_bddBelow val f) ⟨H, hsup⟩

lemma superhedgePrice_le_of_le [Nonempty G] (val : G → ℝ)
    {f : Path G n → ℝ} {B : ℝ} (hle : ∀ y, f y ≤ B) :
    superhedgePrice val f ≤ B :=
  superhedgePrice_le_of_superhedges val (H := TradingStrategy.zero) fun y => by
    rw [wealth_zero, add_zero]; exact hle y

lemma superhedgePrice_ge_of_ge [Nonempty G] (val : G → ℝ)
    {f : Path G n → ℝ} {B : ℝ} (hge : ∀ y, B ≤ f y) :
    B ≤ superhedgePrice val f := by
  obtain ⟨g⟩ := ‹Nonempty G›
  have h := martingaleLaw_expect_le_superhedgePrice val
    (constPathLaw_isMartingaleLaw (n := n) val g) f
  rw [constPathLaw_expect] at h
  exact le_trans (hge (fun _ => g)) h

/-- Subadditivity of the superhedging price: `π_sup(f₁ + f₂) ≤ π_sup(f₁) + π_sup(f₂)`. -/
theorem superhedgePrice_add_le [Nonempty G] (val : G → ℝ) (f₁ f₂ : Path G n → ℝ) :
    superhedgePrice val (fun y => f₁ y + f₂ y) ≤ superhedgePrice val f₁ + superhedgePrice val f₂ := by
  have h1 : ∀ c₁ ∈ { c : ℝ | ∃ H : TradingStrategy G n, Superhedges val c H f₁ },
      superhedgePrice val (fun y => f₁ y + f₂ y) - c₁ ≤ superhedgePrice val f₂ := by
    intro c₁ ⟨H₁, hsup₁⟩
    refine le_csInf (superhedgeSet_nonempty val f₂) fun c₂ ⟨H₂, hsup₂⟩ => ?_
    have hsum : superhedgePrice val (fun y => f₁ y + f₂ y) ≤ c₁ + c₂ := by
      refine superhedgePrice_le_of_superhedges val (H := TradingStrategy.add H₁ H₂) fun y => ?_
      rw [wealth_add]; linarith [hsup₁ y, hsup₂ y]
    linarith
  have h2 : superhedgePrice val (fun y => f₁ y + f₂ y) - superhedgePrice val f₂ ≤
      superhedgePrice val f₁ := by
    refine le_csInf (superhedgeSet_nonempty val f₁) fun c₁ hc₁ => ?_
    linarith [h1 c₁ hc₁]
  linarith

/-- Positive homogeneity of the superhedging price: `π_sup(a * f) ≤ a * π_sup(f)` for `a ≥ 0`. -/
theorem superhedgePrice_smul_le [Nonempty G] (val : G → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (f : Path G n → ℝ) :
    superhedgePrice val (fun y => a * f y) ≤ a * superhedgePrice val f := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · simp only [zero_mul]
    exact superhedgePrice_le_of_le val fun _ => le_rfl
  · have hdiv : superhedgePrice val (fun y => a * f y) / a ≤ superhedgePrice val f := by
      refine le_csInf (superhedgeSet_nonempty val f) fun c ⟨H, hsup⟩ => ?_
      rw [div_le_iff₀ hpos]
      refine superhedgePrice_le_of_superhedges val (H := TradingStrategy.smul a H) fun y => ?_
      rw [wealth_smul]
      have hmul := mul_le_mul_of_nonneg_left (hsup y) ha
      linarith
    have hmul := (div_le_iff₀ hpos).mp hdiv
    linarith

/-- **Distributional Dense-Martingale Weak Duality (Theorem 8.6 — Weak Direction)**:
If a martingale law `ν` matches `μ` within `r` on every distinguisher `d ∈ D`, then EVERY
convex combination `f = ∑_{j < m} λ_j d_j` (`λ_j ≥ 0, ∑ λ_j = 1`, `d_j ∈ ±D`) satisfies
`E_μ[f] - π_sup(f) ≤ r`. -/
theorem distributional_weak_duality [Nonempty G] (val : G → ℝ)
    (μ : FiniteProbSpace (Path G n)) (D : Set (Path G n → ℝ))
    {ν : FiniteProbSpace (Path G n)} (hν : IsMartingaleLaw val ν)
    {r : ℝ} (hpass : ∀ d ∈ D, |μ.expect d - ν.expect d| ≤ r)
    {m : ℕ} (lam : Fin m → ℝ) (hlam_nonneg : ∀ j, 0 ≤ lam j) (hlam_sum : ∑ j : Fin m, lam j = 1)
    (d : Fin m → Path G n → ℝ) (hd : ∀ j, d j ∈ D ∨ (fun y => -d j y) ∈ D) :
    let f : Path G n → ℝ := fun y => ∑ j : Fin m, lam j * d j y
    μ.expect f - superhedgePrice val f ≤ r := by
  intro f
  have hpi : ν.expect f ≤ superhedgePrice val f :=
    martingaleLaw_expect_le_superhedgePrice val hν f
  have hdiff : μ.expect f - ν.expect f = ∑ j : Fin m, lam j * (μ.expect (d j) - ν.expect (d j)) := by
    unfold f
    rw [μ.expect_sum, ν.expect_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [μ.expect_const_mul, ν.expect_const_mul, ← mul_sub]
  have hle_r : μ.expect f - ν.expect f ≤ r := by
    rw [hdiff]
    calc
      ∑ j : Fin m, lam j * (μ.expect (d j) - ν.expect (d j))
          ≤ ∑ j : Fin m, lam j * r := by
            refine Finset.sum_le_sum fun j _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (hlam_nonneg j)
            rcases hd j with hj | hj
            · exact (abs_le.mp (hpass _ hj)).2
            · have hneg := hpass _ hj
              rw [μ.expect_neg, ν.expect_neg] at hneg
              have heq : -μ.expect (d j) - -ν.expect (d j) = -(μ.expect (d j) - ν.expect (d j)) := by ring
              rw [heq, abs_neg] at hneg
              exact (abs_le.mp hneg).2
      _ = (∑ j : Fin m, lam j) * r := (Finset.sum_mul _ _ _).symm
      _ = r := by rw [hlam_sum, one_mul]
  linarith

/-- **Limited-Liability Trading Extraction (Theorem 8.6 — Consequence)**:
If a bounded payoff `f ∈ [-1, 1]` witnesses a superhedging gap `E_μ[f] - π_sup(f) > ε`
(for `ε ≥ 0`), then there exists an explicit predictable **limited-liability** trading strategy `H`
such that:
1. **Pointwise Limited-Liability Floor**: `-2 ≤ wealth val H y` for EVERY path `y : Path G n`;
2. **Expected Profit Exceeds `ε`**: `ε < E_μ[wealth val H]`.

Notice this requires NO attainment/compactness assumption on the dual LP: since `E_μ[f] ≤ 1`
and `ε ≥ 0`, `π_sup(f) < E_μ[f] - ε ≤ 1`, so the infimum directly supplies a superhedge `(c, H)`
with `c ≤ 1` and `E_μ[f] - c > ε`! -/
theorem limited_liability_trading_extraction [Nonempty G] (val : G → ℝ)
    (μ : FiniteProbSpace (Path G n)) {f : Path G n → ℝ}
    (hf_bdd : ∀ y, |f y| ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hgap : ε < μ.expect f - superhedgePrice val f) :
    ∃ H : TradingStrategy G n,
      (∀ y : Path G n, -2 ≤ wealth val H y) ∧
      ε < μ.expect (wealth val H) := by
  have hE_le : μ.expect f ≤ 1 := by
    calc
      μ.expect f ≤ μ.expect (fun _ => (1 : ℝ)) := μ.expect_mono fun y => (abs_le.mp (hf_bdd y)).2
      _ = 1 := μ.expect_const 1
  have hlt : superhedgePrice val f < μ.expect f - ε := by linarith
  unfold superhedgePrice at hlt
  obtain ⟨c, ⟨H, hsup⟩, hc_lt⟩ := exists_lt_of_csInf_lt (superhedgeSet_nonempty val f) hlt
  have hc_le_one : c ≤ 1 := by linarith
  refine ⟨H, fun y => ?_, ?_⟩
  · have hf_lo : -1 ≤ f y := (abs_le.mp (hf_bdd y)).1
    have hy := hsup y
    linarith
  · have hE_sup : μ.expect f ≤ c + μ.expect (wealth val H) := by
      calc
        μ.expect f ≤ μ.expect (fun y => c + wealth val H y) := μ.expect_mono hsup
        _ = μ.expect (fun _ => c) + μ.expect (wealth val H) := μ.expect_add _ _
        _ = c + μ.expect (wealth val H) := by rw [μ.expect_const]
    linarith

end DistributionalSuperhedging

/-! ## Section 2: Elementary Multiplicative Weights Regret Bound (Lemma P3.2a) -/

section MultiplicativeWeights

/-- Pure-algebra proof (zero calculus!) that `exp y ≤ 1 + y + y^2` for all `y ≤ 1/2`. -/
lemma exp_le_one_add_add_sq {y : ℝ} (hy : y ≤ 1 / 2) :
    Real.exp y ≤ 1 + y + y ^ 2 := by
  have h1 : 0 < 1 - y / 4 := by linarith
  have hexp_neg : 1 - y / 4 ≤ Real.exp (-y / 4) := by
    have := Real.add_one_le_exp (-y / 4)
    linarith
  have hpow4 : (1 - y / 4) ^ 4 ≤ Real.exp (-y) := by
    calc
      (1 - y / 4) ^ 4 ≤ (Real.exp (-y / 4)) ^ 4 := pow_le_pow_left₀ (le_of_lt h1) hexp_neg 4
      _ = Real.exp ((4 : ℕ) * (-y / 4)) := (Real.exp_nat_mul (-y / 4) 4).symm
      _ = Real.exp (-y) := by congr 1; push_cast; ring
  have hpoly : 1 ≤ (1 - y / 4) ^ 4 * (1 + y + y ^ 2) := by
    have hdiff : (1 - y / 4) ^ 4 * (1 + y + y ^ 2) - 1 =
        (y ^ 2 / 256) * ((96 - 176 * y) + y ^ 2 * ((y - 15 / 2) ^ 2 + 99 / 4)) := by ring
    have hnonneg : 0 ≤ (y ^ 2 / 256) * ((96 - 176 * y) + y ^ 2 * ((y - 15 / 2) ^ 2 + 99 / 4)) := by
      have hA : 0 ≤ 96 - 176 * y := by linarith
      have hB : 0 ≤ (y - 15 / 2) ^ 2 + 99 / 4 := by nlinarith [sq_nonneg (y - 15 / 2)]
      have hC : 0 ≤ y ^ 2 * ((y - 15 / 2) ^ 2 + 99 / 4) := mul_nonneg (sq_nonneg y) hB
      exact mul_nonneg (by positivity) (by linarith)
    linarith
  have hpos_exp : 0 < Real.exp y := Real.exp_pos y
  have hprod : 1 ≤ Real.exp (-y) * (1 + y + y ^ 2) := by
    have hq : 0 < 1 + y + y ^ 2 := by nlinarith [sq_nonneg (y + 1 / 2)]
    exact le_trans hpoly (mul_le_mul_of_nonneg_right hpow4 (le_of_lt hq))
  have hmul : Real.exp y * 1 ≤ Real.exp y * (Real.exp (-y) * (1 + y + y ^ 2)) :=
    mul_le_mul_of_nonneg_left hprod (le_of_lt hpos_exp)
  have hcancel : Real.exp y * (Real.exp (-y) * (1 + y + y ^ 2)) = 1 + y + y ^ 2 := by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  linarith

variable {α : Type*} [Fintype α] [Nonempty α]

/-- Unnormalized MWU exponential weight `w^{(k)}(a) = exp(-η ∑_{j < k} ℓ_j(a))`. -/
noncomputable def mwuWeight {K : ℕ} (η : ℝ) (loss : Fin K → α → ℝ) (k : ℕ) (a : α) : ℝ :=
  Real.exp (-η * ∑ j : Fin K, if j.val < k then loss j a else 0)

/-- MWU partition function `Z_k = ∑_a w^{(k)}(a)`. -/
noncomputable def mwuZ {K : ℕ} (η : ℝ) (loss : Fin K → α → ℝ) (k : ℕ) : ℝ :=
  ∑ a : α, mwuWeight η loss k a

omit [Fintype α] [Nonempty α] in
lemma mwuWeight_pos {K : ℕ} (η : ℝ) (loss : Fin K → α → ℝ) (k : ℕ) (a : α) :
    0 < mwuWeight η loss k a :=
  Real.exp_pos _

lemma mwuZ_pos {K : ℕ} (η : ℝ) (loss : Fin K → α → ℝ) (k : ℕ) :
    0 < mwuZ η loss k := by
  unfold mwuZ
  exact Finset.sum_pos (fun a _ => mwuWeight_pos η loss k a) Finset.univ_nonempty

/-- MWU distribution `p^{(k)}(a) = w^{(k)}(a) / Z_k` on finite set `α`. -/
noncomputable def mwuProb {K : ℕ} (η : ℝ) (loss : Fin K → α → ℝ) (k : ℕ) : FiniteProbSpace α where
  prob a := mwuWeight η loss k a / mwuZ η loss k
  prob_nonneg a := div_nonneg (le_of_lt (mwuWeight_pos η loss k a)) (le_of_lt (mwuZ_pos η loss k))
  prob_sum := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt (mwuZ_pos η loss k))

omit [Fintype α] [Nonempty α] in
lemma mwuWeight_succ {K : ℕ} (η : ℝ) (loss : Fin K → α → ℝ) (k : Fin K) (a : α) :
    mwuWeight η loss (k.val + 1) a = mwuWeight η loss k.val a * Real.exp (-η * loss k a) := by
  unfold mwuWeight
  rw [← Real.exp_add]
  congr 1
  have hsum : (∑ j : Fin K, if j.val < k.val + 1 then loss j a else 0) =
      (∑ j : Fin K, if j.val < k.val then loss j a else 0) + loss k a := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k),
      ← Finset.sum_erase_add (s := Finset.univ)
        (f := fun j : Fin K => if j.val < k.val then loss j a else 0) (Finset.mem_univ k)]
    have hlt1 : k.val < k.val + 1 := Nat.lt_succ_self _
    have hlt2 : ¬ (k.val < k.val) := lt_irrefl _
    simp only [hlt1, hlt2, ↓reduceIte, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : j.val ≠ k.val := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
    have hiff : j.val < k.val + 1 ↔ j.val < k.val := by omega
    by_cases h : j.val < k.val
    · simp [h, hiff.mpr h]
    · simp [h, mt hiff.mp h]
  rw [hsum]; ring

/-- **OP3' — Lemma P3.2a (Elementary Multiplicative Weights Regret Bound)**:
For any finite nonempty set `α`, `M_loss > 0`, `η ∈ (0, 1 / (2 M_loss)]`, `K ≥ 1`, and losses
`loss : Fin K → α → ℝ` bounded in `[-M_loss, M_loss]`, the MWU distributions `p^{(k)}` satisfy,
for EVERY `a* : α`:
`(1 / K) ∑_{k < K} E_{p^{(k)}}[loss k] ≤ (1 / K) ∑_{k < K} loss k a* + η M_loss^2 + log |α| / (η K)`. -/
theorem mwu_regret_bound {K : ℕ} (hK : 1 ≤ K) {M_loss η : ℝ}
    (hM : 0 < M_loss) (hη0 : 0 < η) (hη_hi : η ≤ 1 / (2 * M_loss))
    (loss : Fin K → α → ℝ) (hloss : ∀ k a, |loss k a| ≤ M_loss) (a_star : α) :
    ((1 : ℝ) / (K : ℝ)) * ∑ k : Fin K, (mwuProb η loss k.val).expect (loss k) ≤
      ((1 : ℝ) / (K : ℝ)) * ∑ k : Fin K, loss k a_star +
      η * M_loss ^ 2 + Real.log (Fintype.card α : ℝ) / (η * (K : ℝ)) := by
  -- Step 1: Per-step potential bound `log(Z_{k+1}) - log(Z_k) ≤ -η E_{p^{(k)}}[ℓ_k] + η^2 M_loss^2`
  have hstep : ∀ k : Fin K,
      Real.log (mwuZ η loss (k.val + 1)) - Real.log (mwuZ η loss k.val) ≤
        -η * (mwuProb η loss k.val).expect (loss k) + η ^ 2 * M_loss ^ 2 := by
    intro k
    have hZk_pos : 0 < mwuZ η loss k.val := mwuZ_pos η loss k.val
    have hZsucc_pos : 0 < mwuZ η loss (k.val + 1) := mwuZ_pos η loss (k.val + 1)
    have hratio : mwuZ η loss (k.val + 1) / mwuZ η loss k.val =
        (mwuProb η loss k.val).expect (fun a => Real.exp (-η * loss k a)) := by
      unfold mwuZ FiniteProbSpace.expect mwuProb
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mwuWeight_succ η loss k a, mul_div_right_comm]
      rfl
    have hle_exp : mwuZ η loss (k.val + 1) / mwuZ η loss k.val ≤
        Real.exp (-η * (mwuProb η loss k.val).expect (loss k) + η ^ 2 * M_loss ^ 2) := by
      rw [hratio]
      have hquad :
          (mwuProb η loss k.val).expect (fun a => Real.exp (-η * loss k a)) ≤
          (mwuProb η loss k.val).expect (fun a => 1 - η * loss k a + η ^ 2 * M_loss ^ 2) := by
        refine (mwuProb η loss k.val).expect_mono fun a => ?_
        have harg : -η * loss k a ≤ 1 / 2 := by
          have h1 : |loss k a| ≤ M_loss := hloss k a
          have h2 : -loss k a ≤ M_loss := by linarith [(abs_le.mp h1).1]
          have h3 : η * M_loss ≤ 1 / 2 := by
            have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M_loss)).mp hη_hi
            linarith
          nlinarith
        have hex := exp_le_one_add_add_sq harg
        have hsq : (-η * loss k a) ^ 2 ≤ η ^ 2 * M_loss ^ 2 := by
          have h1 : (loss k a) ^ 2 ≤ M_loss ^ 2 := by
            have := hloss k a
            nlinarith [sq_abs (loss k a), abs_nonneg (loss k a)]
          have heq : (-η * loss k a) ^ 2 = η ^ 2 * (loss k a) ^ 2 := by ring
          rw [heq]
          exact mul_le_mul_of_nonneg_left h1 (sq_nonneg η)
        linarith
      have hlin : (mwuProb η loss k.val).expect (fun a => 1 - η * loss k a + η ^ 2 * M_loss ^ 2) =
          1 + (-η * (mwuProb η loss k.val).expect (loss k) + η ^ 2 * M_loss ^ 2) := by
        have h1 : (fun a => 1 - η * loss k a + η ^ 2 * M_loss ^ 2) =
            fun a => (1 + η ^ 2 * M_loss ^ 2) + (-η) * loss k a := by
          funext a; ring
        rw [h1, (mwuProb η loss k.val).expect_add, (mwuProb η loss k.val).expect_const,
          (mwuProb η loss k.val).expect_const_mul]
        ring
      have hadd := Real.add_one_le_exp (-η * (mwuProb η loss k.val).expect (loss k) + η ^ 2 * M_loss ^ 2)
      linarith
    have hlog := Real.log_le_log (div_pos hZsucc_pos hZk_pos) hle_exp
    rw [Real.log_div (ne_of_gt hZsucc_pos) (ne_of_gt hZk_pos), Real.log_exp] at hlog
    exact hlog
  -- Step 2: Telescope `log Z_K - log Z_0`
  have htel :
      Real.log (mwuZ η loss K) - Real.log (mwuZ η loss 0) ≤
        -η * (∑ k : Fin K, (mwuProb η loss k.val).expect (loss k)) + (K : ℝ) * (η ^ 2 * M_loss ^ 2) := by
    have hsum_step :
        ∑ k : Fin K, (Real.log (mwuZ η loss (k.val + 1)) - Real.log (mwuZ η loss k.val)) ≤
        ∑ k : Fin K, (-η * (mwuProb η loss k.val).expect (loss k) + η ^ 2 * M_loss ^ 2) :=
      Finset.sum_le_sum fun k _ => hstep k
    have htele := fin_telescoping (fun s : Fin (K + 1) => Real.log (mwuZ η loss s.val)) (Fin.last K)
    have hall : ∀ k : Fin K, k.castSucc < Fin.last K := fun k => by change k.val < K; exact k.isLt
    have htele' : ∑ k : Fin K, (Real.log (mwuZ η loss (k.val + 1)) - Real.log (mwuZ η loss k.val)) =
        Real.log (mwuZ η loss K) - Real.log (mwuZ η loss 0) := by
      simpa [hall] using htele.symm
    rw [htele', Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum_step
    exact hsum_step
  -- Step 3: Evaluate `Z_0 = |α|` and lower-bound `Z_K ≥ exp(-η ∑_k ℓ_k(a*))`
  have hZ0 : mwuZ η loss 0 = (Fintype.card α : ℝ) := by
    unfold mwuZ mwuWeight
    simp
  have hZK_ge : Real.exp (-η * ∑ k : Fin K, loss k a_star) ≤ mwuZ η loss K := by
    have hterm : mwuWeight η loss K a_star = Real.exp (-η * ∑ k : Fin K, loss k a_star) := by
      unfold mwuWeight
      congr 2
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [k.isLt]
    rw [← hterm]
    exact Finset.single_le_sum (fun a _ => le_of_lt (mwuWeight_pos η loss K a))
      (Finset.mem_univ a_star)
  have hlogZK_ge : -η * ∑ k : Fin K, loss k a_star ≤ Real.log (mwuZ η loss K) := by
    have h := Real.log_le_log (Real.exp_pos _) hZK_ge
    rwa [Real.log_exp] at h
  -- Step 4: Divide by `η * K > 0`
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hηK_pos : 0 < η * (K : ℝ) := mul_pos hη0 hK_pos
  have hcomb :
      η * ∑ k : Fin K, (mwuProb η loss k.val).expect (loss k) ≤
        η * ∑ k : Fin K, loss k a_star + (K : ℝ) * (η ^ 2 * M_loss ^ 2) +
          Real.log (Fintype.card α : ℝ) := by
    rw [hZ0] at htel; linarith
  have hdiv := (div_le_div_iff_of_pos_right hηK_pos).mpr hcomb
  have hlhs : (η * ∑ k : Fin K, (mwuProb η loss k.val).expect (loss k)) / (η * (K : ℝ)) =
      ((1 : ℝ) / (K : ℝ)) * ∑ k : Fin K, (mwuProb η loss k.val).expect (loss k) := by
    field_simp [ne_of_gt hη0, ne_of_gt hK_pos]
  have hrhs : (η * ∑ k : Fin K, loss k a_star + (K : ℝ) * (η ^ 2 * M_loss ^ 2) +
        Real.log (Fintype.card α : ℝ)) / (η * (K : ℝ)) =
      ((1 : ℝ) / (K : ℝ)) * ∑ k : Fin K, loss k a_star +
      η * M_loss ^ 2 + Real.log (Fintype.card α : ℝ) / (η * (K : ℝ)) := by
    field_simp [ne_of_gt hη0, ne_of_gt hK_pos]
  linarith

end MultiplicativeWeights

/-! ## Section 3: OP3' Computational Superhedging & Sparse-Martingale Dichotomies (Thms P3.2 & P3.3) -/

section OP3PrimeDichotomies

variable {G : Type*} [Fintype G] [Nonempty G] {n : ℕ}

/-- Linear combination of predictable trading strategies `∑_k coeff k • H k`. -/
def TradingStrategy.linComb {K : ℕ} (coeff : Fin K → ℝ)
    (H : Fin K → TradingStrategy G n) : TradingStrategy G n where
  stake t y := ∑ k : Fin K, coeff k * (H k).stake t y
  predictable t y₁ y₂ hrel := by
    dsimp only
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(H k).predictable t y₁ y₂ hrel]

omit [Fintype G] [Nonempty G] in
lemma wealth_linComb {K : ℕ} (val : G → ℝ) (coeff : Fin K → ℝ)
    (H : Fin K → TradingStrategy G n) (y : Path G n) :
    wealth val (TradingStrategy.linComb coeff H) y =
      ∑ k : Fin K, coeff k * wealth val (H k) y := by
  unfold wealth TradingStrategy.linComb
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => by ring

/-- **OP3' — Theorem P3.2 (Parts 1 & 2: Computational Distributional `(F, H)` Superhedging &
Pseudo-Martingale Dichotomy)**:
Constructively (via `K`-round MWU over `Path G n`, ZERO Hahn–Banach / Sion minimax!), for ANY
bounded test class `Fset ⊆ [-1, 1]^{Path G n}`, restricted trading class `Hset` with wealth in
`[-B, B]` (`B ≥ 1`), scaling `Λ > 0`, and `ε ∈ (0, 2]`: setting `M_loss = max 1 (Λ * B)` and
`K ≥ 16 * M_loss^2 * log |Path G n| / ε^2`, EITHER:
1. There exists an explicit MWU exponential-tilt law `ν` simultaneously `(Fset, ε)`-indistinguishable
   from `μ` AND `(Hset, ε / Λ)`-unexploitable; OR
2. There exist a `K`-sparse test average `fbar` from `±Fset` and a `K`-sparse predictable trading
   strategy `Hstar` built from `Hset` such that with `cstar = E_μ[fbar] - ε / 2`:
   - *(Strict superhedging)* `∀ y, fbar y < cstar + wealth val Hstar y`;
   - *(Universal limited-liability floor, independent of `Λ` and `B`!)* `∀ y, -2 + ε / 2 < wealth val Hstar y`;
   - *(Bounded wealth)* `∀ y, |wealth val Hstar y| ≤ Λ * B`;
   - *(Profit extraction)* `ε / 2 < E_μ[wealth val Hstar]`. -/
theorem computational_superhedging_dichotomy (val : G → ℝ)
    (μ : FiniteProbSpace (Path G n))
    (Fset : Set (Path G n → ℝ)) (hF_bdd : ∀ f ∈ Fset, ∀ y, |f y| ≤ 1)
    (Hset : Set (TradingStrategy G n)) {B Λ ε : ℝ}
    (hB : 1 ≤ B) (hH_bdd : ∀ H ∈ Hset, ∀ y, |wealth val H y| ≤ B)
    (hΛ : 0 < Λ) (hε0 : 0 < ε) (hε2 : ε ≤ 2)
    {K : ℕ} (hK_pos : 1 ≤ K)
    (hK : 16 * (max 1 (Λ * B)) ^ 2 * Real.log (Fintype.card (Path G n) : ℝ) / ε ^ 2 ≤ (K : ℝ)) :
    (∃ ν : FiniteProbSpace (Path G n),
      (∀ f ∈ Fset, |μ.expect f - ν.expect f| ≤ ε) ∧
      (∀ H ∈ Hset, ν.expect (wealth val H) ≤ ε / Λ)) ∨
    (∃ (isType1 : Fin K → Bool) (fSeq : Fin K → Path G n → ℝ) (HSeq : Fin K → TradingStrategy G n),
      (∀ k : Fin K, isType1 k = true → fSeq k ∈ Fset ∨ (fun y => -fSeq k y) ∈ Fset) ∧
      (∀ k : Fin K, isType1 k = false → HSeq k ∈ Hset) ∧
      let fbar : Path G n → ℝ := fun y => ((1 : ℝ) / (K : ℝ)) * ∑ k : Fin K, if isType1 k then fSeq k y else 0
      let cstar : ℝ := μ.expect fbar - ε / 2
      let Hstar : TradingStrategy G n :=
        TradingStrategy.linComb (fun k => if isType1 k then 0 else Λ / (K : ℝ)) HSeq
      (∀ y : Path G n, fbar y < cstar + wealth val Hstar y) ∧
      (∀ y : Path G n, -2 + ε / 2 < wealth val Hstar y) ∧
      (∀ y : Path G n, |wealth val Hstar y| ≤ Λ * B) ∧
      ε / 2 < μ.expect (wealth val Hstar)) := by
  by_cases hgood : ∃ ν : FiniteProbSpace (Path G n),
      (∀ f ∈ Fset, |μ.expect f - ν.expect f| ≤ ε) ∧
      (∀ H ∈ Hset, ν.expect (wealth val H) ≤ ε / Λ)
  · exact Or.inl hgood
  · right
    let M_loss : ℝ := max 1 (Λ * B)
    have hM_ge1 : 1 ≤ M_loss := le_max_left _ _
    have hM_geΛB : Λ * B ≤ M_loss := le_max_right _ _
    have hM_pos : 0 < M_loss := lt_of_lt_of_le zero_lt_one hM_ge1
    let η : ℝ := ε / (4 * M_loss ^ 2)
    have hη0 : 0 < η := div_pos hε0 (by positivity)
    have hη_hi : η ≤ 1 / (2 * M_loss) := by
      dsimp only [η]
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 4 * M_loss ^ 2) (by positivity : (0 : ℝ) < 2 * M_loss)]
      nlinarith
    -- For every distribution `ν`, `¬ hgood` yields either a Type-1 test or a Type-2 strategy!
    have horacle : ∀ ν : FiniteProbSpace (Path G n),
        ∃ (b : Bool) (f : Path G n → ℝ) (H : TradingStrategy G n),
          (b = true → (f ∈ Fset ∨ (fun y => -f y) ∈ Fset) ∧
            (∀ y, |f y| ≤ 1) ∧ ε < μ.expect f - ν.expect f) ∧
          (b = false → H ∈ Hset ∧ (∀ y, |wealth val H y| ≤ B) ∧ ε < Λ * ν.expect (wealth val H)) := by
      intro ν
      have hfail : ¬ ((∀ f ∈ Fset, |μ.expect f - ν.expect f| ≤ ε) ∧
          (∀ H ∈ Hset, ν.expect (wealth val H) ≤ ε / Λ)) := fun h => hgood ⟨ν, h⟩
      by_cases hF : ∀ f ∈ Fset, |μ.expect f - ν.expect f| ≤ ε
      · have hH : ¬ ∀ H ∈ Hset, ν.expect (wealth val H) ≤ ε / Λ := fun h => hfail ⟨hF, h⟩
        push Not at hH
        rcases hH with ⟨H, hH_mem, hH_gt⟩
        refine ⟨false, fun _ => 0, H, ⟨(fun h => by cases h), fun _ => ⟨hH_mem, hH_bdd H hH_mem, ?_⟩⟩⟩
        have := (div_lt_iff₀ hΛ).mp hH_gt
        linarith
      · push Not at hF
        rcases hF with ⟨f₀, hf₀_mem, hf₀_gt⟩
        by_cases hsign : 0 ≤ μ.expect f₀ - ν.expect f₀
        · rw [abs_of_nonneg hsign] at hf₀_gt
          exact ⟨true, f₀, TradingStrategy.zero,
            fun _ => ⟨Or.inl hf₀_mem, hF_bdd f₀ hf₀_mem, hf₀_gt⟩, fun h => by cases h⟩
        · rw [abs_of_neg (lt_of_not_ge hsign)] at hf₀_gt
          let f₁ : Path G n → ℝ := fun y => -f₀ y
          have hf₁_neg : (fun y => -f₁ y) = f₀ := by funext y; simp [f₁]
          have hf₁_bdd : ∀ y, |f₁ y| ≤ 1 := fun y => by
            dsimp only [f₁]; rw [abs_neg]; exact hF_bdd f₀ hf₀_mem y
          have hf₁_gt : ε < μ.expect f₁ - ν.expect f₁ := by
            dsimp only [f₁]; rw [μ.expect_neg, ν.expect_neg]; linarith
          exact ⟨true, f₁, TradingStrategy.zero,
            fun _ => ⟨Or.inr (hf₁_neg ▸ hf₀_mem), hf₁_bdd, hf₁_gt⟩, fun h => by cases h⟩
    -- Build the `K`-round MWU sequence of unnormalized weights `w_k : Path G n → ℝ` via `Nat.rec`!
    -- Maintain cumulative loss `cumLoss_k : Path G n → ℝ` so round `k` uses `ν_k ∝ exp(-η * cumLoss_k)`.
    let lawOfCum : (Path G n → ℝ) → FiniteProbSpace (Path G n) := fun L =>
      let Z : ℝ := ∑ y : Path G n, Real.exp (-η * L y)
      have hZ_pos : 0 < Z := Finset.sum_pos (fun y _ => Real.exp_pos _) Finset.univ_nonempty
      { prob := fun y => Real.exp (-η * L y) / Z
        prob_nonneg := fun y => div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hZ_pos)
        prob_sum := by rw [← Finset.sum_div]; exact div_self (ne_of_gt hZ_pos) }
    let stepCum : (Path G n → ℝ) → (Bool × (Path G n → ℝ) × TradingStrategy G n × (Path G n → ℝ)) :=
      fun L =>
        let ν := lawOfCum L
        let b := Classical.choose (horacle ν)
        let f := Classical.choose (Classical.choose_spec (horacle ν))
        let H := Classical.choose (Classical.choose_spec (Classical.choose_spec (horacle ν)))
        let ell : Path G n → ℝ := fun y => if b = true then -f y else Λ * wealth val H y
        (b, f, H, fun y => L y + ell y)
    let cumSeq : ℕ → Path G n → ℝ :=
      fun t => Nat.rec (fun _ => (0 : ℝ)) (fun _ prev => (stepCum prev).2.2.2) t
    let bSeq : Fin K → Bool := fun k => (stepCum (cumSeq k.val)).1
    let fSeq : Fin K → Path G n → ℝ := fun k => (stepCum (cumSeq k.val)).2.1
    let HSeq : Fin K → TradingStrategy G n := fun k => (stepCum (cumSeq k.val)).2.2.1
    let loss : Fin K → Path G n → ℝ := fun k y =>
      if bSeq k = true then -(fSeq k y) else Λ * wealth val (HSeq k) y
    have hstep_spec : ∀ k : Fin K,
        (bSeq k = true → (fSeq k ∈ Fset ∨ (fun y => -fSeq k y) ∈ Fset) ∧
          (∀ y, |fSeq k y| ≤ 1) ∧ ε < μ.expect (fSeq k) - (lawOfCum (cumSeq k.val)).expect (fSeq k)) ∧
        (bSeq k = false → HSeq k ∈ Hset ∧ (∀ y, |wealth val (HSeq k) y| ≤ B) ∧
          ε < Λ * (lawOfCum (cumSeq k.val)).expect (wealth val (HSeq k))) := by
      intro k
      exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (horacle (lawOfCum (cumSeq k.val)))))
    -- Verify `cumSeq k y = ∑ j < k, loss j y` for every `k ≤ K`!
    have hcum_eq : ∀ k : ℕ, k ≤ K → ∀ y : Path G n,
        cumSeq k y = ∑ j : Fin K, if j.val < k then loss j y else 0 := by
      intro k
      induction k with
      | zero => intro _ y; simp [cumSeq]
      | succ k ih =>
        intro hk y
        have hk_lt : k < K := by omega
        let kf : Fin K := ⟨k, hk_lt⟩
        have hrec : cumSeq (k + 1) y = cumSeq k y + loss kf y := rfl
        rw [hrec, ih (by omega) y]
        rw [← Finset.sum_erase_add (s := Finset.univ)
          (f := fun j : Fin K => if j.val < k + 1 then loss j y else 0) (Finset.mem_univ kf)]
        rw [← Finset.sum_erase_add (s := Finset.univ)
          (f := fun j : Fin K => if j.val < k then loss j y else 0) (Finset.mem_univ kf)]
        have h1 : kf.val < k + 1 := Nat.lt_succ_self k
        have h2 : ¬ (kf.val < k) := lt_irrefl k
        simp only [h1, h2, ↓reduceIte, add_zero]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j.val ≠ k := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        have hiff : j.val < k + 1 ↔ j.val < k := by omega
        by_cases h : j.val < k
        · simp [h, hiff.mpr h]
        · simp [h, mt hiff.mp h]
    -- Hence `lawOfCum (cumSeq k.val)` is IDENTICAL to `mwuProb η loss k.val`!
    have hlaw_eq : ∀ k : Fin K, lawOfCum (cumSeq k.val) = mwuProb η loss k.val := by
      intro k
      have hprob_eq : ∀ y, (lawOfCum (cumSeq k.val)).prob y = (mwuProb η loss k.val).prob y := by
        intro y
        dsimp only [lawOfCum, mwuProb, mwuZ, mwuWeight]
        have hfn : ∀ y', cumSeq k.val y' = ∑ j : Fin K, if j.val < k.val then loss j y' else 0 :=
          hcum_eq k.val (Nat.le_of_lt k.isLt)
        simp_rw [hfn]
      cases h1 : lawOfCum (cumSeq k.val) with
      | mk p1 _ _ =>
        cases h2 : mwuProb η loss k.val with
        | mk p2 _ _ =>
          have hp : p1 = p2 := funext fun y => by
            have := hprob_eq y; rw [h1, h2] at this; exact this
          subst hp; rfl
    -- Verify `|loss k y| ≤ M_loss`
    have hloss_bdd : ∀ k y, |loss k y| ≤ M_loss := by
      intro k y
      dsimp only [loss]
      cases hb : bSeq k
      · simp only [Bool.false_eq_true, ↓reduceIte, abs_mul, abs_of_pos hΛ]
        have hwb := (hstep_spec k).2 hb
        exact le_trans (mul_le_mul_of_nonneg_left (hwb.2.1 y) (le_of_lt hΛ)) hM_geΛB
      · simp only [↓reduceIte, abs_neg]
        have hfb := (hstep_spec k).1 hb
        exact le_trans (hfb.2.1 y) hM_ge1
    -- Define the `K`-sparse witnesses
    let fbar : Path G n → ℝ := fun y => ((1 : ℝ) / (K : ℝ)) * ∑ k : Fin K, if bSeq k then fSeq k y else 0
    let cstar : ℝ := μ.expect fbar - ε / 2
    let Hstar : TradingStrategy G n :=
      TradingStrategy.linComb (fun k => if bSeq k then 0 else Λ / (K : ℝ)) HSeq
    have hK_pos_real : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
    -- Average expected loss exceeds `ε - E_μ[fbar]`
    have havg_gt : ε - μ.expect fbar <
        ((1 : ℝ) / (K : ℝ)) * ∑ k : Fin K, (mwuProb η loss k.val).expect (loss k) := by
      have hterm : ∀ k : Fin K,
          ε - (if bSeq k then μ.expect (fSeq k) else 0) < (mwuProb η loss k.val).expect (loss k) := by
        intro k
        rw [← hlaw_eq k]
        cases hb : bSeq k
        · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
          have hloss_eq : loss k = fun y => Λ * wealth val (HSeq k) y := by
            funext y; simp [loss, hb]
          rw [hloss_eq, (lawOfCum (cumSeq k.val)).expect_const_mul]
          exact ((hstep_spec k).2 hb).2.2
        · simp only [↓reduceIte]
          have hloss_eq : loss k = fun y => -fSeq k y := by
            funext y; simp [loss, hb]
          rw [hloss_eq, (lawOfCum (cumSeq k.val)).expect_neg]
          linarith [((hstep_spec k).1 hb).2.2]
      have hsum_gt :
          ∑ k : Fin K, (ε - (if bSeq k then μ.expect (fSeq k) else 0)) <
            ∑ k : Fin K, (mwuProb η loss k.val).expect (loss k) :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK_pos))
          fun k _ => hterm k
      have hlhs_eq :
          ((1 : ℝ) / (K : ℝ)) * ∑ k : Fin K, (ε - (if bSeq k then μ.expect (fSeq k) else 0)) =
            ε - μ.expect fbar := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hfbar_exp : μ.expect fbar =
            ((1 : ℝ) / (K : ℝ)) * ∑ k : Fin K, (if bSeq k then μ.expect (fSeq k) else 0) := by
          unfold fbar
          rw [μ.expect_const_mul, μ.expect_sum]
          congr 1; refine Finset.sum_congr rfl fun k _ => ?_
          cases bSeq k
          · simp [μ.expect_const]
          · simp
        rw [hfbar_exp]
        field_simp [ne_of_gt hK_pos_real]
      rw [← hlhs_eq]
      exact mul_lt_mul_of_pos_left hsum_gt (by positivity)
    -- Regret error bound: `η * M_loss^2 + log |Path G n| / (η * K) ≤ ε / 2`
    have hreg_le : η * M_loss ^ 2 + Real.log (Fintype.card (Path G n) : ℝ) / (η * (K : ℝ)) ≤ ε / 2 := by
      have ht1 : η * M_loss ^ 2 = ε / 4 := by
        dsimp only [η]; field_simp [ne_of_gt hM_pos]
      have ht2 : Real.log (Fintype.card (Path G n) : ℝ) / (η * (K : ℝ)) ≤ ε / 4 := by
        have hηK_pos : 0 < η * (K : ℝ) := mul_pos hη0 hK_pos_real
        rw [div_le_iff₀ hηK_pos]
        have hK_mul : 16 * M_loss ^ 2 * Real.log (Fintype.card (Path G n) : ℝ) ≤ (K : ℝ) * ε ^ 2 :=
          (div_le_iff₀ (sq_pos_of_pos hε0)).mp hK
        have hmul_eq : ε / 4 * (η * (K : ℝ)) = (K : ℝ) * ε ^ 2 / (16 * M_loss ^ 2) := by
          dsimp only [η]; field_simp [ne_of_gt hM_pos]; ring
        rw [hmul_eq, le_div_iff₀ (by positivity : (0 : ℝ) < 16 * M_loss ^ 2)]
        linarith
      linarith
    -- Pointwise average loss identity: `(1 / K) ∑_k loss k y = -fbar y + wealth val Hstar y`
    have hloss_avg : ∀ y : Path G n,
        ((1 : ℝ) / (K : ℝ)) * ∑ k : Fin K, loss k y = -fbar y + wealth val Hstar y := by
      intro y
      dsimp only [fbar, Hstar]
      rw [wealth_linComb, ← neg_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [loss]
      cases bSeq k
      · simp only [Bool.false_eq_true, ↓reduceIte]; ring
      · simp only [↓reduceIte]; ring
    -- Strict superhedging everywhere via `mwu_regret_bound`!
    have hsuper : ∀ y : Path G n, fbar y < cstar + wealth val Hstar y := by
      intro y
      have hreg := mwu_regret_bound hK_pos hM_pos hη0 hη_hi loss hloss_bdd y
      rw [hloss_avg y] at hreg
      dsimp only [cstar]
      linarith
    -- Bounds `|fbar y| ≤ 1`, `|E_μ[fbar]| ≤ 1`, `|wealth val Hstar y| ≤ Λ * B`
    have hfbar_bdd : ∀ y : Path G n, |fbar y| ≤ 1 := by
      intro y
      dsimp only [fbar]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (K : ℝ))]
      have hsum_abs : |∑ k : Fin K, if bSeq k then fSeq k y else 0| ≤ (K : ℝ) := by
        calc
          |∑ k : Fin K, if bSeq k then fSeq k y else 0|
              ≤ ∑ k : Fin K, |if bSeq k then fSeq k y else 0| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k : Fin K, (1 : ℝ) := by
                refine Finset.sum_le_sum fun k _ => ?_
                cases hb : bSeq k
                · simp only [Bool.false_eq_true, ↓reduceIte, abs_zero]; norm_num
                · simp only [↓reduceIte]; exact ((hstep_spec k).1 hb).2.1 y
          _ = (K : ℝ) := by simp
      calc
        1 / (K : ℝ) * |∑ k : Fin K, if bSeq k then fSeq k y else 0|
            ≤ 1 / (K : ℝ) * (K : ℝ) := mul_le_mul_of_nonneg_left hsum_abs (by positivity)
        _ = 1 := one_div_mul_cancel (ne_of_gt hK_pos_real)
    have hEfbar_le : μ.expect fbar ≤ 1 := by
      calc
        μ.expect fbar ≤ μ.expect (fun _ => (1 : ℝ)) := μ.expect_mono fun y => (abs_le.mp (hfbar_bdd y)).2
        _ = 1 := μ.expect_const 1
    have hfloor : ∀ y : Path G n, -2 + ε / 2 < wealth val Hstar y := by
      intro y
      have h1 := hsuper y
      have h2 := (abs_le.mp (hfbar_bdd y)).1
      dsimp only [cstar] at h1
      linarith
    have hwealth_bdd : ∀ y : Path G n, |wealth val Hstar y| ≤ Λ * B := by
      intro y
      dsimp only [Hstar]
      rw [wealth_linComb]
      calc
        |∑ k : Fin K, (if bSeq k then 0 else Λ / (K : ℝ)) * wealth val (HSeq k) y|
            ≤ ∑ k : Fin K, |(if bSeq k then 0 else Λ / (K : ℝ)) * wealth val (HSeq k) y| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin K, (Λ / (K : ℝ)) * B := by
              refine Finset.sum_le_sum fun k _ => ?_
              cases hb : bSeq k
              · simp only [Bool.false_eq_true, ↓reduceIte, abs_mul, abs_of_pos (div_pos hΛ hK_pos_real)]
                exact mul_le_mul_of_nonneg_left (((hstep_spec k).2 hb).2.1 y)
                  (le_of_lt (div_pos hΛ hK_pos_real))
              · simp only [↓reduceIte, zero_mul, abs_zero]; positivity
        _ = (K : ℝ) * ((Λ / (K : ℝ)) * B) := by simp
        _ = Λ * B := by field_simp [ne_of_gt hK_pos_real]
    have hprofit : ε / 2 < μ.expect (wealth val Hstar) := by
      have hstrict : μ.expect fbar < μ.expect (fun y => cstar + wealth val Hstar y) := by
        unfold FiniteProbSpace.expect
        have hpos_sum : ∃ y : Path G n, 0 < μ.prob y := by
          by_contra hall
          push Not at hall
          have h0 : ∑ y : Path G n, μ.prob y ≤ 0 := Finset.sum_nonpos fun y _ => hall y
          linarith [μ.prob_sum]
        rcases hpos_sum with ⟨y₀, hy₀⟩
        refine Finset.sum_lt_sum (fun y _ => mul_le_mul_of_nonneg_left (le_of_lt (hsuper y)) (μ.prob_nonneg y))
          ⟨y₀, Finset.mem_univ y₀, mul_lt_mul_of_pos_left (hsuper y₀) hy₀⟩
      rw [μ.expect_add, μ.expect_const] at hstrict
      dsimp only [cstar] at hstrict
      linarith
    exact ⟨bSeq, fSeq, HSeq,
      fun k hk => ((hstep_spec k).1 hk).1,
      fun k hk => ((hstep_spec k).2 hk).1,
      hsuper, hfloor, hwealth_bdd, hprofit⟩

omit [Nonempty G] in
/-- **OP3' — Theorem P3.2 (Part 3: Exact Soundness Converse)**:
If a `K`-sparse witness `(isType1, fSeq, HSeq)` strictly superhedges `fbar` with `cstar = E_μ[fbar] - ε / 2`,
then NO law `ν` can simultaneously satisfy `|E_μ[f] - E_ν[f]| ≤ ε₁` on `Fset` and
`E_ν[wealth val H] ≤ γ₁` on `Hset` whenever `max ε₁ (Λ * γ₁) ≤ ε / 2` (in particular whenever
`ε₁ + Λ * γ₁ ≤ ε / 2`). For any exact martingale law `ν` (`IsMartingaleLaw val ν`), `γ₁ = 0`,
so NO martingale law can match `μ` within `ε / 2` on `Fset`! -/
theorem computational_superhedging_soundness (val : G → ℝ)
    (μ ν : FiniteProbSpace (Path G n))
    (Fset : Set (Path G n → ℝ)) (Hset : Set (TradingStrategy G n))
    {Λ ε ε₁ γ₁ : ℝ} (hΛ : 0 < Λ)
    {K : ℕ} (hK_pos : 1 ≤ K)
    (isType1 : Fin K → Bool) (fSeq : Fin K → Path G n → ℝ) (HSeq : Fin K → TradingStrategy G n)
    (hf : ∀ k : Fin K, isType1 k = true → fSeq k ∈ Fset ∨ (fun y => -fSeq k y) ∈ Fset)
    (hH : ∀ k : Fin K, isType1 k = false → HSeq k ∈ Hset)
    (hsuper : ∀ y : Path G n,
      (((1 : ℝ) / (K : ℝ)) * ∑ k : Fin K, if isType1 k then fSeq k y else 0) <
      (μ.expect (fun y' => ((1 : ℝ) / (K : ℝ)) * ∑ k : Fin K, if isType1 k then fSeq k y' else 0) - ε / 2) +
      wealth val (TradingStrategy.linComb (fun k => if isType1 k then 0 else Λ / (K : ℝ)) HSeq) y)
    (hpassF : ∀ f ∈ Fset, |μ.expect f - ν.expect f| ≤ ε₁)
    (hpassH : ∀ H ∈ Hset, ν.expect (wealth val H) ≤ γ₁) :
    ε / 2 < max ε₁ (Λ * γ₁) := by
  let fbar : Path G n → ℝ := fun y => ((1 : ℝ) / (K : ℝ)) * ∑ k : Fin K, if isType1 k then fSeq k y else 0
  let Hstar : TradingStrategy G n :=
    TradingStrategy.linComb (fun k => if isType1 k then 0 else Λ / (K : ℝ)) HSeq
  have hK_pos_real : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hstrict : ν.expect fbar < (μ.expect fbar - ε / 2) + ν.expect (wealth val Hstar) := by
    have hpos_sum : ∃ y : Path G n, 0 < ν.prob y := by
      by_contra hall
      push Not at hall
      have h0 : ∑ y : Path G n, ν.prob y ≤ 0 := Finset.sum_nonpos fun y _ => hall y
      linarith [ν.prob_sum]
    rcases hpos_sum with ⟨y₀, hy₀⟩
    have hlt : ν.expect fbar < ν.expect (fun y => (μ.expect fbar - ε / 2) + wealth val Hstar y) := by
      unfold FiniteProbSpace.expect
      refine Finset.sum_lt_sum (fun y _ => mul_le_mul_of_nonneg_left (le_of_lt (hsuper y)) (ν.prob_nonneg y))
        ⟨y₀, Finset.mem_univ y₀, mul_lt_mul_of_pos_left (hsuper y₀) hy₀⟩
    rwa [ν.expect_add, ν.expect_const] at hlt
  have hcomb :
      (μ.expect fbar - ν.expect fbar) + ν.expect (wealth val Hstar) ≤ max ε₁ (Λ * γ₁) := by
    have hF_exp : μ.expect fbar - ν.expect fbar =
        ((1 : ℝ) / (K : ℝ)) * ∑ k : Fin K, if isType1 k then μ.expect (fSeq k) - ν.expect (fSeq k) else 0 := by
      dsimp only [fbar]
      rw [μ.expect_const_mul, ν.expect_const_mul, ← mul_sub, μ.expect_sum, ν.expect_sum,
        ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      cases isType1 k
      · simp [μ.expect_const, ν.expect_const]
      · simp
    have hH_exp : ν.expect (wealth val Hstar) =
        ((1 : ℝ) / (K : ℝ)) * ∑ k : Fin K, if isType1 k then 0 else Λ * ν.expect (wealth val (HSeq k)) := by
      have hfn : wealth val Hstar = fun y => ∑ k : Fin K,
          (if isType1 k then 0 else Λ / (K : ℝ)) * wealth val (HSeq k) y := funext fun y => wealth_linComb val _ HSeq y
      rw [hfn, ν.expect_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ν.expect_const_mul]
      cases isType1 k
      · simp only [Bool.false_eq_true, ↓reduceIte]; ring
      · simp only [↓reduceIte, zero_mul, mul_zero]
    rw [hF_exp, hH_exp, ← mul_add, ← Finset.sum_add_distrib]
    calc
      1 / (K : ℝ) * ∑ k : Fin K,
          ((if isType1 k then μ.expect (fSeq k) - ν.expect (fSeq k) else 0) +
           (if isType1 k then 0 else Λ * ν.expect (wealth val (HSeq k))))
          ≤ 1 / (K : ℝ) * ∑ _k : Fin K, max ε₁ (Λ * γ₁) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
            cases hb : isType1 k
            · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
              exact le_trans (mul_le_mul_of_nonneg_left (hpassH _ (hH k hb)) (le_of_lt hΛ)) (le_max_right _ _)
            · simp only [↓reduceIte, add_zero]
              refine le_trans ?_ (le_max_left _ _)
              rcases hf k hb with hmem | hmem
              · exact (abs_le.mp (hpassF _ hmem)).2
              · have hneg := hpassF _ hmem
                rw [μ.expect_neg, ν.expect_neg] at hneg
                have heq : -μ.expect (fSeq k) - -ν.expect (fSeq k) = -(μ.expect (fSeq k) - ν.expect (fSeq k)) := by ring
                rw [heq, abs_neg] at hneg
                exact (abs_le.mp hneg).2
      _ = 1 / (K : ℝ) * ((K : ℝ) * max ε₁ (Λ * γ₁)) := by simp
      _ = max ε₁ (Λ * γ₁) := by field_simp [ne_of_gt hK_pos_real]
  linarith

/-- Uniform mixture `(1 / K) ∑_{k < K} ν_k` of `K ≥ 1` probability laws. -/
noncomputable def avgLaw {Ω : Type*} [Fintype Ω] {K : ℕ} (hK : 1 ≤ K)
    (νSeq : Fin K → FiniteProbSpace Ω) : FiniteProbSpace Ω where
  prob ω := ((1 : ℝ) / (K : ℝ)) * ∑ k : Fin K, (νSeq k).prob ω
  prob_nonneg ω := mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => (νSeq k).prob_nonneg ω)
  prob_sum := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [fun k => (νSeq k).prob_sum]
    simp [ne_of_gt hK_pos]

lemma avgLaw_expect {Ω : Type*} [Fintype Ω] {K : ℕ} (hK : 1 ≤ K)
    (νSeq : Fin K → FiniteProbSpace Ω) (f : Ω → ℝ) :
    (avgLaw hK νSeq).expect f = ((1 : ℝ) / (K : ℝ)) * ∑ k : Fin K, (νSeq k).expect f := by
  unfold FiniteProbSpace.expect avgLaw
  simp_rw [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]

omit [Nonempty G] in
/-- Any uniform mixture of exact martingale laws is itself an EXACT martingale law! -/
theorem avgLaw_isMartingaleLaw (val : G → ℝ) {K : ℕ} (hK : 1 ≤ K)
    (νSeq : Fin K → FiniteProbSpace (Path G n))
    (hν : ∀ k : Fin K, IsMartingaleLaw val (νSeq k)) :
    IsMartingaleLaw val (avgLaw hK νSeq) := by
  refine ⟨coordProcess_adapted val, fun t A hA => ?_⟩
  rw [avgLaw_expect]
  have hzero : ∀ k : Fin K,
      (νSeq k).expect (fun y => ind A y * (coordProcess val t.succ y - coordProcess val t.castSucc y)) = 0 :=
    fun k => (hν k).2 t A hA
  simp [hzero]

/-- **OP3' — Theorem P3.3 (Constructive Finite-`F` Sparse-Martingale Dichotomy)**:
For any finite nonempty test family `fFam : Fin m → Path G n → ℝ` bounded in `[-1, 1]` (`m ≥ 1`),
`ε ∈ (0, 2]`, `K ≥ 256 * log(2 m) / ε^2`, and an approximate martingale-maximization oracle
returning `ν ∈ P_mart` within `ε / 4` of `π_sup(fbar)` on mixtures `fbar ∈ conv(±fFam)`:
MWU over `±fFam` in `K` rounds constructively produces EITHER:
1. An explicit `K`-sparse uniform mixture `avgLaw hK νSeq` of exact martingale laws (`IsMartingaleLaw val`)
   matching `μ` to within `ε` on EVERY `fFam i`; OR
2. A limited-liability predictable trading strategy `Hstar` (`∀ y, -2 ≤ wealth val Hstar y`)
   earning expected profit `ε / 2 < E_μ[wealth val Hstar]`. -/
theorem sparse_martingale_dichotomy (val : G → ℝ)
    (μ : FiniteProbSpace (Path G n))
    {m : ℕ} (hm : 1 ≤ m) (fFam : Fin m → Path G n → ℝ) (hf_bdd : ∀ i y, |fFam i y| ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 2)
    {K : ℕ} (hK_pos : 1 ≤ K)
    (hK : 256 * Real.log (2 * (m : ℝ)) / ε ^ 2 ≤ (K : ℝ))
    (horacle : ∀ p : FiniteProbSpace (Fin m × Bool),
      let fmix : Path G n → ℝ := fun y =>
        p.expect (fun ib => if ib.2 then fFam ib.1 y else -fFam ib.1 y)
      ∃ ν : FiniteProbSpace (Path G n),
        IsMartingaleLaw val ν ∧ superhedgePrice val fmix - ε / 4 ≤ ν.expect fmix) :
    (∃ νSeq : Fin K → FiniteProbSpace (Path G n),
      (∀ k : Fin K, IsMartingaleLaw val (νSeq k)) ∧
      (∀ i : Fin m, |μ.expect (fFam i) - (avgLaw hK_pos νSeq).expect (fFam i)| ≤ ε)) ∨
    (∃ Hstar : TradingStrategy G n,
      (∀ y : Path G n, -2 ≤ wealth val Hstar y) ∧
      ε / 2 < μ.expect (wealth val Hstar)) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  let signedF : Fin m × Bool → Path G n → ℝ := fun ib y =>
    if ib.2 then fFam ib.1 y else -fFam ib.1 y
  have hsigned_bdd : ∀ ib y, |signedF ib y| ≤ 1 := by
    intro ⟨i, b⟩ y; cases b <;> simp [signedF, hf_bdd i y]
  let η : ℝ := ε / 32
  have hη0 : 0 < η := by dsimp only [η]; linarith
  have hη_hi : η ≤ 1 / (2 * 2) := by dsimp only [η]; linarith
  -- Build `K`-round MWU over `α = Fin m × Bool` via `Nat.rec` on cumulative loss `L : Fin m × Bool → ℝ`
  let probOfCum : (Fin m × Bool → ℝ) → FiniteProbSpace (Fin m × Bool) := fun L =>
    let Z : ℝ := ∑ ib : Fin m × Bool, Real.exp (-η * L ib)
    have hZ_pos : 0 < Z := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
    { prob := fun ib => Real.exp (-η * L ib) / Z
      prob_nonneg := fun ib => div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hZ_pos)
      prob_sum := by rw [← Finset.sum_div]; exact div_self (ne_of_gt hZ_pos) }
  let stepP : (Fin m × Bool → ℝ) → FiniteProbSpace (Path G n) × (Fin m × Bool → ℝ) := fun L =>
    let p := probOfCum L
    let ν := Classical.choose (horacle p)
    let ell : Fin m × Bool → ℝ := fun ib => -(μ.expect (signedF ib) - ν.expect (signedF ib))
    (ν, fun ib => L ib + ell ib)
  let cumSeq : ℕ → Fin m × Bool → ℝ :=
    fun t => Nat.rec (fun _ => (0 : ℝ)) (fun _ prev => (stepP prev).2) t
  let νSeq : Fin K → FiniteProbSpace (Path G n) := fun k => (stepP (cumSeq k.val)).1
  let loss : Fin K → Fin m × Bool → ℝ := fun k ib =>
    -(μ.expect (signedF ib) - (νSeq k).expect (signedF ib))
  have hν_spec : ∀ k : Fin K,
      let p := probOfCum (cumSeq k.val)
      let fmix : Path G n → ℝ := fun y => p.expect (fun ib => signedF ib y)
      IsMartingaleLaw val (νSeq k) ∧ superhedgePrice val fmix - ε / 4 ≤ (νSeq k).expect fmix :=
    fun k => Classical.choose_spec (horacle (probOfCum (cumSeq k.val)))
  -- Check if any round `k` triggers the halt condition `E_μ[fmix_k] - E_{ν_k}[fmix_k] > (3 / 4) * ε`!
  by_cases hhalt : ∃ k : Fin K,
      let p := probOfCum (cumSeq k.val)
      let fmix : Path G n → ℝ := fun y => p.expect (fun ib => signedF ib y)
      3 / 4 * ε < μ.expect fmix - (νSeq k).expect fmix
  · -- Case 2: Limited-liability superhedging profit witness via `limited_liability_trading_extraction`!
    right
    rcases hhalt with ⟨k, hgt⟩
    dsimp only at hgt
    let p := probOfCum (cumSeq k.val)
    let fmix : Path G n → ℝ := fun y => p.expect (fun ib => signedF ib y)
    have hfmix_bdd : ∀ y, |fmix y| ≤ 1 := by
      intro y
      calc
        |fmix y| ≤ p.expect (fun ib => |signedF ib y|) := p.abs_expect_le_expect_abs _
        _ ≤ p.expect (fun _ => (1 : ℝ)) := p.expect_mono fun ib => hsigned_bdd ib y
        _ = 1 := p.expect_const 1
    have horac := (hν_spec k).2
    have hgap : ε / 2 < μ.expect fmix - superhedgePrice val fmix := by linarith
    exact limited_liability_trading_extraction val μ hfmix_bdd (by linarith) hgap
  · -- Case 1: All `K` rounds stay `≤ (3 / 4) * ε`, so `avgLaw hK_pos νSeq` matches `μ` within `ε`!
    left
    push Not at hhalt
    -- Verify `cumSeq k ib = ∑ j < k, loss j ib`
    have hcum_eq : ∀ k : ℕ, k ≤ K → ∀ ib : Fin m × Bool,
        cumSeq k ib = ∑ j : Fin K, if j.val < k then loss j ib else 0 := by
      intro k
      induction k with
      | zero => intro _ ib; simp [cumSeq]
      | succ k ih =>
        intro hk ib
        have hk_lt : k < K := by omega
        let kf : Fin K := ⟨k, hk_lt⟩
        have hrec : cumSeq (k + 1) ib = cumSeq k ib + loss kf ib := rfl
        rw [hrec, ih (by omega) ib]
        rw [← Finset.sum_erase_add (s := Finset.univ)
          (f := fun j : Fin K => if j.val < k + 1 then loss j ib else 0) (Finset.mem_univ kf)]
        rw [← Finset.sum_erase_add (s := Finset.univ)
          (f := fun j : Fin K => if j.val < k then loss j ib else 0) (Finset.mem_univ kf)]
        have h1 : kf.val < k + 1 := Nat.lt_succ_self k
        have h2 : ¬ (kf.val < k) := lt_irrefl k
        simp only [h1, h2, ↓reduceIte, add_zero]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j.val ≠ k := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        have hiff : j.val < k + 1 ↔ j.val < k := by omega
        by_cases h : j.val < k
        · simp [h, hiff.mpr h]
        · simp [h, mt hiff.mp h]
    have hprob_eq : ∀ k : Fin K, probOfCum (cumSeq k.val) = mwuProb η loss k.val := by
      intro k
      have hp_eq : ∀ ib, (probOfCum (cumSeq k.val)).prob ib = (mwuProb η loss k.val).prob ib := by
        intro ib
        dsimp only [probOfCum, mwuProb, mwuZ, mwuWeight]
        have hfn := hcum_eq k.val (Nat.le_of_lt k.isLt)
        simp_rw [hfn]
      cases h1 : probOfCum (cumSeq k.val) with
      | mk p1 _ _ =>
        cases h2 : mwuProb η loss k.val with
        | mk p2 _ _ =>
          have hp : p1 = p2 := funext fun ib => by
            have := hp_eq ib; rw [h1, h2] at this; exact this
          subst hp; rfl
    have hloss_bdd : ∀ k ib, |loss k ib| ≤ 2 := by
      intro k ib
      dsimp only [loss]
      rw [abs_neg]
      have hμ_abs : |μ.expect (signedF ib)| ≤ 1 := by
        calc
          |μ.expect (signedF ib)| ≤ μ.expect (fun y => |signedF ib y|) := μ.abs_expect_le_expect_abs _
          _ ≤ μ.expect (fun _ => (1 : ℝ)) := μ.expect_mono fun y => hsigned_bdd ib y
          _ = 1 := μ.expect_const 1
      have hν_abs : |(νSeq k).expect (signedF ib)| ≤ 1 := by
        calc
          |(νSeq k).expect (signedF ib)| ≤ (νSeq k).expect (fun y => |signedF ib y|) :=
            (νSeq k).abs_expect_le_expect_abs _
          _ ≤ (νSeq k).expect (fun _ => (1 : ℝ)) := (νSeq k).expect_mono fun y => hsigned_bdd ib y
          _ = 1 := (νSeq k).expect_const 1
      linarith [abs_sub (μ.expect (signedF ib)) ((νSeq k).expect (signedF ib))]
    -- Per-round expected loss `E_{p_k}[loss k] = -(E_μ[fmix_k] - E_{ν_k}[fmix_k]) ≥ -(3 / 4) * ε`
    have hround_ge : ∀ k : Fin K, -(3 / 4 * ε) ≤ (mwuProb η loss k.val).expect (loss k) := by
      intro k
      rw [← hprob_eq k]
      let p := probOfCum (cumSeq k.val)
      have hswap : p.expect (loss k) =
          -(μ.expect (fun y => p.expect (fun ib => signedF ib y)) -
            (νSeq k).expect (fun y => p.expect (fun ib => signedF ib y))) := by
        unfold FiniteProbSpace.expect
        have h1 : ∑ y : Path G n, μ.prob y * ∑ ib : Fin m × Bool, p.prob ib * signedF ib y =
            ∑ ib : Fin m × Bool, p.prob ib * ∑ y : Path G n, μ.prob y * signedF ib y := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ib _ => Finset.sum_congr rfl fun y _ => by ring
        have h2 : ∑ y : Path G n, (νSeq k).prob y * ∑ ib : Fin m × Bool, p.prob ib * signedF ib y =
            ∑ ib : Fin m × Bool, p.prob ib * ∑ y : Path G n, (νSeq k).prob y * signedF ib y := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ib _ => Finset.sum_congr rfl fun y _ => by ring
        rw [h1, h2, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun ib _ => by dsimp only [loss, FiniteProbSpace.expect]; ring
      rw [hswap]
      linarith [hhalt k]
    have hK_pos_real : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
    have hcard : (Fintype.card (Fin m × Bool) : ℝ) = 2 * (m : ℝ) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; push_cast; ring
    have hreg_le : η * (2 : ℝ) ^ 2 + Real.log (Fintype.card (Fin m × Bool) : ℝ) / (η * (K : ℝ)) ≤ ε / 4 := by
      rw [hcard]
      have ht1 : η * (2 : ℝ) ^ 2 = ε / 8 := by dsimp only [η]; ring
      have ht2 : Real.log (2 * (m : ℝ)) / (η * (K : ℝ)) ≤ ε / 8 := by
        have hηK_pos : 0 < η * (K : ℝ) := mul_pos hη0 hK_pos_real
        rw [div_le_iff₀ hηK_pos]
        have hK_mul : 256 * Real.log (2 * (m : ℝ)) ≤ (K : ℝ) * ε ^ 2 :=
          (div_le_iff₀ (sq_pos_of_pos hε0)).mp hK
        have hmul_eq : ε / 8 * (η * (K : ℝ)) = (K : ℝ) * ε ^ 2 / 256 := by
          dsimp only [η]; ring
        rw [hmul_eq, le_div_iff₀ (by norm_num : (0 : ℝ) < 256)]
        linarith
      linarith
    -- Apply `mwu_regret_bound` to both `(i, true)` and `(i, false)`!
    have hbound_ib : ∀ ib : Fin m × Bool,
        μ.expect (signedF ib) - (avgLaw hK_pos νSeq).expect (signedF ib) ≤ ε := by
      intro ib
      have hreg := mwu_regret_bound hK_pos (by norm_num : (0 : ℝ) < 2) hη0 hη_hi loss hloss_bdd ib
      have hlhs_ge : -(3 / 4 * ε) ≤ ((1 : ℝ) / (K : ℝ)) * ∑ k : Fin K, (mwuProb η loss k.val).expect (loss k) := by
        have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hround_ge k
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
        have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (K : ℝ))
        have heq : 1 / (K : ℝ) * ((K : ℝ) * -(3 / 4 * ε)) = -(3 / 4 * ε) := by
          field_simp [ne_of_gt hK_pos_real]
        linarith
      have hrhs_eq : ((1 : ℝ) / (K : ℝ)) * ∑ k : Fin K, loss k ib =
          -(μ.expect (signedF ib) - (avgLaw hK_pos νSeq).expect (signedF ib)) := by
        rw [avgLaw_expect]
        dsimp only [loss]
        rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        field_simp [ne_of_gt hK_pos_real]
      rw [hrhs_eq] at hreg
      linarith
    refine ⟨νSeq, fun k => (hν_spec k).1, fun i => ?_⟩
    rw [abs_le]
    constructor
    · have h := hbound_ib (i, false)
      have hfn : signedF (i, false) = fun y => -fFam i y := rfl
      rw [hfn, μ.expect_neg, (avgLaw hK_pos νSeq).expect_neg] at h
      linarith
    · exact hbound_ib (i, true)

end OP3PrimeDichotomies

end PracticalMartingales
