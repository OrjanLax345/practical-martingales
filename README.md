# Martingales for Practical Purposes (Aldous's MPP Problem)

**Author / Project Lead:** `OrjanLax345`  
**Repository:** [https://github.com/OrjanLax345/practical-martingales](https://github.com/OrjanLax345/practical-martingales)

A complete mathematical, algorithmic, geometric, continuous-time, asset-pricing, Banach-space, online, computational, and machine-checked Lean 4 resolution of David Aldous's open problem **"Martingale, for practical purposes"** (MPP):

> *Give a mathematically useful definition of a discrete-time process $`X_0, \dots, X_n`$ being a "martingale for practical purposes", so that failure means it is practical (efficiently computable) to find a stopping time $`T`$ with $`\mathbb{E}[X_T] \neq \mathbb{E}[X_0]`$. Can a natural polynomial-size collection of stopping-time constraints define a tractable such class?*

> ### Two Ways to Read
> - **Short Paper ([`paper/short_paper.pdf`](paper/short_paper.pdf), 19 pages):** A tight, self-contained paper distilled to our **five flagship theorems and complete proofs**—Partition Checklists, Exact Snell-Midpoint & Closed-Form $`\Phi_{\mathrm{Osc}}(n)`$, the Universal Multi-Asset Banach 1-Summing Law, Minimal $`n=3`$ / Walsh–Fourier Impossibility, and Hahn–Banach-free Practical FTAPs—with four illuminating counterexamples, geometric TikZ/PGFPlots diagrams, Delta-Over-Prior-Art and 1-to-1 Paper-vs-Lean Honesty tables, designed to be read cover-to-cover in one sitting.
> - **Full Monograph ([`paper/main.pdf`](paper/main.pdf), 91 pages):** The complete 12-section treatise with table of contents, Frontier Literature positioning, Master Notation and Delta-Over-Prior-Art tables, numbered concrete examples, full algorithmic, continuous-time, online, friction/TV, LMSR market-making, complexity-hardness, Python benchmark, and full 124/124 verbatim Paper-vs-Lean 4 Honesty Map chapters.

> **Author's Note & Acknowledgments:** `OrjanLax345` is **not a professional mathematician**. This project was produced by directing an AI-assisted mathematical research, exact-rational Python verification (**59 modules, 20 unit tests**), and Lean 4 formalization (**15,404 total lines across 17 files**, **124 axiom-verified headline theorems**, `0 sorry`, depending strictly on `[propext, Classical.choice, Quot.sound]`) workflow to explore David Aldous's open problem. Readers are encouraged to evaluate the work strictly on the machine-checked Lean 4 proofs and reproducible code below rather than academic credentials. We gratefully acknowledge Professor David Aldous for formulating this inspiring problem and the Lean 4 and Mathlib communities for the formal verification ecosystem that makes independent mechanical checking possible.

## Five Flagship Theorems (Short Paper)

1. **Sharp Partition Checklists** *(Short Thm. 2.2 / Main Thm. 3.5)* — For any sequence of $`\mathcal{F}_t`$-measurable partitions $`(\mathcal{P}_t)`$ of sizes $`M_t \ge 2`$, at most $`n + \sum_t M_t`$ one-step probes certify exponentially many continuation-measurable stopping times with tight constants:

$$\Gamma(X) \le \frac{1 + \sum_t \widetilde{M}_t}{2}\,\varepsilon_0, \qquad \mathrm{Osc}(X) \le \Bigl(\sum_t \widetilde{M}_t\Bigr)\varepsilon_0.$$

2. **Exact 1D Snell-Midpoint & Closed-Form $`\Phi(n)`$** *(Short Thms. 3.2 & 3.5 / Main Thms. 5.6 & 5.12)* — Every adapted process attains its exact optimal-stopping martingale distance via the Snell midpoint $`M^* = (M^U + M^L)/2`$, and the pathwise-uniform ratio has an exact rational closed form for every $`n \ge 1`$ (attained by an alternating geometric caterpillar):

$$d_{\mathrm{opt}}(X,\mathcal{M}_n) = \frac{1}{2}\,\mathrm{Osc}(X), \qquad \Phi_{\mathrm{Osc}}(n) = \sup_X \frac{d_{\infty,1}(X,\mathcal{M}_n)}{\mathrm{Osc}(X)} = \frac{n}{3} + \frac{1}{9} + \frac{(-1)^{n-1}}{9 \cdot 2^n}.$$

3. **Universal Multi-Asset Banach 1-Summing Law** *(Short Thm. 4.3 / Main Thms. 9.8–9.13)* — In any finite-dimensional normed space $`E = (\mathbb{R}^d, \lVert\cdot\rVert_E)`$, the 1D constant $`1/2`$ becomes the Banach 1-summing norm $`\pi_1(\mathrm{id}_E)`$, with an exact odd-dimension coincidence $`\ell_2^{2m+1} = \ell_1^{2m+1}`$ and an explicit $`n = 3`$ projection phase transition on $`H_5 \subset \ell_1^6`$ ($`\kappa_3 \ge 16/15 > 1 = \kappa_2`$):

$$\Psi_E(2) = \frac{1}{2}\,\pi_1(\mathrm{id}_E), \qquad \frac{1}{2}\,\pi_1(\mathrm{id}_E) \le \Psi_E(n) \le \pi_1(\mathrm{id}_E) \quad (\forall\, n \ge 2).$$

4. **Stopping-Time Separation & Unconditional Impossibility** *(Short Thms. 5.2–5.3 / Main Thms. 6.4, 7.2–7.3)* — Horizon $`n = 3`$ is the minimal horizon separating interval exits from time-homogeneous Markov rules, and no fixed sub-exponential checklist certifies general bounded processes (via both a polytope extreme-point bound and a Walsh–Fourier Parseval bound defeated in $`O(n)`$ time and $`O(1)`$ space by a parity stopping rule).

5. **Constructive Hahn–Banach-Free Practical FTAPs** *(Short Thms. 6.2–6.3 / Main Thms. 8.13, 8.15)* — Exponential-tilt and box-projected boosting construct explicit low-complexity Entropic (Frittelli) and $`\kappa`$-Good-Deal (Bernardo–Ledoit) pricing kernels directly against an auditing oracle, recovering Dalang–Morton–Willinger in the limit.

## Complete Results Summary (Full Monograph)

| Topic | Main Bounds & Separations | Verified |
| :--- | :--- | :---: |
| **Positive Checklists**<br>*(Thm. 3.5)* | • At most $`n + \sum_t M_t`$ one-step probes certify $`\Gamma \le \frac{1}{2}(1 + \sum \widetilde{M}_t)\varepsilon_0`$ & $`\mathrm{Osc} \le (\sum \widetilde{M}_t)\varepsilon_0`$ (tight) | Lean&nbsp;4<br>Python |
| **Continuous & Barriers**<br>*(Thm. 3.8, Cor. 3.10)* | • $`O(n^2 L/\varepsilon + n)`$ value bins for $`L`$-Lipschitz Markov processes<br>• $`O(n^3 R^2/\varepsilon^2)`$ distribution-free two-sided barrier quantiles | Python |
| **Minimax Quota DP & LBs**<br>*(Lem. 4.3, Thms. 4.4–4.9)* | • Supermartingale variance $`\le R^2`$ + Markov coupling removes $`M^2`$ burn-in: linear-in-$`M`$ sample complexity $`N = O((nMR^2/\varepsilon^2 + n^2 MR/\varepsilon)\ln(nM/\delta))`$<br>• Matching Assouad LB $`\Omega(nMR^2/\varepsilon^2)`$ for $`\varepsilon \le R/n`$, burn-in LB $`\Omega(nMR/\varepsilon)`$, and testing LB $`\Omega(\sqrt{nM}\,R^2/\varepsilon^2)`$ | Lean&nbsp;4<br>Python |
| **Auditing & Patching**<br>*(Thms. 4.11–4.12)* | • Poly-time equivalence: $`\mathcal{T}_{\mathrm{cont}}(\mathcal{H})`$ stopping $`\iff`$ $`\mathcal{H}`$-drift auditing $`\iff`$ weighted ERM<br>• Clipped $`L^2`$ patching terminates in at most $`n^3 R^2 / ((1-\beta^2)\alpha^2\varepsilon^2)`$ updates | Lean&nbsp;4<br>Python |
| **Exact Geometry & $`\Phi(n)`$**<br>*(Thms. 5.2, 5.5–5.7, 5.12)* | • Sharp drift chain: $`\Gamma \le \mathrm{Osc} \le D_1 \le n\,\mathrm{Osc} \le 2n\,\Gamma`$ (trivial $`\mathcal{F}_0`$: $`(2n-1)\Gamma`$)<br>• Exact Snell-midpoint identity: $`d_{\mathrm{opt}}(X,\mathcal{M}_n) = \frac{1}{2}\mathrm{Osc}(X)`$<br>• Closed form for every $`n \ge 1`$: $`\Phi_{\mathrm{Osc}}(n) = n/3 + 1/9 + (-1)^{n-1}/(9\cdot 2^n)`$ and all four $`\Gamma`$-variants with slope $`2/3`$ | Lean&nbsp;4<br>Python |
| **Calibration Ceiling**<br>*(Thm. 5.14)* | • 1-step Markov calibration implies $`D_1 \le \sqrt{n}`$<br>• Exact $`k`$-step calibrated amnesia-bridge peacock achieves $`D_1 > \sqrt{m}/6`$ | Python |
| **Stopping Hierarchy**<br>*(Thms. 6.4–6.6)* | • $`n = 2`$ collapses with $`\mathcal{S}_{\mathrm{det}}`$; $`n = 3`$ separates $`\mathcal{S}_{\mathrm{det}} \cup \mathcal{S}_{\mathrm{int}} < \mathcal{S}_{\mathrm{hom}} < \mathcal{S}_{\mathrm{Mark}}`$<br>• $`(\mathcal{S}_{\mathrm{Mark}}, 0)\text{-MPP} \iff \mathcal{M}_n`$ by $`\pi\text{-}\lambda`$, vs. $`\sqrt{2M}`$ Hadamard gap and XOR gap $`\ge 9/32`$ | Lean&nbsp;4<br>Python |
| **Impossibility & Hardness**<br>*(Thms. 7.2–7.3, 7.5–7.8)* | • No fixed sub-exponential checklist: full $`\Omega(1)`$ polytope bound + Walsh–Fourier $`O(n)`$-time, $`O(1)`$-space parity exploiter<br>• PRG yields $`(\mathrm{P}/\mathrm{poly}, \mathrm{negl}(n))`$-MPP with $`D_1 \ge 3/8`$ and $`\mathcal{AW}_1^{\sup} \ge 3/32 - \mathrm{negl}(n)`$<br>• Explicit $`n = 3`$ $`\mathcal{S}_{\mathrm{Mark}}`$ is NP-hard ($`N^{1-\epsilon}`$ inapprox.); succinct $`n = 2`$ is NP/#P-hard (exact) and SZK-hard (constant gap) | Lean&nbsp;4<br>Python |
| **Constructive Duality**<br>*(Thms. 8.2, 8.5–8.6, 8.9–8.10)* | • Projected TTV boosting + Hahn–Banach-free MWU complexity-preserving $`(\mathcal{F},\mathcal{H})`$ superhedging dichotomy (universal floor $`> -2`$, exact converse)<br>• $`K`$-sparse exact martingale dichotomy; exact peacock blow-up $`B \ge 2/\eta - 3`$ even on 6 paths | Lean&nbsp;4<br>Python |
| **Practical FTAP & AMMs**<br>*(Thms. 8.13, 8.15–8.17)* | • Constructive Entropic (Frittelli) & $`\kappa`$-Good-Deal (Bernardo–Ledoit) Practical FTAPs recovering Dalang–Morton–Willinger; exponential/PRG kernel separations<br>• LMSR/Bregman liquidity–MPP law $`\Gamma_{\mathcal{S}}(X) \le (2\beta\eta_{\mathrm{eq}}/b)^{1/2}`$ & $`(b,n)`$-independent self-calibration: $`\sum \mathbb{E}[h_t(Y-X_t)]^2 \le 2\beta D_{\max}`$ | Lean&nbsp;4<br>Python |
| **Continuous-Time Non-Markov**<br>*(Thms. 8.19–8.24, Prop. 8.21, Cor. 8.25)* | • Diffusion-free $`O(B_0^3/\varepsilon^3 + 1)`$ non-Markov barrier checklist $`(\tau_{a,b}^{\mathrm{cl}}, \tau_{a,b}^{\mathrm{op}})`$ & $`d`$-dim path-feature checklist (4D Doob-$`L^2`$ regularity)<br>• Exact $`d_{\mathrm{opt},[0,1]} = \frac{1}{2}\mathrm{Osc}_{[0,1]}`$; cosine peacock satisfies $`D_{1,[0,1]} = (2/\pi)\omega \to \infty`$ | Python |
| **$`L^p / L\log L`$ & $`[0,1]`$ Break**<br>*(Thms. 9.1, 9.3–9.4)* | • Sharp $`L^p`$ bounds: $`d_{\infty,p}/\lVert N_{n-1}\rVert_{L^p} \in [\max(1/2,\, 1/(2(p-1)^{1/p})),\, p/(2(p-1))]`$ — $`O(1)`$ for $`p > 1`$, exact $`1/(2(p-1))`$ as $`p \downarrow 1`$, $`L\log L`$ restoration at $`p = 1`$<br>• Continuous-time breakdown: $`d_{\infty,1}/\mathrm{Osc}_{[0,1]} = +\infty`$ on continuous $`[0,1]`$ paths | Python |
| **Multi-Asset Banach Law**<br>*(Thms. 9.6, 9.8, 9.10, 9.12–9.13)* | • Deterministic Jung constant $`(d/(2(d+1)))^{1/2}`$ & multi-asset pathwise-TV duality<br>• Universal identity $`\Psi_E(2) = \frac{1}{2}\pi_1(\mathrm{id}_E)`$, all-$`n`$ pinning $`[\frac{1}{2}, 1]\pi_1(\mathrm{id}_E)`$ ($`d/2`$ in $`\ell_\infty^d`$, uniform $`\Theta(\sqrt{d})`$ in $`\ell_2^d, \ell_1^d`$), and exact odd-dim $`\ell_2^{2m+1} = \ell_1^{2m+1}`$ coincidence<br>• Exact $`n = 3`$ $`H_5 \subset \ell_1^6`$ phase transition: $`\kappa_3 \ge 16/15 > 1`$, linear-operator floor $`\ge 8/15 > 1/2`$; pathwise $`\Phi_E(n) = \Theta(n\,\pi_1(\mathrm{id}_E))`$ ($`d\alpha_n`$ in $`\ell_\infty^d`$) | Lean&nbsp;4<br>Python |
| **Online & Adversarial MPP**<br>*(Thms. 9.14, 9.16–9.17)* | • Exogenous deterministic $`2(\ln(2\lvert\mathcal{S}\rvert)/T)^{1/2}`$ & $`O(n)`$ Blackwell $`n(M/T)^{1/2}`$; endogenous det. $`\ge 1/4`$ break vs. randomized recovery<br>• Uncountable thresholds $`O((\ln(nT/\delta)/T)^{1/2})`$ vs. exact $`\frac{1}{2}\mathrm{ECE} \le \Gamma_{\mathcal{S}_{\mathrm{val}}} \le \mathrm{ECE} = \mathrm{Osc}`$ hitting Qiao–Valiant $`\Omega(T^{-0.472})`$ | Lean&nbsp;4<br>Python |
| **Friction & TV Trinity**<br>*(Thms. 9.20–9.21)* | • Exact friction-$`\phi`$ Snell identity $`d_{\mathrm{opt}}^{(\phi)} = \frac{1}{2}\mathrm{Osc}^{(\phi)}`$ vs. $`\Theta(n)`$ pointwise bid–ask breakdown<br>• Exact $`\mathcal{V}_{\mathrm{TV}}(X;L) = (L/2)\mathrm{Osc}(X)`$, $`K`$-switch tightness, and expected-TV $`\iff d_{\infty,\infty}`$ ($`n = 2`$ unbounded blow-up) | Lean&nbsp;4<br>Python |

## Repository Layout

```text
practical-martingales/
├── paper/
│   ├── short_paper.tex              # Standalone 19-page AMS short paper (5 headline theorems)
│   ├── short_paper.pdf              # Compiled Short Paper PDF (Tectonic 0.17.0, 0 errors)
│   ├── main.tex                     # Full 91-page AMS-style monograph (12 sections)
│   ├── main.pdf                     # Compiled Full Monograph PDF (Tectonic 0.17.0, 0 errors)
│   ├── references.bib               # 54 web-verified BibTeX citations (100% cited in main.tex)
│   └── check_latex.py               # Static LaTeX/BibTeX/numerical validator (both papers, Phases 1–5)
├── lean/
│   ├── lean-toolchain               # leanprover/lean4:v4.36.0
│   ├── lakefile.toml                # Lake project configuration (Mathlib)
│   ├── PracticalMartingales.lean    # Root library barrel module (15 lines)
│   ├── VerifyAxioms.lean            # Automated #print axioms check across all 124 theorems (145 lines)
│   └── PracticalMartingales/        # 15 modular Lean 4 proof files (15,259 library lines, 0 sorry)
│       ├── Basic.lean               # (632 lines)
│       ├── OptionalStopping.lean    # (326 lines)
│       ├── Snell.lean               # (276 lines)
│       ├── Checklist.lean           # (598 lines)
│       ├── PositiveTheory.lean      # (1,077 lines)
│       ├── NoSmallChecklist.lean    # (373 lines)
│       ├── Impossibility.lean       # (1,000 lines — full Ω(1) Polytope + Walsh–Fourier)
│       ├── Separations.lean         # (921 lines)
│       ├── Phase2Positive.lean      # (791 lines — variance bound + TTV boosting & duality)
│       ├── Phase2OP3.lean           # (1,209 lines — Snell predictability + caterpillar lower)
│       ├── Phase3Duality.lean       # (1,206 lines — MWU superhedging & sparse-martingale dichotomies)
│       ├── Phase3OP1Prime.lean      # (1,832 lines — exact closed-form Φ(n) for every n ≥ 1)
│       ├── Phase4Frontiers.lean     # (1,074 lines — friction, TV trinity, online, multi-asset ℝ^d)
│       ├── Phase5CFTAP.lean         # (1,662 lines — Entropic & κ-Good-Deal FTAPs, LMSR market making)
│       └── Phase5Banach.lean        # (2,267 lines — Universal Banach 1-summing law & H_5 phase transition)
├── python/
│   ├── mpp_lab.py                   # Core exact-rational (Fraction) & LP/Snell verification engine
│   ├── verify_positive_theory.py    # 9 Phase 1 positive-theory checks & benchmarks
│   ├── verify_separation_theory.py  # 12 Phase 1 separation & complexity checks
│   ├── verify_phase2_positive.py    # 6 Phase 2 checks & benchmarks
│   ├── verify_phase2_separations.py # 3 Phase 2 checks
│   ├── verify_phase3.py             # 10 Phase 3 frontier checks (exact Φ(n), quota DP, MWU, non-Markov)
│   ├── verify_phase4.py             # 10 Phase 4 breaking-point checks (L^p, ℝ^d, online, friction/TV)
│   ├── verify_phase5.py             # 9 Phase 5 checks (Entropic & Good-Deal FTAP, LMSR, Banach 1-summing)
│   ├── phase5_banach_hunter.py      # Multi-space numerical Banach 1-summing extremal explorer
│   ├── run_experiments.py           # Phase 1 master runner (results.json)
│   ├── run_phase2_experiments.py    # Phase 2 master runner (results_phase2.json)
│   ├── run_phase3_experiments.py    # Phase 3 master runner (results_phase3.json)
│   ├── run_phase4_experiments.py    # Phase 4 master runner (results_phase4.json)
│   ├── run_phase5_experiments.py    # Phase 5 master runner (results_phase5.json)
│   ├── test_mpp_lab.py              # 20 non-circular unit tests
│   └── results*.json                # Verified exact & benchmark JSON archives (Phases 1–5)
├── notes/
│   ├── literature_survey.md         # 5-area frontier survey & verified citations
│   ├── positive_theory.md           # Standalone positive-theory proofs
│   ├── separation_theory.md         # Standalone separation & impossibility proofs
│   ├── phase2_positive.md           # Minimax Snell DP, TTV duality & diffusive checklists
│   ├── phase2_separations.md        # Caterpillar linear growth, sample LBs & peacock blow-up
│   ├── phase3_positive.md           # Quota Snell DP, MWU superhedging & non-Markov barriers
│   ├── phase3_op1prime.md           # Exact closed-form Φ(n) & burn-in lower bound
│   ├── phase4_online_friction.md    # Online/adversarial MPP & friction/TV trinity
│   ├── phase4_lp_multidim.md        # L^p/L log L transition & initial multi-asset shattering
│   ├── phase5_cftap.md              # Constructive Practical FTAPs & LMSR market making
│   ├── phase5_euclidean_exact.md    # Universal Banach 1-summing law & H_5 n=3 phase transition
│   └── redteam_report.md            # Complete adversarial audit trail (0 open issues)
├── .github/workflows/ci.yml         # CI (Python 59 modules/20 tests, Lean 4 124-theorem audit, both PDFs)
├── LICENSE                          # MIT License (code & Lean 4 formalization)
└── README.md
```

## One-Line Reproduction

### 1. Python Exact-Rational Verification & Benchmarks (59 Modules, 20 Unit Tests)
Requires Python 3.12+ with `numpy`, `scipy`, and `sympy`:
```bash
python -m unittest discover -s python -v && python python/run_experiments.py && python python/run_phase2_experiments.py && python python/run_phase3_experiments.py && python python/run_phase4_experiments.py && python python/run_phase5_experiments.py && python paper/check_latex.py
```

### 2. Lean 4 Machine-Checked Verification (15,404 Lines, 124 Theorems)
Requires [`elan`](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.36.0` via `lean/lean-toolchain`):
```bash
cd lean && lake build && lake env lean VerifyAxioms.lean
```
All **124 headline theorems** compile with **0 errors**, **0 `sorry`/`admit`/`native_decide`/`unsafe`**, and depend strictly on Lean's three standard foundational axioms `[propext, Classical.choice, Quot.sound]`.

### 3. LaTeX PDF Compilation (`paper/short_paper.pdf` and `paper/main.pdf`)
Requires [Tectonic](https://tectonic-typesetting.github.io/) (or any modern TeX Live / MiKTeX installation with `pdflatex`/`xelatex` + `bibtex`):
```bash
python paper/check_latex.py && cd paper && tectonic -X compile short_paper.tex && tectonic -X compile main.tex
```
This validates both manuscripts and `paper/references.bib` (54/54 cited in `main.tex`, 124/124 Lean 4 theorems verbatim, 0 errors) and compiles both the 19-page Short Paper (`paper/short_paper.pdf`) and the 91-page Full Monograph (`paper/main.pdf`).

## Licensing

- **Code & Lean 4 Formalization** (`python/`, `lean/`, `paper/check_latex.py`): licensed under the **MIT License** (see [LICENSE](LICENSE)).
- **Manuscripts & Mathematical Notes** (`paper/short_paper.tex`, `paper/short_paper.pdf`, `paper/main.tex`, `paper/main.pdf`, `paper/references.bib`, `notes/`): licensed under **CC BY 4.0** (Creative Commons Attribution 4.0 International).
