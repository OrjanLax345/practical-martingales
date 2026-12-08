# Martingales for Practical Purposes (Aldous's MPP Problem)

**Author / Project Lead:** `OrjanLax345`  
**Repository:** [https://github.com/OrjanLax345/practical-martingales](https://github.com/OrjanLax345/practical-martingales)

A complete mathematical, algorithmic, geometric, continuous-time, asset-pricing, Banach-space, online, computational, and machine-checked Lean 4 resolution of David Aldous's open problem **"Martingale, for practical purposes"** (MPP):

> *Give a mathematically useful definition of a discrete-time process $`X_0, \dots, X_n`$ being a "martingale for practical purposes", so that failure means it is practical (efficiently computable) to find a stopping time $`T`$ with $`\mathbb{E}[X_T] \neq \mathbb{E}[X_0]`$. Can a natural polynomial-size collection of stopping-time constraints define a tractable such class?*

> ### Two Ways to Read
> - **Short Paper ([`paper/short_paper.pdf`](paper/short_paper.pdf), 19 pages):** A tight, self-contained paper distilled to our **five flagship theorems and complete proofs**—Partition Checklists, Exact Snell-Midpoint & Closed-Form $`\Phi_{\mathrm{Osc}}(n)`$, the Universal Multi-Asset Banach 1-Summing Law, Minimal $`n=3`$ / Walsh–Fourier Impossibility, and Hahn–Banach-free Practical FTAPs—with four illuminating counterexamples, geometric TikZ/PGFPlots diagrams, Delta-Over-Prior-Art and 1-to-1 Paper-vs-Lean Honesty tables, designed to be read cover-to-cover in one sitting.
> - **Full Monograph ([`paper/main.pdf`](paper/main.pdf), 91 pages):** The complete 12-section treatise with table of contents, Frontier Literature positioning, Master Notation and Delta-Over-Prior-Art tables, numbered concrete examples, full algorithmic, continuous-time, online, friction/TV, LMSR market-making, complexity-hardness, Python benchmark, and full 124/124 verbatim Paper-vs-Lean 4 Honesty Map chapters.

> **Author's Note & Acknowledgments:** `OrjanLax345` is **not a professional mathematician**. This project was produced by directing an AI-assisted mathematical research, exact-rational Python verification (**59 modules, 20 unit tests**), and Lean 4 formalization (**15,404 total lines across 17 files**, **124 axiom-verified headline theorems**, `0 sorry`, depending strictly on `[propext, Classical.choice, Quot.sound]`) workflow to explore David Aldous's open problem. Readers are encouraged to evaluate the work strictly on the machine-checked Lean 4 proofs and reproducible code below rather than academic credentials. We gratefully acknowledge Professor David Aldous for formulating this inspiring problem and the Lean 4 and Mathlib communities for the formal verification ecosystem that makes independent mechanical checking possible.

## Highlights & Main Results

| Area | Headline Result | Sharp Bound / Separation | Verified |
| :--- | :--- | :--- | :---: |
| **Positive Checklists** | Sharp Partition Checklist (Thm. 3.5) | Size $`\le n + \sum_t M_t`$ certifies $`\Gamma \le \frac{1+\sum \widetilde{M}_t}{2}\varepsilon_0`$ & $`\mathrm{Osc} \le (\sum \widetilde{M}_t)\varepsilon_0`$ (tight!) | Lean 4 + Python |
| **Continuous / Barriers** | Lipschitz Value-Bin & Barrier Checklists (Thm. 3.8, Cor. 3.10) | $`O(n^2 L/\varepsilon + n)`$ bins for $`L`$-Lipschitz Markov; $`O(n^3 R^2/\varepsilon^2)`$ distribution-free two-sided barrier quantiles | Python |
| **Minimax Quota DP & LBs** | Two-Way Quota-Subsampled Snell DP & Lower Bounds (Lem. 4.3, Thms. 4.4, 4.6, 4.8–4.9) | Supermartingale variance $`\le R^2`$ + Markov generative-table coupling eliminates $`M^2`$ burn-in: strictly linear-in-$`M`$ $`N = O(\frac{nMR^2\ln(nM/\delta)}{\varepsilon^2} + \frac{n^2MR\ln(nM/\delta)}{\varepsilon})`$, matching Assouad LB $`\Omega(\frac{nMR^2}{\varepsilon^2})`$ ($`\varepsilon \le R/n`$), zero-variance burn-in LB $`\Omega(\frac{nMR}{\varepsilon})`$, and testing LB $`\Omega(\frac{\sqrt{nM}R^2}{\varepsilon^2})`$ | Lean 4 + Python |
| **Auditing & Patching** | Oracle Equivalence & Clipped $`L^2`$ Patching (Thms. 4.11–4.12) | Bidirectional poly-time equivalence: $`\mathcal{T}_{\mathrm{cont}}(\mathcal{H})`$ stopping $`\iff`$ $`\mathcal{H}`$-drift auditing $`\iff`$ weighted ERM; $`\le \frac{n^3 R^2}{(1-\beta^2)\alpha^2\varepsilon^2}`$ patching updates | Lean 4 + Python |
| **Exact Geometry & $`\Phi(n)`$** | Sharp Drift Chain, Snell-Midpoint Identity & Exact Closed-Form $`\Phi(n)`$ (Thms. 5.2, 5.5–5.7, 5.12) | $`\Gamma \le \mathrm{Osc} \le D_1 \le n\,\mathrm{Osc} \le 2n\,\Gamma`$ (trivial $`\mathcal{F}_0`$: $`(2n-1)\Gamma`$); exact $`d_{\mathrm{opt}}(X,\mathcal{M}_n) = \frac{1}{2}\mathrm{Osc}(X)`$; **exact closed form for every $`n \ge 1`$**: $`\Phi_{\mathrm{Osc}}(n) = \frac{n}{3} + \frac{1}{9} + \frac{(-1)^{n-1}}{9\cdot 2^n}`$ ($`c_{\mathrm{Osc}} = \frac{1}{3}`$) and all four $`\Gamma`$-variants ($`c = \frac{2}{3}`$) | Lean 4 + Python |
| **Calibration Ceiling** | $`\Theta(\sqrt{n})`$ Drift Law (Thm. 5.14) | 1-step Markov calibration $`\implies D_1 \le \sqrt{n}`$; matching exact $`k`$-step calibrated amnesia-bridge peacock achieves $`D_1 > \sqrt{m}/6`$ | Python |
| **Stopping Hierarchy** | Minimal $`n=3`$ Interval Gap, Markov Anatomy & $`k`$-Step XOR/Hadamard (Thms. 6.4–6.6) | $`n=2`$ collapses with $`\mathcal{S}_{\mathrm{det}}`$; $`n=3`$ separates $`\mathcal{S}_{\mathrm{det}} \cup \mathcal{S}_{\mathrm{int}} < \mathcal{S}_{\mathrm{hom}} < \mathcal{S}_{\mathrm{Mark}}`$; $`(\mathcal{S}_{\mathrm{Mark}},0)\text{-MPP} \iff \mathcal{M}_n`$ ($`\pi\text{-}\lambda`$) vs. $`\sqrt{2M}`$ Hadamard gap; XOR gap $`\ge 9/32`$ | Lean 4 + Python |
| **Impossibility & Hardness** | Polytope / Walsh–Fourier, PRG, NP / #P / SZK (Thms. 7.2–7.3, 7.5–7.8) | No fixed sub-exponential checklist (full $`\Omega(1)`$ polytope + Walsh–Fourier $`O(n)`$-time $`O(1)`$-space parity exploiter); PRG yields $`(\mathrm{P}/\mathrm{poly},\mathrm{negl}(n))`$-MPP with $`D_1 \ge \frac{3}{8}`$, $`\mathcal{AW}_1^{\sup} \ge \frac{3}{32}-\mathrm{negl}(n)`$; explicit $`n=3`$ $`\mathcal{S}_{\mathrm{Mark}}`$ is NP-hard ($`N^{1-\epsilon}`$ inapprox.); succinct $`n=2`$ is NP/#P-hard (exact) and SZK-hard (constant gap) | Lean 4 + Python |
| **Constructive Duality** | TTV Boosting, MWU Superhedging & Peacock $`B`$-Blow-Up (Thms. 8.2, 8.5–8.6, 8.9–8.10) | Projected TTV boosting + Hahn–Banach-free MWU complexity-preserving $`(\mathcal{F},\mathcal{H})`$ superhedging dichotomy (universal floor $`> -2`$, exact soundness converse) & $`K`$-sparse exact martingale dichotomy; exact $`B \ge \frac{2}{\eta}-3`$ blow-up even for a 6-path peacock | Lean 4 + Python |
| **Practical FTAP & AMMs** | Entropic & $`\kappa`$-Good-Deal FTAPs, Kernel Separations & LMSR Market Making (Thms. 8.13, 8.15–8.17) | Hahn–Banach-free Constructive Entropic (Frittelli) & $`\kappa`$-Good-Deal (Bernardo–Ledoit) Practical FTAPs with explicit low-complexity pricing kernels recovering Dalang–Morton–Willinger; exponential/PRG pricing-kernel separations; LMSR/Bregman liquidity–MPP law $`\Gamma_{\mathcal{S}}(X) \le (2\beta\eta_{\mathrm{eq}}/b)^{1/2}`$ & $`(b,n)`$-independent self-calibration: $`\sum \mathbb{E}[h_t(Y-X_t)]^2 \le 2\beta D_{\max}`$ | Lean 4 + Python |
| **Continuous-Time Non-Markov** | Diffusive, Non-Markov Barrier & Path-Feature Checklists (Thms. 8.19–8.20, 8.23–8.24, Prop. 8.21, Cor. 8.25) | Diffusion-free $`O(B_0^3/\varepsilon^3 + 1)`$ non-Markov continuous-time barrier checklist ($`\tau_{a,b}^{\mathrm{cl}}, \tau_{a,b}^{\mathrm{op}}`$); $`d`$-dim path-dependent feature checklist (4D Doob-$`L^2`$ regularity); exact $`d_{\mathrm{opt},[0,1]} = \frac{1}{2}\mathrm{Osc}_{[0,1]}`$; cosine peacock $`D_{1,[0,1]} = \frac{2}{\pi}\omega \to \infty`$ | Python |
| **$`L^p / L\log L`$ & $`[0,1]`$ Break** | $`L^p`$ Phase Transition & Continuous-Time Breakdown (Thms. 9.1, 9.3–9.4) | $`d_{\infty,p}/\lVert N_{n-1}\rVert_{L^p} \in [\max(\frac{1}{2}, \frac{1}{2(p-1)^{1/p}}), \frac{p}{2(p-1)}]`$ ($`O(1)`$ for $`p>1`$, exact $`\frac{1}{2(p-1)}`$ as $`p\downarrow 1`$; $`L\log L`$ restoration at $`p=1`$); $`d_{\infty,1}/\mathrm{Osc}_{[0,1]} = +\infty`$ on continuous $`[0,1]`$ paths | Python |
| **Universal Multi-Asset Banach Law** | Exact $`n=2`$ Identity, All-$`n`$ Pinning, Odd-Dim Coincidence & $`n=3`$ $`H_5`$ Transition (Thms. 9.6, 9.8, 9.10, 9.12–9.13) | Deterministic Jung $`\sqrt{\frac{d}{2(d+1)}}`$; multi-asset pathwise-TV duality; **universal exact $`n=2`$ identity** $`\Psi_E(2) = \frac{1}{2}\pi_1(\mathrm{id}_E)`$ & all-$`n`$ pinning $`[\frac{1}{2},1]\pi_1(\mathrm{id}_E)`$ ($`\Psi_{\ell_2^d}(n) = \Theta(\sqrt{d})`$ uniformly, exact $`\frac{d}{2}`$ in $`\ell_\infty^d`$); exact odd-dim $`\ell_2^{2m+1} = \ell_1^{2m+1}`$ coincidence; exact $`n=3`$ $`H_5 \subset \ell_1^6`$ phase transition ($`\kappa_3 \ge \frac{16}{15} > 1`$, linear-operator floor $`\ge \frac{8}{15} > \frac{1}{2}`$); pathwise $`\Phi_E(n) = \Theta(n\pi_1(\mathrm{id}_E))`$ (exact $`d\alpha_n`$ in $`\ell_\infty^d`$) | Lean 4 + Python |
| **Online / Adversarial MPP** | Four-Tier Online Phase Transition (Thms. 9.14, 9.16–9.17) | Deterministic exogenous $`2\sqrt{\ln(2\lvert\mathcal{S}\rvert)/T}`$ & $`O(n)`$ Blackwell $`n\sqrt{M/T}`$; endogenous det. $`\ge \frac{1}{4}`$ breakdown vs. randomized recovery; uncountable thresholds $`O(\sqrt{\ln(nT/\delta)/T})`$ vs. exact $`\frac{1}{2}\mathrm{ECE} \le \Gamma_{\mathcal{S}_{\mathrm{val}}} \le \mathrm{ECE} = \mathrm{Osc}`$ hitting Qiao–Valiant $`\Omega(T^{-0.472})`$ | Lean 4 + Python |
| **Friction & TV Trinity** | Friction-$`\phi`$ Snell Identity & Three-Norm Trading Trinity (Thms. 9.20–9.21) | Exact $`d_{\mathrm{opt}}^{(\phi)} = \frac{1}{2}\mathrm{Osc}^{(\phi)}`$ vs. $`\Theta(n)`$ pointwise bid–ask break; exact $`\mathcal{V}_{\mathrm{TV}}(X;L) = \frac{L}{2}\mathrm{Osc}(X)`$, $`K`$-switch tightness, and expected-TV $`\iff d_{\infty,\infty}`$ ($`n=2`$ unbounded blowup) | Lean 4 + Python |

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
