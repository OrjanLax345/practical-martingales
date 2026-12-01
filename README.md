# Martingales for Practical Purposes (Aldous's MPP Problem)

**Author / Project Lead:** `OrjanLax345`  
**Repository:** [https://github.com/OrjanLax345/practical-martingales](https://github.com/OrjanLax345/practical-martingales)

A complete mathematical, algorithmic, geometric, continuous-time, online, multi-asset, computational, and machine-checked Lean 4 resolution of David Aldous's open problem **"Martingale, for practical purposes"** (MPP):

> *Give a mathematically useful definition of a discrete-time process $X_0, \dots, X_n$ being a "martingale for practical purposes", so that failure means it is practical (efficiently computable) to find a stopping time $T$ with $\mathbb{E}[X_T] \neq \mathbb{E}[X_0]$. Can a natural polynomial-size collection of stopping-time constraints define a tractable such class?*

> **Author's Note & Acknowledgments:** `OrjanLax345` is **not a professional mathematician**. This project was produced by directing an AI-assisted mathematical research, exact-rational Python verification (**50 modules, 18 unit tests**), and Lean 4 formalization (**11,450 total lines**, **105 axiom-verified headline theorems**, `0 sorry`, depending strictly on `[propext, Classical.choice, Quot.sound]`) workflow to explore David Aldous's open problem. Readers are encouraged to evaluate the work strictly on the machine-checked Lean 4 proofs and reproducible code below rather than academic credentials. We gratefully acknowledge Professor David Aldous for formulating this inspiring problem and the Lean 4 and Mathlib communities for the formal verification ecosystem that makes independent mechanical checking possible.

## Highlights & Main Results

| Area | Headline Result | Sharp Bound / Separation | Verified |
| :--- | :--- | :--- | :---: |
| **Positive Checklists** | Sharp Partition Checklist (Thm. 3.3) | Size $\le n + \sum_t M_t$ certifies $\Gamma \le \frac{1+\sum \widetilde{M}_t}{2}\varepsilon_0$ & $\mathrm{Osc} \le (\sum \widetilde{M}_t)\varepsilon_0$ (tight!) | Lean 4 + Python |
| **Continuous / Barriers** | Lipschitz Value-Bin & Barrier Checklists (Thm. 3.5, Cor. 3.7) | $O(n^2 L/\varepsilon + n)$ bins for $L$-Lipschitz Markov; $O(n^3 R^2/\varepsilon^2)$ distribution-free two-sided barrier quantiles | Python |
| **Minimax Quota DP & LBs** | Two-Way Quota-Subsampled Snell DP & Lower Bounds (Lem. 4.2, Thms. 4.3, 4.5–4.7) | Supermartingale variance $\le R^2$ + Markov generative-table coupling eliminates $M^2$ burn-in: strictly linear-in-$M$ $N = O(\frac{nMR^2\ln(nM/\delta)}{\varepsilon^2} + \frac{n^2MR\ln(nM/\delta)}{\varepsilon})$, matching Assouad LB $\Omega(\frac{nMR^2}{\varepsilon^2})$ ($\varepsilon \le R/n$), zero-variance burn-in LB $\Omega(\frac{nMR}{\varepsilon})$, and testing LB $\Omega(\frac{\sqrt{nM}R^2}{\varepsilon^2})$ | Lean 4 + Python |
| **Auditing & Patching** | Oracle Equivalence & Clipped $L^2$ Patching (Thms. 4.8–4.9) | Bidirectional poly-time equivalence: $\mathcal{T}_{\mathrm{cont}}(\mathcal{H})$ stopping $\iff$ $\mathcal{H}$-drift auditing $\iff$ weighted ERM; $\le \frac{n^3 R^2}{(1-\beta^2)\alpha^2\varepsilon^2}$ patching updates | Lean 4 + Python |
| **Exact Geometry & $\Phi(n)$** | Sharp Drift Chain, Snell-Midpoint Identity & Exact Closed-Form $\Phi(n)$ (Thms. 5.1–5.4, 5.8) | $\Gamma \le \mathrm{Osc} \le D_1 \le n\,\mathrm{Osc} \le 2n\,\Gamma$ (trivial $\mathcal{F}_0$: $(2n-1)\Gamma$); exact $d_{\mathrm{opt}}(X,\mathcal{M}_n) = \frac{1}{2}\mathrm{Osc}(X)$; **exact closed form for every $n \ge 1$**: $\Phi_{\mathrm{Osc}}(n) = \frac{n}{3} + \frac{1}{9} + \frac{(-1)^{n-1}}{9\cdot 2^n}$ ($c_{\mathrm{Osc}} = \frac{1}{3}$) and all four $\Gamma$-variants ($c = \frac{2}{3}$) | Lean 4 + Python |
| **Calibration Ceiling** | $\Theta(\sqrt{n})$ Drift Law (Thm. 5.9) | $1$-step Markov calibration $\implies D_1 \le \sqrt{n}$; matching exact $k$-step calibrated amnesia-bridge peacock achieves $D_1 > \sqrt{m}/6$ | Python |
| **Stopping Hierarchy** | Minimal $n=3$ Interval Gap, Markov Anatomy & $k$-Step XOR/Hadamard (Thms. 6.3–6.5) | $n=2$ collapses with $\mathcal{S}_{\mathrm{det}}$; $n=3$ separates $\mathcal{S}_{\mathrm{det}} \cup \mathcal{S}_{\mathrm{int}} < \mathcal{S}_{\mathrm{hom}} < \mathcal{S}_{\mathrm{Mark}}$; $(\mathcal{S}_{\mathrm{Mark}},0)\text{-MPP} \iff \mathcal{M}_n$ ($\pi$-$\lambda$) vs. $\sqrt{2M}$ Hadamard gap; XOR gap $\ge 9/32$ | Lean 4 + Python |
| **Impossibility & Hardness** | Polytope / Walsh–Fourier, PRG, NP / #P / SZK (Thms. 7.1–7.6) | No fixed sub-exponential checklist (full $\Omega(1)$ polytope + Walsh–Fourier $O(n)$-time $O(1)$-space parity exploiter); PRG yields $(\mathrm{P}/\mathrm{poly},\mathrm{negl}(n))$-MPP with $D_1 \ge \frac{3}{8}$, $\mathcal{AW}_1^{\sup} \ge \frac{3}{32}-\mathrm{negl}(n)$; explicit $n=3$ $\mathcal{S}_{\mathrm{Mark}}$ is NP-hard ($N^{1-\epsilon}$ inapprox.); succinct $n=2$ is NP/#P-hard (exact) and SZK-hard (constant gap) | Lean 4 + Python |
| **Constructive Duality** | TTV Boosting, MWU Superhedging & Peacock $B$-Blow-Up (Thms. 8.2, 8.5–8.6, 8.8–8.9) | Projected TTV boosting + Hahn–Banach-free MWU complexity-preserving $(\mathcal{F},\mathcal{H})$ superhedging dichotomy (universal floor $> -2$, exact soundness converse) & $K$-sparse exact martingale dichotomy; exact $B \ge \frac{2}{\eta}-3$ blow-up even for a 6-path peacock | Lean 4 + Python |
| **Continuous-Time Non-Markov** | Diffusive, Non-Markov Barrier & Path-Feature Checklists (Thms. 8.11–8.12, Prop. 8.13, Thms. 8.14–8.15, Cor. 8.16) | Diffusion-free $O(B_0^3/\varepsilon^3 + 1)$ non-Markov continuous-time barrier checklist ($\tau_{a,b}^{\mathrm{cl}}, \tau_{a,b}^{\mathrm{op}}$); $d$-dim path-dependent feature checklist (4D Doob-$L^2$ regularity); exact $d_{\mathrm{opt},[0,1]} = \frac{1}{2}\mathrm{Osc}_{[0,1]}$; cosine peacock $D_{1,[0,1]} = \frac{2}{\pi}\omega \to \infty$ | Python |
| **$L^p / L\log L$ & $[0,1]$ Break** | $L^p$ Phase Transition & Continuous-Time Breakdown (Thms. 9.1–9.3) | $d_{\infty,p}/\|N_{n-1}\|_{L^p} \in [\max(\frac{1}{2}, \frac{1}{2(p-1)^{1/p}}), \frac{p}{2(p-1)}]$ ($O(1)$ for $p>1$, exact $\frac{1}{2(p-1)}$ as $p\downarrow 1$; $L\log L$ restoration at $p=1$); $d_{\infty,1}/\mathrm{Osc}_{[0,1]} = +\infty$ on continuous $[0,1]$ paths | Python |
| **Multi-Asset $\mathbb{R}^d$ Shatter** | Jung's Theorem & Banach $1$-Summing Explosion (Thms. 9.4–9.5) | Deterministic Jung constant $\sqrt{\frac{d}{2(d+1)}}$ ($\ell_2^d$), $\frac{3}{4}$ ($\ell_1^3$), $\frac{1}{2}$ ($\ell_\infty^d$); stochastic Banach $1$-summing explosion at $n=2$: exact $\Psi_{\ell_\infty}(d,n) = \frac{d}{2}$ and $\Omega(\sqrt{d})$ in $\ell_2^d, \ell_1^d$ | Lean 4 + Python |
| **Online / Adversarial MPP** | Four-Tier Online Phase Transition (Thms. 9.6–9.8) | Deterministic exogenous $2\sqrt{\ln(2|\mathcal{S}|)/T}$ & $O(n)$ Blackwell $n\sqrt{M/T}$; endogenous det. $\ge \frac{1}{4}$ breakdown vs. randomized recovery; uncountable thresholds $O(\sqrt{\ln(nT/\delta)/T})$ vs. exact $\frac{1}{2}\mathrm{ECE} \le \Gamma_{\mathcal{S}_{\mathrm{val}}} \le \mathrm{ECE} = \mathrm{Osc}$ hitting Qiao–Valiant $\Omega(T^{-0.472})$ | Lean 4 + Python |
| **Friction & TV Trinity** | Friction-$\phi$ Snell Identity & Three-Norm Trading Trinity (Thms. 9.9–9.10) | Exact $d_{\mathrm{opt}}^{(\phi)} = \frac{1}{2}\mathrm{Osc}^{(\phi)}$ vs. $\Theta(n)$ pointwise bid–ask break; exact $\mathcal{V}_{\mathrm{TV}}(X;L) = \frac{L}{2}\mathrm{Osc}(X)$, $K$-switch tightness, and expected-TV $\iff d_{\infty,\infty}$ ($n=2$ unbounded blowup) | Lean 4 + Python |

## Repository Layout

```text
practical-martingales/
├── paper/
│   ├── main.tex                     # Publication-grade AMS-style LaTeX manuscript
│   ├── main.pdf                     # Compiled PDF (Tectonic 0.17.0 / XeTeX + BibTeX, 0 errors)
│   ├── references.bib               # 48 web-verified BibTeX citations (100% cited)
│   └── check_latex.py               # Static LaTeX/BibTeX/numerical validator (Phases 1–4)
├── lean/
│   ├── lean-toolchain               # leanprover/lean4:v4.36.0
│   ├── lakefile.toml                # Lake project configuration (Mathlib)
│   ├── PracticalMartingales.lean    # Root library barrel module (13 lines)
│   ├── VerifyAxioms.lean            # Automated #print axioms check across all 105 theorems (122 lines)
│   └── PracticalMartingales/        # 13 modular Lean 4 proof files (11,328 library lines, 0 sorry)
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
│       └── Phase4Frontiers.lean     # (1,074 lines — friction, TV trinity, online, multi-asset ℝ^d)
├── python/
│   ├── mpp_lab.py                   # Core exact-rational (Fraction) & LP/Snell verification engine
│   ├── verify_positive_theory.py    # 9 Phase 1 positive-theory checks & benchmarks
│   ├── verify_separation_theory.py  # 12 Phase 1 separation & complexity checks
│   ├── verify_phase2_positive.py    # 6 Phase 2 checks & benchmarks
│   ├── verify_phase2_separations.py # 3 Phase 2 checks
│   ├── verify_phase3.py             # 10 Phase 3 frontier checks (exact Φ(n), quota DP, MWU, non-Markov)
│   ├── verify_phase4.py             # 10 Phase 4 breaking-point checks (L^p, ℝ^d, online, friction/TV)
│   ├── run_experiments.py           # Phase 1 master runner (results.json)
│   ├── run_phase2_experiments.py    # Phase 2 master runner (results_phase2.json)
│   ├── run_phase3_experiments.py    # Phase 3 master runner (results_phase3.json)
│   ├── run_phase4_experiments.py    # Phase 4 master runner (results_phase4.json)
│   ├── test_mpp_lab.py              # 18 non-circular unit tests
│   └── results*.json                # Verified exact & benchmark JSON archives (Phases 1–4)
├── notes/
│   ├── literature_survey.md         # 5-area frontier survey & verified citations
│   ├── positive_theory.md           # Phase 1 standalone positive-theory proofs
│   ├── separation_theory.md         # Phase 1 standalone separation & impossibility proofs
│   ├── phase2_positive.md           # Phase 2 OP1, OP2, OP4 proofs
│   ├── phase2_separations.md        # Phase 2 OP3, OP1-LB, OP2-blowup proofs
│   ├── phase3_positive.md           # Phase 3 OP2', OP3', OP4' proofs
│   ├── phase3_op1prime.md           # Phase 3 exact closed-form OP1' & burn-in LB proofs
│   ├── phase4_online_friction.md    # Phase 4 online/adversarial & friction/TV proofs
│   ├── phase4_lp_multidim.md        # Phase 4 L^p/L log L & multi-asset ℝ^d proofs
│   └── redteam_report.md            # Complete adversarial audit trail (0 open issues)
├── .github/workflows/ci.yml         # Continuous integration (Python, Lean 4 105-theorem audit, LaTeX PDF)
├── LICENSE                          # MIT License (code & Lean 4 formalization)
└── README.md
```

## One-Line Reproduction

### 1. Python Exact-Rational Verification & Benchmarks (50 Modules, 18 Unit Tests)
Requires Python 3.12+ with `numpy`, `scipy`, and `sympy`:
```bash
python -m unittest discover -s python -v && python python/run_experiments.py && python python/run_phase2_experiments.py && python python/run_phase3_experiments.py && python python/run_phase4_experiments.py && python paper/check_latex.py
```

### 2. Lean 4 Machine-Checked Verification (11,450 Lines, 105 Theorems)
Requires [`elan`](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.36.0` via `lean/lean-toolchain`):
```bash
cd lean && lake build && lake env lean VerifyAxioms.lean
```
All **105 headline theorems** compile with **0 errors**, **0 `sorry`/`admit`/`native_decide`/`unsafe`**, and depend strictly on Lean's three standard foundational axioms `[propext, Classical.choice, Quot.sound]`.

### 3. LaTeX PDF Compilation (`paper/main.pdf`)
Requires [Tectonic](https://tectonic-typesetting.github.io/) (or any modern TeX Live / MiKTeX installation with `pdflatex`/`xelatex` + `bibtex`):
```bash
python paper/check_latex.py && cd paper && tectonic -X compile main.tex
```
This validates `paper/main.tex` and `paper/references.bib` (48/48 cited, 0 errors) and compiles the full publication-grade AMS PDF to `paper/main.pdf`.

## Licensing

- **Code & Lean 4 Formalization** (`python/`, `lean/`, `paper/check_latex.py`): licensed under the **MIT License** (see [LICENSE](LICENSE)).
- **Manuscript & Mathematical Notes** (`paper/main.tex`, `paper/main.pdf`, `paper/references.bib`, `notes/`): licensed under **CC BY 4.0** (Creative Commons Attribution 4.0 International).
