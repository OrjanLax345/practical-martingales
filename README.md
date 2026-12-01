# Martingales for Practical Purposes (Aldous's MPP Problem)

**Author / Project Lead:** `OrjanLax345`  
**Repository:** [https://github.com/OrjanLax345/practical-martingales](https://github.com/OrjanLax345/practical-martingales)

A complete mathematical, algorithmic, geometric, continuous-time, computational, and machine-checked Lean 4 resolution of David Aldous's open problem **"Martingale, for practical purposes"** (MPP):

> *Give a mathematically useful definition of a discrete-time process $X_0, \dots, X_n$ being a "martingale for practical purposes", so that failure means it is practical (efficiently computable) to find a stopping time $T$ with $\mathbb{E}[X_T] \neq \mathbb{E}[X_0]$. Can a natural polynomial-size collection of stopping-time constraints define a tractable such class?*

> **Author's Note & Acknowledgments:** `OrjanLax345` is **not a professional mathematician**. This project was produced by directing an AI-assisted mathematical research, exact-rational Python verification (30 modules, 14 unit tests), and Lean 4 formalization (**7,292 lines**, **68 axiom-verified headline theorems**, `0 sorry`, depending strictly on `[propext, Classical.choice, Quot.sound]`) workflow to explore David Aldous's open problem. Readers are encouraged to evaluate the work strictly on the machine-checked Lean 4 proofs and reproducible code below rather than academic credentials. We gratefully acknowledge Professor David Aldous for formulating this inspiring problem and the Lean 4 and Mathlib communities for the formal verification ecosystem that makes independent mechanical checking possible.

## Highlights & Main Results

| Area | Headline Result | Sharp Bound / Separation | Verified |
| :--- | :--- | :--- | :---: |
| **Positive Checklists** | Sharp Partition Checklist (Thm. 3.3) | Size $\le n + \sum_t M_t$ certifies $\Gamma \le \frac{1+\sum \widetilde{M}_t}{2}\varepsilon_0$ & $\mathrm{Osc} \le (\sum \widetilde{M}_t)\varepsilon_0$ (tight!) | Lean 4 + Python |
| **Continuous / Barriers** | Lipschitz Value-Bin & Barrier Checklists (Thm. 3.5, Cor. 3.7) | $O(n^2 L/\varepsilon + n)$ bins for $L$-Lipschitz Markov; $O(n^3 R^2/\varepsilon^2)$ distribution-free two-sided barrier quantiles | Python |
| **Minimax Snell DP & LBs** | Non-Splitting Empirical-Model Snell DP & Assouad/Ingster LBs (Lem. 4.2, Thms. 4.3, 4.5) | Supermartingale variance bound $\sum_t \mathbb{E}[\mathrm{Var}(U_{t+1}\mid\mathcal{F}_t)] \le R^2$ reduces sample complexity to $\widetilde{O}(nMR^2/\varepsilon^2 + n^2 M^2 R/\varepsilon)$ (up to $1{,}091.9\times$ empirical gain over sample splitting), matching Assouad LB $\Omega(nMR^2/\varepsilon^2)$ vs. testing LB $\Omega(\sqrt{nM}R^2/\varepsilon^2)$ | Lean 4 + Python |
| **Auditing & Patching** | Oracle Equivalence & Clipped $L^2$ Patching (Thms. 4.6–4.7) | Bidirectional poly-time equivalence: $\mathcal{T}_{\mathrm{cont}}(\mathcal{H})$ stopping $\iff$ $\mathcal{H}$-drift auditing $\iff$ weighted ERM; $\le \frac{n^3 R^2}{(1-\beta^2)\alpha^2\varepsilon^2}$ patching updates | Lean 4 + Python |
| **Quantitative Geometry** | Sharp Drift Chain, Snell-Midpoint Identity & Linear $\Phi(n)$ Sandwich (Thms. 5.1–5.4) | $\Gamma \le \mathrm{Osc} \le D_1 \le n\,\mathrm{Osc} \le 2n\,\Gamma$ (trivial $\mathcal{F}_0$: $(2n-1)\Gamma$); exact $d_{\mathrm{opt}}(X,\mathcal{M}_n) = \frac{1}{2}\mathrm{Osc}(X)$; exact linear $\Phi(n) = \Theta(n)$ with $\frac{2n-1}{3} \le \Phi_{\mathrm{triv}}(n) \le \Phi_{\mathrm{gen}}(n) \le n$ and $\frac{n}{3} \le \Phi_{\mathrm{Osc}}(n) \le \frac{n}{2}$ | Lean 4 + Python |
| **Calibration Ceiling** | $\Theta(\sqrt{n})$ Drift Law (Thm. 5.7) | $1$-step Markov calibration $\implies D_1 \le \sqrt{n}$; matching exact $k$-step calibrated amnesia-bridge peacock achieves $D_1 > \sqrt{m}/6$ | Python |
| **Stopping Hierarchy** | Minimal $n=3$ Interval Gap, Markov Anatomy & $k$-Step XOR/Hadamard (Thms. 6.3–6.5) | $n=2$ collapses with $\mathcal{S}_{\mathrm{det}}$; $n=3$ separates $\mathcal{S}_{\mathrm{det}} \cup \mathcal{S}_{\mathrm{int}} < \mathcal{S}_{\mathrm{hom}} < \mathcal{S}_{\mathrm{Mark}}$; $(\mathcal{S}_{\mathrm{Mark}},0)\text{-MPP} \iff \mathcal{M}_n$ ($\pi$-$\lambda$) vs. $\sqrt{2M}$ Hadamard gap; XOR gap $\ge 9/32$ | Lean 4 + Python |
| **Impossibility & Hardness** | Polytope / Walsh–Fourier, PRG, NP / #P / SZK (Thms. 7.1–7.6) | No fixed sub-exponential checklist (full $\Omega(1)$ polytope + Walsh–Fourier $O(n)$-time $O(1)$-space parity exploiter); PRG yields $(\mathrm{P}/\mathrm{poly},\mathrm{negl}(n))$-MPP with $D_1 \ge \frac{3}{8}$, $\mathcal{AW}_1^{\sup} \ge \frac{3}{32}-\mathrm{negl}(n)$; explicit $n=3$ $\mathcal{S}_{\mathrm{Mark}}$ is NP-hard ($N^{1-\epsilon}$ inapprox.); succinct $n=2$ is NP/#P-hard (exact) and SZK-hard (constant gap) | Lean 4 + Python |
| **Dense-Martingale Duality** | TTV Boosting, Superhedging & Peacock $B$-Blow-Up (Thms. 8.2, 8.5–8.6) | $K = \lceil B^2 L_2^2 / \delta_0^2 \rceil$ projected boosting & exact minimax duality without Hahn–Banach; distributional superhedging with floor $\ge -2$; exact $B \ge \frac{2}{\eta}-3$ blow-up even for a 6-path exact peacock | Lean 4 + Python |
| **Continuous-Time Diffusions** | Diffusive Value-Bin Checklist, Continuous Snell Identity & Cosine Peacock (Thms. 8.8–8.9, Prop. 8.10) | Finite grid-bin checklist certifies all continuous-time $\mathcal{T}_{[0,1]}$ via $O(B_0\Delta t)$ martingale cancellation; exact $d_{\mathrm{opt},[0,1]} = \frac{1}{2}\mathrm{Osc}_{[0,1]}$ + dyadic extension; $\cos(\omega t + \theta)$ calibrated peacock has $D_{1,[0,1]} = \frac{2}{\pi}\omega \to \infty$ | Python |

## Repository Layout

```text
practical-martingales/
├── paper/
│   ├── main.tex                     # Publication-grade AMS-style LaTeX manuscript
│   ├── main.pdf                     # Compiled PDF (Tectonic 0.17.0 / XeTeX + BibTeX, 0 errors)
│   ├── references.bib               # 46 web-verified BibTeX citations (100% cited)
│   └── check_latex.py               # Static LaTeX/BibTeX/numerical validator
├── lean/
│   ├── lean-toolchain               # leanprover/lean4:v4.36.0
│   ├── lakefile.toml                # Lake project configuration (Mathlib)
│   ├── PracticalMartingales.lean    # Root library barrel module (10 lines)
│   ├── VerifyAxioms.lean            # Automated #print axioms check across all 68 theorems (79 lines)
│   └── PracticalMartingales/        # 10 modular Lean 4 proof files (7,213 library lines, 0 sorry)
│       ├── Basic.lean               # (632 lines)
│       ├── OptionalStopping.lean    # (326 lines)
│       ├── Snell.lean               # (276 lines)
│       ├── Checklist.lean           # (598 lines)
│       ├── PositiveTheory.lean      # (1,077 lines)
│       ├── NoSmallChecklist.lean    # (373 lines)
│       ├── Impossibility.lean       # (1,000 lines — full Ω(1) Polytope + Walsh–Fourier)
│       ├── Separations.lean         # (921 lines)
│       ├── Phase2Positive.lean      # (791 lines — OP1 variance + OP2 TTV boosting & duality)
│       └── Phase2OP3.lean           # (1,209 lines — OP3 Snell upper + caterpillar lower)
├── python/
│   ├── mpp_lab.py                   # Core exact-rational (Fraction) & LP/Snell verification engine
│   ├── verify_positive_theory.py    # 9 Phase 1 positive-theory checks & benchmarks
│   ├── verify_separation_theory.py  # 12 Phase 1 separation & complexity checks
│   ├── verify_phase2_positive.py    # 6 Phase 2 OP1/OP2/OP4 checks & benchmarks
│   ├── verify_phase2_separations.py # 3 Phase 2 OP3/OP1-LB/OP2-blowup checks
│   ├── run_experiments.py           # Phase 1 master runner (regenerates results.json)
│   ├── run_phase2_experiments.py    # Phase 2 master runner (regenerates results_phase2.json)
│   ├── test_mpp_lab.py              # 14 non-circular unit tests
│   ├── results.json                 # Phase 1 verified exact & benchmark outputs
│   └── results_phase2.json          # Phase 2 verified exact & benchmark outputs
├── notes/
│   ├── literature_survey.md         # 5-area frontier survey & 43+ verified citations
│   ├── positive_theory.md           # Phase 1 standalone positive-theory proofs
│   ├── separation_theory.md         # Phase 1 standalone separation & impossibility proofs
│   ├── phase2_positive.md           # Phase 2 OP1, OP2, OP4 proofs
│   ├── phase2_separations.md        # Phase 2 OP3, OP1-LB, OP2-blowup proofs
│   └── redteam_report.md            # Complete adversarial audit trail (0 open issues)
├── .github/workflows/ci.yml         # Continuous integration (Python, Lean 4, LaTeX PDF)
├── LICENSE                          # MIT License (code & Lean 4 formalization)
└── README.md
```

## One-Line Reproduction

### 1. Python Exact-Rational Verification & Benchmarks (30 Modules, 14 Unit Tests)
Requires Python 3.12+ with `numpy`, `scipy`, and `sympy`:
```bash
python -m unittest discover -s python -v && python python/run_experiments.py && python python/run_phase2_experiments.py && python paper/check_latex.py
```

### 2. Lean 4 Machine-Checked Verification (7,292 Lines, 68 Theorems)
Requires [`elan`](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.36.0` via `lean/lean-toolchain`):
```bash
cd lean && lake build && lake env lean VerifyAxioms.lean
```
All **68 headline theorems** compile with **0 errors**, **0 `sorry`/`admit`/`native_decide`/`unsafe`**, and depend strictly on Lean's three standard foundational axioms `[propext, Classical.choice, Quot.sound]`.

### 3. LaTeX PDF Compilation (`paper/main.pdf`)
Requires [Tectonic](https://tectonic-typesetting.github.io/) (or any modern TeX Live / MiKTeX installation with `pdflatex`/`xelatex` + `bibtex`):
```bash
python paper/check_latex.py && cd paper && tectonic -X compile main.tex
```
This validates `paper/main.tex` and `paper/references.bib` (46/46 cited, 0 errors) and compiles the full publication-grade AMS PDF to `paper/main.pdf`.

## Licensing

- **Code & Lean 4 Formalization** (`python/`, `lean/`, `paper/check_latex.py`): licensed under the **MIT License** (see [LICENSE](LICENSE)).
- **Manuscript & Mathematical Notes** (`paper/main.tex`, `paper/main.pdf`, `paper/references.bib`, `notes/`): licensed under **CC BY 4.0** (Creative Commons Attribution 4.0 International).
