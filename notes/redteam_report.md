# Red-Team Audit Report: "Martingale, for Practical Purposes" (MPP)

**Auditor**: `red-teamer`  
**Last Updated**: **ALL Phase 1 (6/6) + Phase 2 (5/5) components PASSED** with **0 open issues** across the entire project (**28 total issues opened and verified resolved**: 2 High, 13 Medium, 13 Low).

---

## Component Audit Status

| Component | Owner | File / Directory | Status | Open High/Med Issues |
|---|---|---|---|---|
| 1. Literature Survey | `@lit-survey` | `notes/literature_survey.md` | **PASSED** | 0 |
| 2. Positive Theory | `@theory-pos` | `notes/positive_theory.md` | **PASSED** | 0 |
| 3. Separation Theory | `@theory-sep` | `notes/separation_theory.md` | **PASSED** | 0 |
| 4. Python Lab | `@python-lab` | `python/` | **PASSED** | 0 |
| 5. Lean 4 Formalization | `@lean-formalizer` | `lean/` | **PASSED** | 0 |
| 6. LaTeX Manuscript | `@paper-writer` | `paper/main.tex`, `paper/references.bib` | **PASSED** | 0 |

---

## Issue Tracker

| ID | Component | Severity | Status | Summary |
|---|---|---|---|---|
| `LIT-1` | Literature Survey | **Medium** | **Resolved (#13)** | Ruf, Larsson, Koolen, & Ramdas (2023) updated to EJP Vol. 28, paper no. 127, 1–21 (DOI `10.1214/23-EJP1019`), verified directly on Project Euclid. |
| `LIT-2` | Literature Survey | Low | **Resolved (#13)** | Line 24 now specifies $M_0 = 0$ and $A_0 = 0$ in Doob decomposition $X_t = X_0 + M_t + A_t$. |
| `LIT-3` | Literature Survey | Low | **Resolved (#13)** | Blanchet, Wiesel, Zhang, & Zhang updated to (2026), *The Annals of Applied Probability*, 36(1), 547–606, DOI `10.1214/25-AAP2239`. |
| `LIT-4` | Literature Survey | Low | **Resolved (#13)** | Line 66 clarified to Garg et al. (2024)'s exact impossibility of $O(\sqrt{T})$ rates for online swap-omniprediction. |
| `POS-1` | Positive Theory | **Medium** | **Resolved (#18)** | Thm 4.1(1),(4), Proof(1),(4), Sec 5 now separate total updates $K_{\mathrm{total}}$ from total auditing calls $n + K_{\mathrm{total}}$, with explicit pre-sampled $K_{\max}$ batches for the adaptive union bound. |
| `POS-2` | Positive Theory | Low | **Resolved (#18)** | Thm 3.1 Proof Step B now defines $V_t(s)$ directly by backward induction with 1-line Markov proof, avoiding zero-probability conditioning. |
| `POS-3` | Positive Theory | Low | **Resolved (#18)** | Sec 3.1 now clarifies refining-partition specialization assumes $X_t$ is $\sigma(\mathcal{P}_t)$-measurable ($X_t = f_t(S_t)$). |
| `POS-4` | Positive Theory | Low | **Resolved (#18)** | Defined $\mathcal{T}_{\mathrm{cont}}(\mathcal{H}, \Lambda)$ in Sec 1.4; clarified Prop 1.4 everywhere measurability via $\min_{s \le t} C_s$; updated Thm 2.3(2) to "size $\le n(M+1)$". |
| `SEP-1` | Separation Theory | **Medium** | **Resolved (#21)** | Thm 3A(3) & Sec 6 replaced faulty $\ge \sqrt{m}/4$ simplification (which failed at $m=5,6,7,\dots$) with the verified universal bound $\lceil\sqrt{m}\rceil \le \frac{3}{2}\sqrt{m}$ ($m \ge 1$), giving $D_1 \ge \frac{m+1}{4\lceil\sqrt{m}\rceil} > \frac{\sqrt{m}}{6}$, $\mathcal{AW}_1^{\ell_1} > \frac{\sqrt{m}}{12}$, and $d_{\infty, 1} > \frac{1}{36}$. |
| `SEP-2` | Separation Theory | **Medium** | **Resolved (#21)** | Thm 3A(3) Proof (lines 526–532) replaced unconditional independence wording with the exact Borel indicator proof $\mathbb{E}[\mathbf{1}_{\{W_t \in B\}}\Delta_t] = \frac{1}{L}\mathbb{E}[\mathbf{1}_{\{f_r(\xi_{1:r-1}) \in B\}}\mathbf{1}_{\{\sigma \ge r\}}\mathbf{1}_{\{X_{m+1}=0\}}\xi_r] = 0$. |
| `SEP-3` | Separation Theory | Low | **Resolved (#21)** | Prop S1a Proof (line 131) now explicitly handles $p = \mathbb{P}(X_1 = 0) = 0$ before conditioning on $\{X_1 = 0\}$. |
| `PY-1` | Python Lab | Low | **Resolved (#20)** | `distance_to_martingales()` now verifies primal feasibility, dual feasibility, strong duality gap ($< 10^{-8}$), and martingale residual ($< 10^{-8}$). |
| `PY-2` | Python Lab | Low | **Resolved (#20)** | `empirical_snell_from_trajectories()` tracks time-indexed means `state_vals[t, s]`, and Algorithm 1 sample-complexity benchmarks evaluate learned policies via exact `evaluate_policy()` / disjoint validation sets (zero overfitting bias). |
| `PY-3` | Python Lab | Low | **Resolved (#20)** | Added `strict_exact=True` rejecting `float` inputs; all 21 exact verification modules use strict `int`/`Fraction` arithmetic. |
| `PAP-1` | LaTeX Manuscript | **Medium** | **Resolved (#29)** | `paper/references.bib:66` (`blanchet2026empirical`) updated to `Blanchet, Jos{\'e} and Wiesel, Johannes and Zhang, Erica and Zhang, Zhenyuan`. |
| `PAP-2` | LaTeX Manuscript | **Medium** | **Resolved (#29)** | `paper/main.tex:1143` corrected Algorithm 2 exact update ratio to `$2.7\%$` of `$2{,}294.09$` ($62 / 2294.09 \approx 2.7\%$). |
| `PAP-3` | LaTeX Manuscript | **Medium** | **Resolved (#29)** | Rebuilt TikZ Figure 1 (`fig:hierarchy`, `paper/main.tex:818–856`) separating dotted gray $\subseteq$ inclusions (`thresh -> int`, `det -> int`), solid blue proved exact separations (`probe1 -> thresh`, `int -> hom`, `hom -> det` for Prop. `prop:n2-sharp`, `hom -> mark`, `probe1 -> probek`), and dashed red quantitative $\sqrt{2M}$ separations (`mark -> mem2`, `mem2 -> memk`), with matching caption. |
| `PAP-4` | LaTeX Manuscript | Low | **Resolved (#29)** | Separated scalar $p_0 \in [0,1]$ from $p_1, p_2 \in [0,1]^N$ (`main.tex:1058`), replaced `\calM_n(0)` with `\calM_n,\, M_0 = 0` (`main.tex:167`), and defined $|\mathcal{K}_0| := |\mathcal{K}(\mathcal{P}) \cup \{\mathrm{const}_0\}| = n(M+1)+1$ in Sec. 8.2 prose (`main.tex:1141`) and Table 3 (`main.tex:1148,1168`). |

---

## Detailed Component Audit Notes

### 1. Literature Survey (`notes/literature_survey.md`)
- **Verified**: Spot-checked and web-verified core and recent citations across all 5 areas (Aldous Type 0.5 Berkeley OP page; Davis–Karatzas 1994 pp. 455–466; Ramdas et al. 2020 arXiv:2009.03167; Ruf et al. 2023 EJP Vol. 28 paper no. 127; Gopalan–Kim–Reingold 2023 NeurIPS; Garg et al. 2024 SODA; Noarov et al. 2025 ICML Oral; Fishelson et al. 2025 arXiv:2502.09332 & 2505.21460; Backhoff-Veraguas et al. 2020 Fin. Stoch. 24(3) 601–632; Blanchet et al. 2026 AAP 36(1) 547–606; Pammer–Robinson–Schachermayer 2025 AAP 35(2) 749–778; Bartl–Beiglböck–Pammer 2026 JEMS 28(1) 393–454).
- **Verdict**: **PASSED** (`LIT-1`–`LIT-4` verified resolved in #13; 0 open issues).

### 2. Positive Theory (`notes/positive_theory.md`)
- **Line-by-line verification**:
  - **Thm 1.1, Def 1.2, Rem 1.3, Prop 1.4**: Telescoping, one-sided vs. two-sided bounds, $\mathrm{const}_0$ subtlety, and Fubini layer-cake equivalence verified.
  - **Lem 2.1, Lem 2.2, Thm 2.3**: All 4 cases of Sharp Partition-Sum Lemma ($\sum_{j=1}^M |d_j| \le M\varepsilon_0$), telescoping cancellation ($\Gamma \le \frac{1+\sum \widetilde{M}_t}{2}\varepsilon_0$, $\mathrm{Osc} \le (\sum \widetilde{M}_t)\varepsilon_0$), Markov/sufficient-statistic corollary, and both exact tightness constructions verified.
  - **Ex 2.4, Thm 2.5, Thm 2.6, Cor 2.7**: Non-Markov closure trap, Lipschitz Popoviciu $L/(2M)$ bound, and distribution-free two-sided barrier quantile checklist (including all boundary cases $a < q_1, a = q_i, q_i < a < q_{i+1}, a > q_{M-1}$, strict/non-strict, degenerate intervals) verified.
  - **Thm 3.1–3.4**: Sample-split Fitted Two-Sided Snell DP Chernoff/Hoeffding/no-distribution-shift constants, bidirectional weighted-ERM/auditing/stopping equivalence, sharp drift-vs-stopping-gap chain ($1, 1, n, 2n$, trivial-$\mathcal{F}_0$ $(2n-1)$, 1-step factor $n$), and Exact Snell-Midpoint Martingale Distance Identity $d_{\mathrm{opt}}(X, \mathcal{M}_n) = \frac{1}{2}\mathrm{Osc}(X)$ verified.
  - **Thm 4.1 & Rem 4.2**: Orthogonal $L^2$ potential descent with $[-R, R]$-clipping, pre-sampled $K_{\max}$ batch union bound, update vs. auditing-call counts, and strict range-preservation impossibility verified.
- **Verdict**: **PASSED** (`POS-1`–`POS-4` verified resolved in #18; 0 open issues).

### 3. Separation Theory (`notes/separation_theory.md`)
- **Line-by-line verification**:
  - **Lemmas 0.1–0.3**: Telescoping, 1-step Markov calibration $\implies$ peacock, bicausal $\mathcal{AW}_1^{\sup}$ and $\mathcal{AW}_1^{\ell_1}$ lower bounds verified.
  - **Prop S1a, Prop S1b, Thm S1c**: $n=2$ sharpness ($1/2$), minimality of $n=3$ with $\mathcal{S}_{\mathrm{det}}$, and $n=3$ 2-path time-homogeneous Markov chain fooling ALL convex subsets $I \subseteq \mathbb{R}$ verified.
  - **Thm S2a, S2b, S2c, S2d**: 14-path skew-symmetric $D_3$ arithmetic, exact $\pi$-$\lambda$ collapse $(\mathcal{S}_{\mathrm{Mark}}, 0)\text{-MPP} \iff \text{true martingale}$ in natural filtration, and Hadamard block $A_M$ sharpened Lindsey bound ($\|A_M\|_2 = \sqrt{2M}$, ratio $\ge \sqrt{2M}$; $M=8$ exact ratio $4$ independently confirmed) verified.
  - **Thm S3a & S3b**: $(k+1)$-bit XOR parity $k$-probe hierarchy ($\ge 9/32$) and $k$-memory hitting-time factorization verified.
  - **Thm 2A & 2B**: Polytope extreme-point exact zero-violation bound and Walsh-Fourier Parseval $\varepsilon$-approximate impossibility with $O(n)$-time $O(1)$-space parity stopping time verified.
  - **Thm 3A & 3B**: Universal $D_1(X) \le \sqrt{n}$ ceiling under 1-step Markov calibration, amnesia-bridge $\Theta(\sqrt{n})$ construction ($D_1 \ge \frac{m+1}{4\lceil\sqrt{m}\rceil} > \frac{\sqrt{m}}{6}$), and PRG + Shannon entropy chain-rule cryptographic separation verified.
  - **Thm 4 & Thm 5A/5B/5C**: Exact drift-vs-stopping-gap constants ($2n-1, 2n, n$, one-sided $(0,-1,0)$) and all three complexity reductions (Independent Set $\to$ explicit $n=3$ Markov stopping $\alpha(G)/(8N^2)$, #SAT $\to$ succinct $n=2$ $\frac{\#\mathrm{SAT}}{4\cdot 2^k}$, Statistical Difference $\to$ succinct $n=2$ $\frac{1}{4}\mathrm{TV}$) verified.
- **Verdict**: **PASSED** (`SEP-1`–`SEP-3` verified resolved in #21; 0 open issues).

### 4. Python Lab (`python/`)
- **Independent execution**:
  - `python -m unittest discover -s python -v`: **12/12 tests OK** (5.94s).
  - `python python/run_experiments.py`: **21/21 modules verified** (9 positive + 12 separation) in 7.76s, regenerating `results.json` with `"all_verified": true`.
- **Code & methodology audit**:
  - Strict exact `Fraction` arithmetic (`strict_exact=True` rejecting floats) across all exact theorem & counterexample checks.
  - Non-circular tests (exhaustive brute-force stopping-time enumeration vs. Snell DP; exact contiguous-slice interval enumeration; exhaustive proper-subset conditioning checks; LP primal + dual + strong-duality + martingale-residual checks $< 10^{-8}$).
  - Honest benchmarks: Algorithm 1 evaluates learned stopping policies against exact ground truth (`evaluate_policy`), and Algorithm 2 asserts exact descent $\ge (1-\beta^2)(\eta^*)^2$ at every single update step.
- **Verdict**: **PASSED** (`PY-1`–`PY-3` verified resolved in #20; 0 open issues).

### 5. Lean 4 Formalization (`lean/`)
- **Independent build & axiom verification**:
  - `lake build` (`leanprover/lean4:v4.36.0` + Mathlib): **exited 0** (`Build completed successfully (3226 jobs)`).
  - `lake env lean VerifyAxioms.lean`: **exited 0**; all **45 headline theorems** depend strictly on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
  - Full forbidden-token grep across all 9 `.lean` files (`4,210` library lines across `PracticalMartingales.lean` + 7 submodules, plus `49` lines in `VerifyAxioms.lean` = `4,259` total lines): **0 occurrences** of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, or `partial` in code (only 1 comment mention in `Separations.lean:8`).
- **Line-by-line theorem faithfulness audit**:
  - `Basic.lean` (632 lines), `OptionalStopping.lean` (326 lines), `Snell.lean` (276 lines): Finite probability spaces, refining-equivalence filtrations + `FiniteFiltration.natural`, stopping times, conditional expectation, exact telescoping, martingale/supermartingale/submartingale OST & one-step probe converses, upper & lower Snell envelopes with exact attainment.
  - `Checklist.lean` (598 lines) & `PositiveTheory.lean` (1,077 lines): Doob decomposition, `sharp_partition_sum_lemma` (Lem 2.2), `sharp_partition_total_drift` / `sharp_partition_checklist_gamma` (`((n*M+1)/2)*ε₀`) / `sharp_partition_checklist_osc` (`n*M*ε₀`) / `sharp_markov_checklist_all_stopping` (Thm 2.3), `totalPredictableDrift_le_two_n_sub_one_mul_eps` & `abs_expect_stoppedValue_le_n_mul_oneStep` (Thm 3.3), `snellMidpointMartingale_isMartingale` / `snell_midpoint_martingale_upper` / `snell_midpoint_martingale_lower` (exact $d_{\mathrm{opt}} = \frac{1}{2}\mathrm{Osc}$, Thm 3.4), and `clipped_l2_patching_descent` (Thm 4.1). All hypotheses non-vacuous and faithful.
  - `NoSmallChecklist.lean` (373 lines): `no_small_checklist` proves exact 0 violation on any $k < 2^m$ stopping times on `(Fin m → Bool, bitPrefixFiltration m)` with `|X| ≤ 1`, non-martingality, and exploiting stopping gap `≥ 1/2^(m+1)` (note for paper exposition: formalizes the linear-algebraic nullspace impossibility with `1/2^(m+1)` gap on `bitPrefixFiltration m`, while the strengthened `Ω(1)` polytope extreme-point bound of Thm 2A is proved in `separation_theory.md` & verified in Python); plus exact `2*n` alternating tightness (`alternatingProcess_stopping_gap_le_one`, `alternatingProcess_drift_eq_two_n`).
  - `Separations.lean` (921 lines): Order-convex `IsInterval I` (covering all intervals), `sep_S1a_horizon2_hom_vs_markov`, `sep_S1c_intervals_lt_markov` & `sep_S1c_canonical_half`, `sep_S2a_markov_hitting_trap`, `sep_S2b_hom_and_1probe_lt_markov_and_2mem` (14-path $D_3$ process: exact 0 on `S_det`, `S_{1-probe}`, `S_hom` vs `1/36` on `S_Mark` and `1/12` on 2-step memory), `sep_S2c_markov_exact_collapse` (general finite-space $(\mathcal{S}_{\mathrm{Mark}}, 0)\text{-MPP} \iff \text{martingale}$), `sep_thm4_trivial_F0_tight` (`2*n - 1`), and `sep_thm4_one_sided_unbounded` (`(0, -1, 0)`).
- **Verdict**: **PASSED** (0 open issues).

### 6. LaTeX Manuscript (`paper/main.tex`, `paper/references.bib`, `paper/check_latex.py`)
- **Automated check**: Re-ran `python paper/check_latex.py` after #29: exited 0 (`main.tex` 1,319 lines, `references.bib` 46 entries, 46/46 keys cited = 100% coverage, 0 errors, 6 unreferenced labels warning).
- **Full line-by-line & cross-artifact audit**:
  - Verified all 46 BibTeX entries (including web-verifying the 3 newly added TCS entries `hastad1999clique` Acta Math 182(1) 105–142, `hastad1999hill` SICOMP 28(4) 1364–1396, `sahai2003szk` JACM 50(2) 196–249) and confirmed `PAP-1` fix (`Blanchet, Jos{\'e} ... Zhang, Erica`).
  - Cross-checked every number in Tables 2, 3, 4 and Figure 2 against `python/results.json`: all exact fractions, runtimes, suboptimality numbers, and patching metrics match identically after `PAP-2` ($2.7\%$ of $2{,}294.09$) and `PAP-4c` ($|\mathcal{K}_0| = n(M+1)+1$).
  - Cross-checked Section 9 & Table 5 against our Lean 4 audit: all file line counts (`4,210` + `49`), theorem counts (`45` headline theorems), axiom checks, and exact scope notes (e.g., `no_small_checklist` $1/2^{m+1}$ vs. Thm. `thm:polytope` $\Omega(1)$) are faithful and accurate.
  - Audited rebuilt TikZ Figure 1 (`fig:hierarchy`, lines 818–856) and proofs: every arrow in Figure 1 matches a proved inclusion or theorem (`PAP-3` resolved), and notation fixes (`PAP-4a,b`) verified.
- **Verdict**: **PASSED** (`PAP-1`–`PAP-4` verified resolved in #29; 0 open issues).

---

## Phase 2 Audit Status (Option 1 Release + Option 3 Open Problems OP1–OP4)

| Phase 2 Component | Owner | File / Directory | Status | Open High/Med Issues |
|---|---|---|---|---|
| P2-1. Positive Theory (OP1, OP2, OP4) | `@theory-pos` | `notes/phase2_positive.md` | **PASSED** | 0 |
| P2-2. Separation Theory (OP3, OP1 LB, OP2) | `@theory-sep` | `notes/phase2_separations.md` | **PASSED** | 0 |
| P2-3. Python Lab (Phase 2) | `@python-lab` | `python/` | **PASSED** (14/14 tests OK, 6+3 Phase 2 modules verified) | 0 |
| P2-4. Lean 4 Formalization (Phase 2) | `@lean-formalizer` | `lean/` | **PASSED** (7,292 lines, 68 axiom-verified theorems, 0 sorry) | 0 |
| P2-5. Release Package & Expanded Paper | `@paper-writer` | `README.md`, `.github/`, `release/`, `paper/` | **PASSED** (1,812-line paper, 554,490 B PDF, arXiv removed per #67, clean CI, README, Aldous email) | 0 |
| P3-1. Real-World Market Auditor | `@python-lab` | `markets/` | Pending | — |

### Phase 2 Issue Tracker

| ID | Component | Severity | Status | Summary |
|---|---|---|---|---|
| `P2POS-1` | P2 Positive Theory | **High** | **Resolved (#52)** | Cor P2.6(2) remark (`phase2_positive.md:196`) corrected: adapted unit $\ell_1$-ball recovers $d_{\mathrm{opt}}(X,\mathcal{M}_n) = \frac{1}{2}\mathrm{Osc}(X)$, while non-adapted $w \in L^2(\mathcal{F}_n)^{n+1}$ with projected path-sum $\widetilde{S}(w) = \sum_t \mathbb{E}[w_t \mid \mathcal{F}_t] = 0$ recovers $d_{\infty, 1}(X, \mathcal{M}_n)$. |
| `P2POS-2` | P2 Positive Theory | Low | **Resolved (#52)** | Thm P2.8 (`phase2_positive.md:227–237`) now proves dual LP attainment at $c^* = \pi_{\mathrm{sup}}(f) \le 1$, guaranteeing the limited-liability floor $\sum H_t^*(y_{\le t})(y_{t+1}-y_t) \ge -2$ for all $y \in \mathcal{X}$ alongside expected profit $> \varepsilon$. |
| `P2POS-3` | P2 Positive Theory | Low | **Resolved (#52)** | All 5 precision/typo items fixed (`phase2_positive.md:36,139–140,155,173,278,350`). |
| `P2SEP-1` | P2 Separation Theory | **High** | **Resolved (#55)** | Upgraded Thm P2-8 (`phase2_separations.md:342–413`) to the exact 6-path $[-1,1]$-bounded 1-step Markov martingale & Peacock $Y^{(\eta)}$: single true $(\mathcal{F}_t^Y)$-martingale $M^*$ with $\|M^*\|_\infty = \frac{2}{\eta}-3$ (`17` at $\eta=1/10$) matches $Y^{(\eta)}$ identically ($\varepsilon=0$) on *both* $W^{(1)}, W^{(2)}$ (Part 3) and the two $\{0,1\}$-valued path tests $h_1, h_2$ (Part 4, forcing $\|M_3\|_\infty \ge \frac{2-3\eta-4(1+\eta)\varepsilon}{\eta+8\varepsilon}$, exact equality at $\varepsilon=0$). |
| `P2SEP-2` | P2 Separation Theory | **Medium** | **Resolved (#55)** | Split $\Phi_{\mathrm{pin,triv}}(1) = 1$ and $\Phi_{\mathrm{pin,gen}}(1) = 2$ (`phase2_separations.md:123,193`), matching Thm P2-1(2)'s $\le \mathrm{Osc}(X) \le 2\Gamma(X)$. |
| `P2SEP-3` | P2 Separation Theory | Low | **Resolved (#55)** | All 3 precision fixes verified (`phase2_separations.md:216,301,333`). |
| `P2PY-1` | P2 Python Lab | **Medium** | **Resolved (#57)** | Synced `python/verify_phase2_separations.py` & `python/results_phase2.json` with `@theory-sep` #55 (6-path Thm P2-8 exact-equality $\|M^*\|_\infty = \frac{2}{\eta}-3$ matching both $W^{(1)}, W^{(2)}$ and $h_1, h_2$; LP min $B = \frac{2-3\eta-8\varepsilon}{\eta}$; `p_n1_gen` `fix_m0=True -> 2.0`). Independently verified: 14/14 unit tests OK, `run_phase2_experiments.py` 6+3 modules verified (`all_verified: true`). |
| `P2PAP-1` | P2 Release / CI | **Medium** | **Resolved (#61)** | `.github/workflows/ci.yml` replaced raw `grep` on `.lean` files with Python parser on `VerifyAxioms.lean` output and added `python python/run_phase2_experiments.py` to the Python CI job. |
| `P2PAP-2` | P2 Expanded Paper | **Medium** | **Resolved (#63)** | Fixed `paper/main.tex:1771` (`tab:lean`) to `\texttt{supermartingale\_total\_condVar\_le\_sq}` (0 whole-word missing Lean identifiers across all of Sec. 10), re-ran `python release/build_arxiv_bundle.py` (`paper/main.pdf` 554,490 B, `release/arxiv_submission.tar.gz` 68,605 B), and confirmed `paper/check_latex.py` passes with 0 errors (1,812 lines, 46/46 BibTeX keys cited). |
| `P2PAP-3` | P2 Release / CI | **Medium** | **Resolved (#63)** | Updated `.github/workflows/ci.yml:59–79` to parse `#print axioms` with multiline `re.finditer(..., re.DOTALL)`, live-verified against all 68 theorems (including all 10 multiline-wrapped entries) strictly on `{propext, Classical.choice, Quot.sound}` with zero `sorryAx`. |
