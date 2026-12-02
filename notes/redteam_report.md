# Red-Team Audit Report: "Martingale, for Practical Purposes" (MPP)

**Auditor**: `red-teamer`  
**Last Updated**: **ALL Phase 1 (6/6), Phase 2 (5/5), and Option 2 Real-World Market Auditor (`markets/`) components PASSED** with **0 open issues** across the entire project (**28 total issues opened and verified resolved**: 2 High, 13 Medium, 13 Low).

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
| P3-1. Real-World Market Auditor | `@python-lab` | `markets/` | **PASSED** (12 real datasets, 4/4 markets + 14/14 python tests OK, 0 leakage) | 0 |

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

### Option 2 Real-World Market Auditor (`markets/`) Verification Notes
- **Zero lookahead & leakage**: Verified line-by-line across `markets/data_fetch.py` and `markets/market_auditor.py` (strictly causal carry-forward Polymarket resampling; strict chronological 60% `TRAIN` / $n$-bar embargo / 40% strictly non-overlapping `TEST` splits; all quantile bin edges, barrier grids, Snell DP values, trade directions $s^* \in \{\pm 1\}$, and drift slopes $\hat{\mu}_{\mathrm{train}}$ fit strictly on `TRAIN`). Independently verified `test_zero_lookahead_canary` (+100× test mutation leaves every learned policy bit-for-bit identical).
- **Statistical & transaction-cost rigor**: Non-overlapping test windows (disjoint return intervals), circular block bootstrap (calendar-day clustered block bootstrap for pooled Polymarket), exact step-down Holm–Bonferroni correction, paired `excess_over_S_det` tests, and zero friction charged when $\tau = 0$ (`traded = tau_test > 0`).
- **Real data authenticity**: Verified all 12 SHA-256 checksums in `markets/data/manifest.json` and spot-checked genuine public API records (Polymarket contracts up to $82M volume, 20-year daily Yahoo Finance ETFs 2006–2026, Coinbase hourly/daily crypto 2021–2026).
- **Independent execution**: `python -m unittest discover -s markets -v` (**4/4 OK**, including both exact multiplicative & $[0,1]$ martingale null controls and AR(1) positive signal detection) and `python -m unittest discover -s python -v` (**14/14 OK**, untouched).
- **Key quantitative audit note**: Even the lone positive Holm-significant drift-neutralized cell (`BTC-USD_1h_24h` `S_bar`, $+79.9^*$ bps) is a bear-regime directional coincidence (`direction = -1` short barrier during the Q4 2026 crypto drawdown, scoring *below* pure short `const_24`'s $+88.9$ bps) rather than path-dependent timing edge—reinforcing the empirical EMH/MPP conclusion even more strongly.
- **Verdict**: **PASSED** (0 open issues).

---

## Phase 3 Audit Status (Frontier Open Problems $\mathrm{OP1}'$–$\mathrm{OP4}'$)

| Phase 3 Component | Owner | File / Directory | Status | Open High/Med Issues |
|---|---|---|---|---|
| P3-1. Positive Theory ($\mathrm{OP2}'$, $\mathrm{OP3}'$, $\mathrm{OP4}'$) | `@theory-pos` | `notes/phase3_positive.md` | **PASSED** | 0 |
| P3-2. Exact $\mathrm{OP1}'$ Constant & $\mathrm{OP2}'$ Burn-In LB | `@theory-sep` | `notes/phase3_op1prime.md` | **PASSED** | 0 |
| P3-3. Python Lab (Phase 3) | `@python-lab` | `python/` | **PASSED** (16/16 tests OK, 10/10 P3 modules verified) | 0 |
| P3-4. Lean 4 Formalization (Phase 3) | `@lean-formalizer` | `lean/` | **PASSED** (10,361 lines, 93 axiom-verified theorems, 0 sorry) | 0 |

### Phase 3 Issue Tracker

| ID | Component | Severity | Status | Summary |
|---|---|---|---|---|
| `P3POS-1` | P3 Positive Theory | **Medium** | **Resolved (#91)** | Thm P3.1 Step 4 (`phase3_positive.md:95–102`): defined $A := R\sqrt{\frac{32nML}{3N_1}} + \frac{74 n^2 MRL}{N_1}$ directly, giving $\mathcal{E}_0 \le \mathcal{E}^* \le 2A$, $\mathbb{E}[e_0(S_0)] \le \frac{1}{2}\mathcal{E}^* + A \le 2A$, and $\mathcal{E}_0 + \mathbb{E}[e_0(S_0)] \le 4A$ (exact same constants $2731$ and $1184$, verified). |
| `P3POS-2` | P3 Positive Theory | Low | **Resolved (#91)** | Thm P3.2(3) (`phase3_positive.md:147,161–163`) now explicitly assumes $\varepsilon_1, \gamma_1 \ge 0$ and sharpens the converse to $\max(\varepsilon_1, \Lambda\gamma_1) \le \frac{\varepsilon}{2}$; Thm P3.3 (`phase3_positive.md:172,181–182`) indexes MWU over signed pairs $\mathcal{A} = \mathcal{F} \times \{-1, +1\}$ ($|\mathcal{A}| = 2|\mathcal{F}| \ge 2$ always). |
| `P3SEP-1` | P3 Exact $\mathrm{OP1}'$ & $\mathrm{OP2}'$ LB | Low | **Resolved (#93)** | Thm P3-5 (`phase3_op1prime.md:238,244–246`) now explicitly states "deterministic transitions on all test/payoff steps and zero one-step payoff variance ($\mathrm{Var}(X_{t+1} \mid S_t) \equiv 0$ everywhere)", $X_t = 0$ on `wait`/test states, and `wait` staying in `wait` at step $n-1 \to n$. |

### Phase 3 Theory Verification Notes
- **`notes/phase3_positive.md` (`@theory-pos`) — PASSED (0 open issues)**:
  - **$\mathrm{OP2}'$ (Alg P3.1 & Thm P3.1)**: Verified Two-Way Quota-Subsampled Empirical-Model Snell DP (`N = O(n M R^2 \ln(nM/\delta)/\varepsilon^2 + n^2 M R \ln(nM/\delta)/\varepsilon)`), completely eliminating the Phase 2 $M^2$ burn-in factor via exact Markov generative-table coupling on deterministic quotas $k_t(s) = \max(0, \lfloor \frac{1}{2} N_t^{\mathrm{est}}(s) - 4L \rfloor)$. All conditional independence, Bernstein, Cauchy–Schwarz, AM–GM, and sample-complexity constants ($2731$, $1184$, $m_{\mathrm{val}}$) independently verified after `P3POS-1` fix (#91).
  - **$\mathrm{OP3}'$ (Lem P3.2a, Thm P3.2, Thm P3.3)**: Verified Hahn–Banach-free MWU regret bound ($e^{-x} \le 1 - x + x^2$ on $[-1/2, 1/2]$), complexity-preserving $(\mathcal{F}, \mathcal{H})$ superhedging/pseudo-martingale dichotomy (universal limited-liability floor $> -2$, profit $> \varepsilon/2$, exact soundness converse $\max(\varepsilon_1, \Lambda\gamma_1) \le \varepsilon/2$), and finite-$\mathcal{F}$ $K$-sparse exact martingale dichotomy after `P3POS-2` fix (#91).
  - **$\mathrm{OP4}'$ (Thm P3.4, Thm P3.5, Cor P3.6)**: Verified continuous-time non-Markov two-sided barrier checklist of size $O(B_0^3/\varepsilon^3 + 1)$ (diffusion-free, all 8 quantile cases + open-barrier DCT verified) and $d$-dim path-dependent feature checklist + explicit Doob-$L^2$ regularity $C_Z = \max(1, B_0) + 2\Sigma$ for $(X_t, m_t, M_t, \int_0^t X_r\,dr)$.
- **`notes/phase3_op1prime.md` (`@theory-sep`) — PASSED (0 open High/Med issues, 1 Low wording polish `P3SEP-1`)**:
  - **$\mathrm{OP1}'$ Exact Closed-Form Solution (Thm P3-1, Lem P3-2, Lem P3-3, Lem P3-4)**: Independently verified every algebraic step, recurrence, measurability/martingale projection, backward induction (including $n=1, 2$ boundary cases and $N_n = N_{n-1}$ a.s.), and exact `Fraction` caterpillar dual witnesses for $n = 1, \dots, 8$ ($\epsilon = 1/7$): exact $\ell_1 \le 1$ on every leaf, exact orthogonality to every basis martingale, and exact inner product $(1-\epsilon)\Phi(n)\epsilon^n$ matching all five upper bounds ($\Phi_{\mathrm{Osc}}(n) = \alpha_n$, $\Phi_{\mathrm{gen}}(n) = 2\alpha_n$, $\Phi_{\mathrm{triv}}(n) = 2\alpha_{n-1}+\beta_{n-1}$, $\Phi_{\mathrm{pin,triv}}(n) = 2(\alpha_{n-1}+\beta_{n-1})$, $\Phi_{\mathrm{pin,gen}}(n) = 2(\alpha_{n-1}+\beta_{n-1})+1$, yielding $c_{\mathrm{Osc}} = 1/3$ and $c_{\mathrm{gen}} = c_{\mathrm{triv}} = c_{\mathrm{pin,triv}} = c_{\mathrm{pin,gen}} = 2/3$).
  - **$\mathrm{OP2}'$ Zero-Variance Burn-In Lower Bound (Thm P3-5)**: Independently verified the exact occupancy schedule $\mathbb{P}(S_t = s) = \frac{p}{K}$, exact suboptimality identity $V_0^*(\theta) - \mathbb{E}_\theta[X_{\widehat{T}_D} \mid D] = \frac{pR}{K}\sum_{j=1}^K |\widehat{p}_j(D) - \mathbf{1}_{\{\theta_j=+1\}}|$ for arbitrary (even randomized/non-Markov) stopping times, missing-mass conditioning on $U_j$, and Bernoulli lower bound $N \ge \frac{(n-1)(M-3)R}{8\varepsilon} = \Omega(nMR/\varepsilon)$.
- **Phase 3 Python Lab (`python/verify_phase3.py`, `run_phase3_experiments.py`, `results_phase3.json`, `test_mpp_lab.py`) — PASSED (0 open issues)**:
  - Audited all 10 verification modules line-by-line for faithfulness & non-circularity; independently executed `python -m unittest discover -s python -v` (**16/16 OK**, 27.43s) and `python python/run_phase3_experiments.py` (**10/10 verified**, `all_verified: true`, 21.53s).
- **Phase 3 Lean 4 Formalization (`lean/PracticalMartingales/Phase3Duality.lean`, `Phase3OP1Prime.lean`, `VerifyAxioms.lean`) — PASSED (0 open issues)**:
  - Independently ran `lake build` (**exited 0**, 4,152 jobs) and `lake env lean VerifyAxioms.lean` (**exited 0**); parsed all **93/93** headline theorems (`45` Phase 1 + `23` Phase 2 + `25` new Phase 3) via multiline regex confirming strict dependence on `[propext, Classical.choice, Quot.sound]` with zero `sorryAx`.
  - Exact line counts & forbidden-token audit across all 14 `.lean` files: `10,253` library lines (`Phase3Duality.lean` 1,206 + `Phase3OP1Prime.lean` 1,832) + `108` `VerifyAxioms.lean` = **`10,361` total lines**, **0 forbidden tokens** (`sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`extern`/`partial`) in code.
  - Line-by-line audit of all 25 new Phase 3 theorem statements confirms 100% faithfulness and non-vacuity (`mwu_regret_bound`, `computational_superhedging_dichotomy`, `computational_superhedging_soundness`, `sparse_martingale_dichotomy`, `dual_bellman_terminal`/`step`, `op1prime_dual_backward_induction`, `op1prime_dual_osc/triv/pinned_upper`, `op1prime_primal_n2_upper`, and all 3 exact matching `op1prime_caterpillar_*_exact_lower` theorems for every $n$ and $\epsilon \in (0, 1)$).

---

## Phase 4 Audit Status ("Push Until It Breaks" — Frontiers A, B, C1, C2)

| Phase 4 Component | Owner | File / Directory | Status | Open High/Med Issues |
|---|---|---|---|---|
| P4-1. Frontiers B & C1 (Online MPP & Friction/TV) | `@theory-pos` | `notes/phase4_online_friction.md` | **PASSED** | 0 |
| P4-2. Frontiers A & C2 ($L^p$/$L\log L$ & Multi-Asset) | `@theory-sep` | `notes/phase4_lp_multidim.md` | **PASSED** | 0 |
| P4-3. Python Lab (Phase 4) | `@python-lab` | `python/` | **PASSED** (18/18 tests OK, 10/10 P4 modules verified) | 0 |
| P4-4. Lean 4 Formalization (Phase 4) | `@lean-formalizer` | `lean/` | **PASSED** (11,450 lines, 105 axiom-verified theorems, 0 sorry) | 0 |
| P4-5. Mega v3 Manuscript & Release | `@paper-writer` | `paper/`, `README.md`, `.github/` | **PASSED** (2,321-line paper, 699,572 B PDF, 48/48 refs, 105 Lean CI, privacy CLEAN) | 0 |

### Phase 4 Issue Tracker

| ID | Component | Severity | Status | Summary |
|---|---|---|---|---|
| `P4POS-1` | P4 Frontiers B & C1 | **Medium** | **Resolved (#102)** | Thm P4.2(2) proof (`phase4_online_friction.md:70`) replaced false $\frac{1}{2}\min$ step with exact AM–GM + Cauchy–Schwarz $\frac{ab}{a+b} \le \frac{a+b}{4} \le \frac{\sqrt{a^2+b^2}}{2\sqrt{2}} \le \frac{\|w\|_2}{2}$ (and made the same step explicit in Thm P4.3(1), line 95). |
| `P4POS-2` | P4 Frontiers B & C1 | Low | **Resolved (#102)** | All 3 precision fixes verified (`phase4_online_friction.md:28,66,121`: nonempty $\mathcal{S}$, $\ge T_-/(2T)$, $n \ge 2$ with strict exceedance for $n \ge 3$). |
| `P4SEP-1` | P4 Frontiers A & C2 | **Medium** | **Resolved (#104)** | Thm P4-3(1) (`phase4_lp_multidim.md:160–169`) closed the Brownian-vs-caterpillar filtration immersion step explicitly via independent Brownian increments $\implies \mathbb{E}[C_s \mid \mathcal{F}_{t_s}] = \mathbb{E}[C_s \mid \mathcal{G}_s] \in \mathcal{G}_{s-1} \subseteq \mathcal{F}_{t_{s-1}}$, proving orthogonality of the Lem P3-4 dual witness $W$ to all $(\mathcal{F}_{t_k})$-martingales. |
| `P4SEP-2` | P4 Frontiers A & C2 | Low | **Resolved (#104)** | Thm P4-2(2) (`phase4_lp_multidim.md:98`) explicitly justified $U_t, L_t$ being exact martingales on $t \le n-1$ for $X_{\mathrm{start}}^{(n,q)}$, so $A_{n-1}^U = A_{n-1}^L = 0$ and $N_{n-1} = U_{n-1} - L_{n-1} = 2q\mathbf{1}_{E_{n-1}}$. |

### Phase 4 Verification Notes
- **Phase 4 Python Lab (`python/verify_phase4.py`, `run_phase4_experiments.py`, `results_phase4.json`, `test_mpp_lab.py`) — PASSED (0 open issues)**:
  - Audited all 10 verification modules (5 Frontiers B & C1 + 5 Frontiers A & C2) line-by-line; independently executed `python -m unittest discover -s python -v` (**18/18 OK**, 30.41s) and `python python/run_phase4_experiments.py` (**10/10 verified**, `all_verified: true`, 2.46s).
- **Phase 4 Lean 4 Formalization (`lean/PracticalMartingales/Phase4Frontiers.lean` 1,074 lines, `PracticalMartingales.lean` 13 lines, `VerifyAxioms.lean` 122 lines) — PASSED (0 open issues)**:
  - Independently ran `lake build` (**exited 0**, 4,154 jobs) and `lake env lean VerifyAxioms.lean` (**exited 0**); multiline regex parsed all **105/105** headline theorems (`45` Phase 1 + `23` Phase 2 + `25` Phase 3 + `12` Phase 4) confirming strict dependence on `[propext, Classical.choice, Quot.sound]` with zero `sorryAx`.
  - Exact line counts across all 15 `.lean` files: `11,328` library lines + `122` `VerifyAxioms.lean` = **`11,450` total lines**, **0 forbidden tokens** in code.
  - Line-by-line audit of all 12 new `Phase4Frontiers.lean` theorems confirms 100% faithfulness and non-vacuity (`frictionMidpoint_isMartingale`, `friction_snell_midpoint_upper`/`lower` for arbitrary adapted $\phi$ & arbitrary stopping times $\tau$, `pathwise_tv_trading_upper`/`lower`, `three_norm_trinity_n2_unbounded`, `online_endogenous_det_breakdown`, `online_value_stopping_ece_identity`, `multidim_l1_tetrahedron_three_quarters`, `multidim_l2_triangle_jung`, `multidim_linf_coord_upper`, and `multidim_linf_exact_d_over_2`).
- **Mega v3 Manuscript & Release (`paper/main.tex`, `paper/main.pdf`, `paper/references.bib`, `paper/check_latex.py`, `README.md`, `.github/workflows/ci.yml`) — PASSED (0 open issues)**:
  - Independently ran `python paper/check_latex.py` (**0 errors**, 2,321 lines, 103 labels, 48/48 BibTeX keys cited = 100% coverage; `paper/main.pdf` = 699,572 B); web-verified both new BibTeX entries (`jung1901kleinste` Crelle 123:241–257, `qiao2021stronger` STOC 2021:456–466).
  - Verified all 14 highlight rows in `README.md` match the exact compiled theorem numbers in `paper/main.tex` (`Thm. 3.3` through `Thm. 9.10`), all Lean identifiers in `sec:lean` match `lean/` declarations, all Python numbers/tables/TikZ plots match `results*.json`, `.github/workflows/ci.yml` runs all 4 Python runners + 18 tests + 105-theorem multiline Lean axiom check + Tectonic PDF, candid Author's Note intact, and privacy/PII scan CLEAN (0 hits).

---

## Phase 5 Audit Status (Boss Peaks A & B: Computational FTAP & Universal Banach Geometry)

| Phase 5 Component | Owner | File / Directory | Status | Open High/Med Issues |
|---|---|---|---|---|
| P5-1. Peak A: Computational FTAP & Market Making | `@theory-pos` | `notes/phase5_cftap.md` | **PASSED** (0 issues on first pass!) | 0 |
| P5-2. Peak B: Universal Banach Geometry ($\Psi_E(n) = \frac{1}{2}\pi_1(\mathrm{id}_E)$) | `@theory-sep` | `notes/phase5_euclidean_exact.md` | **PASSED** (0 issues on first pass!) | 0 |
| P5-3. Python Lab (Phase 5) | `@python-lab` | `python/verify_phase5.py`, `run_phase5_experiments.py`, `results_phase5.json`, `test_mpp_lab.py` | **PASSED** (0 issues on first pass!) | 0 |
| P5-4a. Lean 4 Formalization (Peak A: C-FTAP & AMM) | `@lean-formalizer` | `lean/PracticalMartingales/Phase5CFTAP.lean` | **PASSED** (0 issues on first pass!) | 0 |
| P5-4b. Lean 4 Formalization (Peak B: Banach Geometry) | `@lean-formalizer` | `lean/PracticalMartingales/Phase5Banach.lean` | **PASSED** (0 issues on first pass!) | 0 |
| P5-5. v4 Dual-Paper Release (`main.tex` & `short_paper.tex`) | `@paper-writer` | `paper/`, `README.md`, `ci.yml`, `release/` | **PASSED** (0 issues on first pass!) | 0 |

### Phase 5 Verification Notes
- **`notes/phase5_cftap.md` (`@theory-pos`, Peak A) — PASSED (0 open issues)**:
  - **Thm P5.1 (Constructive Entropic / KL Practical FTAP)**: Independently verified elementary $e^{-x} \le 1 - x + x^2$ on $[-1/2, 1/2]$, per-step log-partition drop $< -\varepsilon^2/(4B^2)$, strict integer inequality $k < \lceil 4\Delta B^2/(3\varepsilon^2)\rceil \implies k\eta\varepsilon < 2\Delta/3 \implies \mathrm{KL}(\mathbb{Q}^* \| \mathbb{P}) \le \Delta$, density bounds $e^{\pm 4\Delta B/(3\varepsilon)}$, CARA arbitrage $\mathbb{E}_{\mathbb{P}}[e^{-W_{H^*}}] < e^{-\Delta/3}$, and exact Gibbs variational soundness converse.
  - **Thm P5.2 (Constructive $\kappa$-Good-Deal Practical FTAP & DMW Recovery)**: Independently verified box-projected boosting onto $[1, \kappa]$ (zero simplex projection, non-expansive $L^2$ descent), Bernardo–Ledoit good-deal arbitrage $\mathbb{E}[(W_{H^*})_+] - \kappa\mathbb{E}[(W_{H^*})_-] > \varepsilon/2$, exact $\varepsilon/(2\kappa)$ soundness converse, $L^2$-closedness/convexity of $\mathcal{D}_{\mathrm{BL}}(\kappa)$ for exact minimax duality, and finite-space Dalang–Morton–Willinger FTAP limit.
  - **Thm P5.3 (Pricing-Kernel Separations)**: Verified unique parity-noise EMM ($\kappa = (1-\eta)/\eta$, $\mathrm{KL} = \frac{1}{2}\ln\frac{1}{4\eta(1-\eta)}$) vs. $(n-2)$-memory & Parseval sub-exponential $\kappa=1$ PEMM, and the PRG pricing-kernel circuit-complexity separation (exact constant-$\kappa$ EMM $Z^*$, valid $(\mathcal{F}_t)$-stopping times $T^\pm = J + \mathbf{1}_{A_\pm}$, generalized Bayes rule, entropy chain rule, and $\Gamma^{\mathbb{Q}} \ge \frac{9(1-2\eta)}{64\kappa} - \mathrm{negl}(\lambda)$ for arbitrary $\kappa \ge 1$).
  - **Thm P5.4 (LMSR / Bregman AMM)**: Verified both-signs convexity/smoothness unwinding bound ($\Gamma_{\mathcal{S}}(X) \le \sqrt{2\beta\eta_{\mathrm{eq}}/b}$, $=\sqrt{\eta_{\mathrm{eq}}/(2b)}$ for LMSR) and Fenchel–Young Bregman worst-case loss bound ($\sum_{t<n}(\mathbb{E}[h_t(Y-X_t)])^2 \le 2\beta D_{\max} = \frac{\ln 2}{2}$).
- **`lean/PracticalMartingales/Phase5CFTAP.lean` (`@lean-formalizer`, Peak A Lean 4) — PASSED (0 open issues)**:
  - Independently ran `lake build` (exit 0, 4,156 jobs, **0 warnings** in `Phase5CFTAP.lean`) and `lake env lean VerifyAxioms.lean` (exit 0); multiline regex verified all **114/114** headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]` (0 `sorryAx`).
  - Exact Lean 4 counts across 16 files: `12,991` library lines (`Phase5CFTAP.lean` = 1,662 lines, `PracticalMartingales.lean` = 14 lines) + `133` `VerifyAxioms.lean` = **`13,124` total lines**, **0 forbidden tokens** in code.
  - Line-by-line audit of all 9 new headline theorems (`gibbs_variational_inequality`, `entropic_practical_ftap_dichotomy`, `entropic_practical_ftap_soundness`, `good_deal_practical_ftap_dichotomy`, `good_deal_practical_ftap_soundness`, `good_deal_weak_duality`, `parity_noise_unique_emm_separation`, `amm_equilibrium_liquidity_mpp`, `amm_bounded_loss_self_calibration`) confirms 100% mathematical faithfulness to `notes/phase5_cftap.md` and complete non-vacuity.
- **`notes/phase5_euclidean_exact.md` (`@theory-sep`, Peak B) — PASSED (0 open issues)**:
  - **Lemma P5-B0 (Pietsch Domination & Weighted-Ball Lifting)**: Verified Hahn–Banach / Riesz separation for finite-dimensional $E$, and $(L^1(B_{E^*}, \nu))^* = L^\infty(B_{E^*}, \nu)$ lifting (handles degenerate/non-spanning $\nu$ cleanly).
  - **Thm P5-B1 (Exact Multi-Asset Pathwise-TV Duality)**: Verified randomized-stopping decomposition $\mathcal{W}_{\mathrm{opt}}(E^*) = \{(p_t \mathbf{u}_t)\}$ (including slack $p_n$ and $\{p_t=0\}$), Sion minimax, and summation-by-parts bijection $\mathbf{W}_t = \mathbf{H}_t - \mathbf{H}_{t+1}$.
  - **Thm P5-B2 (Universal Exact $n = 2$ Identity & Deterministic All-$n$)**: Verified the 5-line adapted Pietsch lift ($h_2 = \frac{1}{2} h_1 + r$, $|r(u)| \le \frac{C - |h_1(u)|}{2}$, $|g_0|+|g_1|+|g_2| = |h_1| + \max(2|r|, |h_1|) \le C$), exact $\Psi_E^{\mathrm{triv}}(2) = \Psi_E^{\mathrm{gen}}(2) = \frac{1}{2}\pi_1(\mathrm{id}_E)$, $n = 1$ formulas ($\Psi_E^{\mathrm{triv}}(1) = \frac{1}{2}$, $\Psi_E^{\mathrm{gen}}(1) = \frac{1}{2}\pi_1(\mathrm{id}_E)$), and the 3-line deterministic barycenter + Tonelli bound $\mathbb{E}[|Y - Y'|] \le \frac{1}{2}(b_u - a_u)$.
  - **Thm P5-B3 (Universal All-Horizon Pinning & $n = 3$ Tightening)**: Verified 4-line greedy lift ($2C \implies \Psi_E^{\mathrm{gen}}(n) \le \pi_1(\mathrm{id}_E)$ for all $n \ge 2$) and balanced $n = 3$ lift ($x + \|\mathbf{H}_2\|_{E^*} + 2\min(a_2, a_3) \le \frac{3}{2} \implies \Psi_E^{\mathrm{gen}}(3) \le \frac{3}{4}\pi_1(\mathrm{id}_E)$).
  - **Thm P5-B4 (Exact Closed-Form $\pi_1(\mathrm{id}_E)$ & Odd-Dim Coincidence)**: Independently verified exact `Fraction` values for $d = 1..10$, 3-line $S_d$-permutation convexity proof of $\pi_1(\mathrm{id}_{\ell_1^d}) = \frac{d}{K_d} = \frac{2^{2\lfloor d/2 \rfloor}}{\binom{2\lfloor d/2 \rfloor}{\lfloor d/2 \rfloor}}$, odd-dimension equality $\pi_1(\mathrm{id}_{\ell_2^{2m+1}}) = \pi_1(\mathrm{id}_{\ell_1^{2m+1}})$, and strict even-dimension monotonicity $a_{m+1}/a_m = \frac{4m^2+4m+1}{4m^2+4m} > 1 \implies \pi_1(\mathrm{id}_{\ell_2^{2m}}) < \pi_1(\mathrm{id}_{\ell_1^{2m}})$.
  - **Thm P5-B5 (Exact $n = 3$ Phase Transition on $H_5 \subset \ell_1^6$)**: Independently verified in exact `Fraction` arithmetic & HiGHS LP: zero-sum in $H_5$, $\mathrm{Osc}(Z^{(k)}) = 1$ ($\forall k=1..6$), sign-certificate cancellation $\sum p_t U_{k,t}(0) = +\frac{1}{5}$ / $(1) = -\frac{1}{5}$, exact LP optima $d_{\mathrm{opt}, H_5}(\mathbf{Z}) = \frac{16}{5}$ and $d_{\mathrm{opt}, \ell_1^6}(\mathbf{Z}) = 3$ ($\kappa_3 \ge \frac{16}{15} > 1$), linear-operator bound $\ge \frac{8}{15} > \frac{1}{2}$, $\|2e_k\|_{H_5^*} = 1$, and Remark ($\mathrm{Osc}_{H_5}^{\mathrm{weak}}(\mathbf{Z}) = 4$, $\frac{1}{2}\pi_1(\mathrm{id}_{H_5}) \ge \frac{5}{4} > 0.80$).
  - **Thm P5-B6 (Multi-Asset Pathwise Distance $\Phi_E(n)$)**: Verified exact $n = 1$, tensor-caterpillar lower bounds $\alpha_n \pi_1(\mathrm{id}_E)$ (general $\mathcal{F}_0$) and $\alpha_{n-1} \pi_1(\mathrm{id}_E)$ (trivial $\mathcal{F}_0$, $n \ge 2$), universal upper bound $(n+1)\Psi_E^{\mathrm{gen}}(n)$, and exact all-$n$, all-$d$ $\Phi_{\ell_\infty^d}^{\mathrm{gen}}(n) = d\,\alpha_n$.
- **Phase 5 Python Lab (`python/verify_phase5.py` 1,272 lines, `run_phase5_experiments.py`, `results_phase5.json`, `test_mpp_lab.py`) — PASSED (0 open issues)**:
  - Audited all 9 verification modules (4 Peak A + 5 Peak B) line-by-line for non-circularity, exact rational checks, independent primal/dual LPs, and faithfulness to `notes/phase5_cftap.md` and `notes/phase5_euclidean_exact.md`.
  - Independently executed `python -m unittest discover -s python -v` (**20/20 OK**, 31.88s) and `python python/run_phase5_experiments.py` (**9/9 verified**, `all_verified: true`, 1.96s).
- **`lean/PracticalMartingales/Phase5Banach.lean` (`@lean-formalizer`, Peak B Lean 4) — PASSED (0 open issues)**:
  - Independently ran `lake build` (exit 0, 4,158 jobs, **0 warnings** in `Phase5Banach.lean`) and `lake env lean VerifyAxioms.lean` (exit 0); multiline regex verified all **124/124** headline theorems (`45` Phase 1 + `23` Phase 2 + `25` Phase 3 + `12` Phase 4 + `9` Peak A + `10` Peak B) depend strictly on `[propext, Classical.choice, Quot.sound]` (0 `sorryAx`).
  - Exact Lean 4 counts across 17 files: `15,259` library lines (`Phase5Banach.lean` = 2,267 lines, `PracticalMartingales.lean` = 15 lines) + `145` `VerifyAxioms.lean` = **`15,404` total lines**, **0 forbidden tokens** in code.
  - Line-by-line audit of all 10 new headline theorems (`multiAsset_pathwise_tv_weak_duality`, `banach_n2_adapted_lift_domination`, `banach_deterministic_all_n_domination`, `banach_all_n_pietsch_lift`, `banach_n3_pietsch_lift`, `l1_pietsch_domination_exact`, `l1_khintchine_binomial_exact`, `phase_transition_n3_H5_subspace`, `phase_transition_n3_no_linear_half`, `banach_pathwise_n1_and_tensor_lower`) confirms 100% mathematical faithfulness to `notes/phase5_euclidean_exact.md` (including every entry of `h5Proc` and `h5Sign`) and complete non-vacuity.
- **v4 Dual-Paper Release (`paper/short_paper.tex` / `.pdf`, `paper/main.tex` / `.pdf`, `paper/references.bib`, `paper/check_latex.py`, `README.md`, `.github/workflows/ci.yml`, `release/aldous_outreach_email.md`) — PASSED (0 open issues)**:
  - Independently ran `python paper/check_latex.py` (**0 errors**): `short_paper.tex` (407 lines, 23 labels, 12 citations, `short_paper.pdf` = 220,191 B) and `main.tex` (2,651 lines, 113 labels, **54/54 BibTeX keys cited = 100%**, `main.pdf` = 804,836 B).
  - Independently web-verified all 6 new BibTeX entries (`bernardo2000gain`, `dalang1990equivalent`, `diestel1995absolutely`, `frittelli2000minimal`, `hanson2003combinatorial`, `pietsch1967absolut`) — 100% authentic and exact.
  - Verified zero chronological "Phase 1–5" prose seams in both manuscripts, clean `\tableofcontents` / Crown-Jewel overview / Master Notation Table / `\emph{Proof idea.}` exposition, exact match between all 15 `README.md` theorem rows and compiled `main.tex` theorem numbers (`Thm. 3.3`–`Thm. 9.14`), exact match of all Lean 4 line counts/identifiers (`15,404` lines, `124` theorems) and Python results (`59` modules, `20` unit tests), updated CI (20 tests + 59 modules + 124-theorem multiline Lean audit + both PDFs), synced `release/aldous_outreach_email.md`, intact candid Author's Note (`OrjanLax345`), and **0 PII/privacy hits** across all 9 files including both compiled PDFs.
