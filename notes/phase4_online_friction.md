# Phase 4 Positive & Breaking-Point Theory: Online Adversarial MPP (Frontier B) and Friction / Multi-Switching Trading (Frontier C1)

This note pushes the theory of Martingales for Practical Purposes into two new frontiers—**Online / Adversarial Sequential Stopping-Time Calibration (Frontier B)** and **Friction-Adjusted Stopping & Bounded-TV Multi-Switching Trading (Frontier C1)**—identifying both where sharp positive theorems survive and the exact breaking points where the mathematics genuinely shatters. Phase 1–3 notes remain untouched.

---

## 1. Frontier B: Online / Adversarial Practical Martingales

We drop the fixed probability measure $\mathbb{P}$ and consider an adversarial $T$-episode sequential prediction game ($r = 1, \dots, T$) of horizon $n \ge 1$.

### 1.1 Episodic Adversarial Forecasting Game & Empirical MPP Gap

In each episode $r \in \{1, \dots, T\}$, an **Adaptive Adversary** and a **Forecaster** interact over steps $t = 0, 1, \dots, n$:
- At each step $t \in \{0, \dots, n-1\}$, the adversary first reveals an observable context/state $S_t^{(r)}$ (forming episode history $H_{r, t} := (S_0^{(r)}, \dots, S_t^{(r)})$), and the forecaster then outputs a prediction $X_t^{(r)} \in [0, 1]$ (deterministically, or drawn from a distribution $q_{r, t} \in \Delta([0, 1])$).
- At step $t = n$, the adversary reveals the true terminal outcome $X_n^{(r)} := Y^{(r)} \in [0, 1]$ (chosen adaptively based on all past episodes $1, \dots, r-1$ and—for a *deterministic* forecaster—the current predictions $X_0^{(r)}, \dots, X_{n-1}^{(r)}$; for a *randomized* forecaster, before the current round's independent coin flip $X_{n-1}^{(r)} \sim q_{r, n-1}$ is revealed, standard in online calibration).

Let $\widehat{\mathbb{P}}_T := \frac{1}{T}\sum_{r=1}^T \delta_{\text{episode } r}$ denote the empirical distribution across the $T$ realized episodes. For any stopping class $\mathcal{S}$, the **online $(\mathcal{S}, \varepsilon)$-MPP error** is the empirical optional-stopping gap:
$$\Gamma_{\mathcal{S}}(\widehat{\mathbb{P}}_T) := \sup_{\tau \in \mathcal{S}} \left|\frac{1}{T}\sum_{r=1}^T \big(X_\tau^{(r)} - X_0^{(r)}\big)\right|.$$
We distinguish two fundamentally different classes of stopping times:
- **Exogenous stopping times**: $\mathbf{1}_{\{\tau > t\}}$ depends only on $(H_{r, 0}, \dots, H_{r, t})$ and *strictly earlier* predictions $(X_0^{(r)}, \dots, X_{t-1}^{(r)})$—not on $X_t^{(r)}$ itself.
- **Endogenous (self-referential) stopping times**: $\mathbf{1}_{\{\tau > t\}}$ inspects the forecaster's *own current prediction* $X_t^{(r)}$ (e.g., value-bin probes $\tau_{t, \{X_t \in B_j\}}$ or threshold hitting times $\tau_a = \inf\{t : X_t \ge a\} \wedge n$).

### 1.2 Exogenous Stopping Classes: Deterministic $O(T^{-1/2})$ Calibration & Fast Partition Approachability

**Theorem P4.1 (Deterministic Online MPP for Exogenous Stopping Classes & Partition Checklists)** `[Lean 4]` `[Python]`  
Against any adaptive adversary in the $T$-episode horizon-$n$ game ($T \ge 1$, $X_t^{(r)} \in [0, 1]$):
1. **(Arbitrary Finite Nonempty Exogenous Class $\mathcal{S}$ — Zero $n$-Dependence)**  
   For any finite nonempty exogenous stopping class $\mathcal{S}$, run Hedge (`Lemma P3.2a`) over the signed-pair set $\mathcal{A} := \mathcal{S} \times \{-1, +1\}$ ($|\mathcal{A}| = 2|\mathcal{S}| \ge 2$) with step size $\eta := \min\!\big(\frac{1}{2}, \sqrt{\frac{\ln(2|\mathcal{S}|)}{T}}\big)$. In episode $r$, at step $t \in \{0, \dots, n-1\}$, compute the continuation weight $W_{r, t} := \sum_{(\tau, s) \in \mathcal{A}} p^{(r)}(\tau, s)\, s\,\mathbf{1}_{\{\tau > t\}}$ and output the **deterministic** prediction
   $$X_t^{(r)} := \mathbf{1}_{\{W_{r, t} > 0\}} \in \{0, 1\}.$$
   At episode end, feed losses $\ell_r(\tau, s) := -s(X_\tau^{(r)} - X_0^{(r)}) \in [-1, 1]$ to Hedge. Then deterministically (for every adversarial sequence and every $T \ge 1$):
   $$\sup_{\tau \in \mathcal{S}} \left|\frac{1}{T}\sum_{r=1}^T \big(X_\tau^{(r)} - X_0^{(r)}\big)\right| \le 2\sqrt{\frac{\ln(2|\mathcal{S}|)}{T}}.$$
2. **(Exponentially Large Exogenous Partition Classes $\mathcal{T}_{\mathrm{cont}}(\sigma(\mathcal{P}))$ in $O(n)$ Time/Episode)**  
   Let $\mathcal{P} = (\mathcal{P}_t)_{t=0}^{n-1}$ be exogenous partitions of sizes $|\mathcal{P}_t| = M_t \ge 1$ (inducing up to $2^{\sum_t M_t}$ continuation-measurable stopping times!). Maintain cumulative cell drifts $G_{t, A}^{(r)} := \sum_{j=1}^r \mathbf{1}_{\{H_{j, t} \in A\}}(X_{t+1}^{(j)} - X_t^{(j)})$ ($G_{t, A}^{(0)} := 0$). In episode $r$, upon observing the active cell $A_{r, t} \in \mathcal{P}_t$ at step $t$, output the **deterministic** $O(1)$-time prediction
   $$X_t^{(r)} := \mathbf{1}_{\{G_{t, A_{r, t}}^{(r-1)} > 0\}} \in \{0, 1\}.$$
   Then deterministically (with zero randomization and zero log factors!):
   $$\sup_{\tau \in \mathcal{T}_{\mathrm{cont}}(\sigma(\mathcal{P}))} \left|\frac{1}{T}\sum_{r=1}^T \big(X_\tau^{(r)} - X_0^{(r)}\big)\right| \le \widehat{D}_{\mathcal{P}}(T) := \frac{1}{T}\sum_{t=0}^{n-1}\sum_{A \in \mathcal{P}_t} \big|G_{t, A}^{(T)}\big| \le \frac{1}{\sqrt{T}}\sum_{t=0}^{n-1}\sqrt{M_t}.$$
   In particular, when $M_t \equiv M$, this achieves $\le n\sqrt{M/T}$ in $O(n)$ per-episode time (improving on Hedge over the checklist $\mathcal{K}(\mathcal{P})$ + Phase 1 Theorem 2.3, which yields $O(n M\sqrt{\ln(nM)/T})$).

*Proof.*
1. For every episode $r$ and every step $t \in \{0, \dots, n-1\}$, because $X_{t+1}^{(r)} \in [0, 1]$ and $X_t^{(r)} = \mathbf{1}_{\{W_{r, t} > 0\}}$: if $W_{r, t} > 0$ then $W_{r, t}(X_{t+1}^{(r)} - 1) \le 0$, and if $W_{r, t} \le 0$ then $W_{r, t}(X_{t+1}^{(r)} - 0) \le 0$. By Phase 1 Theorem 1.1 (exact telescoping):
   $$\mathbb{E}_{(\tau, s) \sim p^{(r)}}[-\ell_r(\tau, s)] = \sum_{(\tau, s) \in \mathcal{A}} p^{(r)}(\tau, s)\,s\sum_{t=0}^{n-1} \mathbf{1}_{\{\tau > t\}}\big(X_{t+1}^{(r)} - X_t^{(r)}\big) = \sum_{t=0}^{n-1} W_{r, t}\big(X_{t+1}^{(r)} - X_t^{(r)}\big) \le 0.$$
   If $T < 4\ln(2|\mathcal{S}|)$, then $2\sqrt{\ln(2|\mathcal{S}|)/T} > 1 \ge \Gamma_{\mathcal{S}}(\widehat{\mathbb{P}}_T)$ holds trivially since $X_t^{(r)} \in [0, 1]$. Otherwise $\eta = \sqrt{\ln(2|\mathcal{S}|)/T} \le 1/2$, and Phase 3 Lemma P3.2a ($M_{\mathrm{loss}} = 1$) gives, for every $(\tau^*, s^*) \in \mathcal{A}$,
   $$\frac{1}{T}\sum_{r=1}^T s^*\big(X_{\tau^*}^{(r)} - X_0^{(r)}\big) = \frac{1}{T}\sum_{r=1}^T (-\ell_r(\tau^*, s^*)) \le \frac{1}{T}\sum_{r=1}^T \mathbb{E}_{p^{(r)}}[-\ell_r] + \eta + \frac{\ln(2|\mathcal{S}|)}{\eta T} \le 2\sqrt{\frac{\ln(2|\mathcal{S}|)}{T}}.$$
2. Fix $t \in \{0, \dots, n-1\}$ and define the Euclidean potential $\Phi_{r, t} := \sum_{A \in \mathcal{P}_t} (G_{t, A}^{(r)})^2$ ($\Phi_{0, t} = 0$). Because $\mathcal{P}_t$ is a partition, only the single cell $A = A_{r, t}$ updates in episode $r$, and by the sign choice $X_t^{(r)} = \mathbf{1}_{\{G_{t, A_{r, t}}^{(r-1)} > 0\}}$ we have $G_{t, A_{r, t}}^{(r-1)}(X_{t+1}^{(r)} - X_t^{(r)}) \le 0$ and $(X_{t+1}^{(r)} - X_t^{(r)})^2 \le 1$. Hence
   $$\Phi_{r, t} - \Phi_{r-1, t} = 2\,G_{t, A_{r, t}}^{(r-1)}\big(X_{t+1}^{(r)} - X_t^{(r)}\big) + \big(X_{t+1}^{(r)} - X_t^{(r)}\big)^2 \le 1.$$
   Summing over $r = 1, \dots, T$ gives $\Phi_{T, t} \le T$. By Cauchy–Schwarz over $A \in \mathcal{P}_t$, $\sum_{A \in \mathcal{P}_t} |G_{t, A}^{(T)}| \le \sqrt{M_t \Phi_{T, t}} \le \sqrt{M_t T}$. Summing over $t = 0, \dots, n-1$, dividing by $T$, and applying Phase 1 Theorem 1.1 to $\widehat{\mathbb{P}}_T$ (noting $\mathbf{1}_{\{\tau > t\}}$ is constant on each atom of $\mathcal{P}_t$ for $\tau \in \mathcal{T}_{\mathrm{cont}}(\sigma(\mathcal{P}))$) yields the bound. $\square$

### 1.3 Endogenous Value-Bin Stopping Times: Deterministic Breakdown vs. Randomized Recovery

As soon as stopping times inspect the forecaster's *own prediction* $X_t^{(r)}$, determinism shatters immediately—even at $n = 1$ with just 2 stopping times—while a simple randomized boundary-straddling scheme recovers $O(n\sqrt{M/T})$ on any fixed $M$-bin value partition.

**Theorem P4.2 (Endogenous Fixed-$M$-Bin Value Stopping — Deterministic Breakdown & Randomized Recovery)** `[Lean 4]` `[Python]`  
1. **(Deterministic Breakdown at $n = 1, M = 2$)**  
   Consider $n = 1$ and the two value-threshold stopping times $\tau_+ := \mathbf{1}_{\{X_0 \ge 1/2\}}$ and $\tau_- := \mathbf{1}_{\{X_0 < 1/2\}}$. For **every** deterministic forecaster and **every** $T \ge 1$, there exists an adaptive adversary forcing
   $$\max\!\left(\left|\frac{1}{T}\sum_{r=1}^T \big(X_{\tau_+}^{(r)} - X_0^{(r)}\big)\right|,\; \left|\frac{1}{T}\sum_{r=1}^T \big(X_{\tau_-}^{(r)} - X_0^{(r)}\big)\right|\right) \ge \frac{1}{4}.$$
2. **(Randomized Boundary-Straddling Recovery for Any Fixed $M$-Bin Partition)**  
   Let $\mathcal{P}_{\mathrm{val}} = \{B_1, \dots, B_M\}$ be any fixed partition of $[0, 1]$ into $M \ge 2$ contiguous intervals $B_1 = [b_0, b_1), \dots, B_{M-1} = [b_{M-2}, b_{M-1}), B_M = [b_{M-1}, b_M]$ ($0 = b_0 < b_1 < \dots < b_M = 1$, minimum width $w_{\min} := \min_j (b_j - b_{j-1}) > 0$). Set precision $\delta_{\mathrm{gap}} := \min\!\big(\frac{w_{\min}}{2}, \frac{1}{T}\big)$. In episode $r$, at each step $t \in \{0, \dots, n-1\}$ independently (using only past episodes $1, \dots, r-1$), let $w_j := G_{t, j}^{(r-1)} = \sum_{i < r} \mathbf{1}_{\{X_t^{(i)} \in B_j\}}(X_{t+1}^{(i)} - X_t^{(i)})$ and draw $X_t^{(r)} \sim q_{r, t}$ as follows:
   - If $w_1 \le 0$: output $X_t^{(r)} := 0 \in B_1$ deterministically;
   - Else if $w_M \ge 0$: output $X_t^{(r)} := 1 \in B_M$ deterministically;
   - Else ($w_1 > 0 > w_M$): pick $j^* \in \{1, \dots, M-1\}$ with $w_{j^*} \ge 0 \ge w_{j^*+1}$ (not both $0$), and draw $X_t^{(r)} = b_{j^*} - \delta_{\mathrm{gap}} \in B_{j^*}$ with probability $\frac{|w_{j^*+1}|}{w_{j^*} + |w_{j^*+1}|}$ and $X_t^{(r)} = b_{j^*} \in B_{j^*+1}$ with probability $\frac{w_{j^*}}{w_{j^*} + |w_{j^*+1}|}$.

   Then against any adaptive adversary (choosing $Y^{(r)}$ before $X_{n-1}^{(r)}$ is realized):
   $$\mathbb{E}\!\left[\sup_{\tau \in \mathcal{T}_{\mathrm{cont}}(\sigma(\mathcal{P}_{\mathrm{val}}))} \left|\frac{1}{T}\sum_{r=1}^T \big(X_\tau^{(r)} - X_0^{(r)}\big)\right|\right] \le \mathbb{E}\big[\widehat{D}_{\mathcal{P}_{\mathrm{val}}}(T)\big] \le n\left(\sqrt{\frac{M}{T}} + \frac{\sqrt{M}}{T}\right).$$

*Proof.*
1. Because the forecaster is deterministic, in each episode $r$ the adversary observes $X_0^{(r)} \in [0, 1]$ and sets $X_1^{(r)} := 0$ if $X_0^{(r)} \ge 1/2$ and $X_1^{(r)} := 1$ if $X_0^{(r)} < 1/2$. Let $T_+ := |\{r : X_0^{(r)} \ge 1/2\}|$ and $T_- := T - T_+$. Then $\frac{1}{T}\sum_{r=1}^T (X_{\tau_+}^{(r)} - X_0^{(r)}) \le -\frac{T_+}{2T}$ and $\frac{1}{T}\sum_{r=1}^T (X_{\tau_-}^{(r)} - X_0^{(r)}) \ge \frac{T_-}{2T}$. Since $\max(T_+, T_-) \ge T/2$, the maximum absolute gap is $\ge 1/4$.
2. Fix $t \in \{0, \dots, n-1\}$ and let $\Phi_{r, t} := \sum_{j=1}^M (G_{t, j}^{(r)})^2$. First verify the single-step minimax inequality: for **every** $x' \in [0, 1]$,
   $$\mathbb{E}_{X_t \sim q_{r, t}}\big[w_{B(X_t)}(x' - X_t)\big] \le \frac{\|w\|_2}{2}\,\delta_{\mathrm{gap}}. \tag{1}$$
   Indeed, if $w_1 \le 0$ then $w_1(x' - 0) \le 0$; if $w_M \ge 0$ then $w_M(x' - 1) \le 0$; in the straddling case, $x'$ cancels identically, and AM–GM plus Cauchy–Schwarz give:
   $$\frac{w_{j^*}|w_{j^*+1}|}{w_{j^*} + |w_{j^*+1}|}\Big((x' - (b_{j^*} - \delta_{\mathrm{gap}})) - (x' - b_{j^*})\Big) = \frac{w_{j^*}|w_{j^*+1}|}{w_{j^*} + |w_{j^*+1}|}\,\delta_{\mathrm{gap}} \le \frac{w_{j^*} + |w_{j^*+1}|}{4}\,\delta_{\mathrm{gap}} \le \frac{\sqrt{w_{j^*}^2 + w_{j^*+1}^2}}{2\sqrt{2}}\,\delta_{\mathrm{gap}} \le \frac{\|w\|_2}{2}\,\delta_{\mathrm{gap}}.$$
   Crucially, because $q_{r, t+1}$ depends only on episodes $1, \dots, r-1$ (for $t < n-1$) and $Y^{(r)}$ is chosen before $X_{n-1}^{(r)}$ is sampled (for $t = n-1$), $X_t^{(r)} \sim q_{r, t}$ is conditionally independent of $X_{t+1}^{(r)}$ given $\mathcal{H}_{r-1}$. Applying (1) with $x' = X_{t+1}^{(r)}$ and $(X_{t+1}^{(r)} - X_t^{(r)})^2 \le 1$ gives
   $$\mathbb{E}[\Phi_{r, t} - \Phi_{r-1, t} \mid \mathcal{H}_{r-1}] \le \delta_{\mathrm{gap}}\sqrt{\Phi_{r-1, t}} + 1.$$
   Setting $\phi_r := \mathbb{E}[\Phi_{r, t}]$ and applying Jensen's inequality ($\mathbb{E}[\sqrt{\Phi_{r-1, t}}] \le \sqrt{\phi_{r-1}}$) yields $\phi_r \le \phi_{r-1} + \delta_{\mathrm{gap}}\sqrt{\phi_{r-1}} + 1$ with $\phi_0 = 0$. We prove $\sqrt{\phi_r} \le \sqrt{r} + \delta_{\mathrm{gap}} r$ by induction on $r$: trivial at $r = 0$, and for $r \ge 1$, using $r\sqrt{r} - (r-1)\sqrt{r-1} > \sqrt{r-1}$ and $2r - 1 \ge r - 1$:
   $$\big(\sqrt{r} + \delta_{\mathrm{gap}} r\big)^2 - \big(\sqrt{r-1} + \delta_{\mathrm{gap}}(r-1)\big)^2 = 1 + 2\delta_{\mathrm{gap}}\big(r\sqrt{r} - (r-1)\sqrt{r-1}\big) + \delta_{\mathrm{gap}}^2(2r-1) \ge 1 + \delta_{\mathrm{gap}}\big(\sqrt{r-1} + \delta_{\mathrm{gap}}(r-1)\big).$$
   Thus $\sqrt{\phi_T} \le \sqrt{T} + \delta_{\mathrm{gap}} T \le \sqrt{T} + 1$. By Cauchy–Schwarz and Jensen's inequality,
   $$\mathbb{E}\!\left[\frac{1}{T}\sum_{j=1}^M |G_{t, j}^{(T)}|\right] \le \frac{\sqrt{M}}{T}\sqrt{\phi_T} \le \sqrt{\frac{M}{T}} + \frac{\sqrt{M}}{T}.$$
   Summing over $t = 0, \dots, n-1$ and applying Phase 1 Theorem 1.1 to $\widehat{\mathbb{P}}_T$ completes the proof. $\square$

### 1.4 Uncountable Endogenous Thresholds vs. The Swap-Calibration Breaking Point

When we allow **uncountably many** endogenous stopping rules (no fixed finite $M$), a razor-sharp dichotomy emerges between **threshold stopping times** (where $O(\sqrt{\ln T / T})$ survives!) and **arbitrary value-subset stopping times** (where $O(T^{-1/2})$ provably breaks!).

**Theorem P4.3 (Uncountable Endogenous Thresholds vs. The Qiao–Valiant ECE Breaking Point)** `[Python]`  
1. **(Survival of $O(\sqrt{\ln(T/\delta)/T})$ for ALL Uncountably Many Real Thresholds)**  
   For horizon $n \ge 1$, $T \ge 1$, and $\delta \in (0, 1)$, set $M := \lceil \sqrt{T} \rceil + 1$ and grid $\mathcal{G}_M := \{v_k := \frac{k-1}{M-1} : 1 \le k \le M\} \subset [0, 1]$ (with $v_{M+1} := 2$). Independently for each $t \in \{0, \dots, n-1\}$, run Hedge over $\mathcal{A}_t := \{1, \dots, M+1\} \times \{-1, +1\}$ ($|\mathcal{A}_t| = 2(M+1)$) with $\eta := \min\!\big(\frac{1}{2}, \sqrt{\frac{\ln(2(M+1))}{T}}\big)$, using expected losses $\bar{\ell}_{r, t}(j, s) := -\mathbb{E}_{X_t \sim q_{r, t}}[s\mathbf{1}_{\{X_t \ge v_j\}}(X_{t+1}^{(r)} - X_t)] \in [-1, 1]$. In episode $r$, define grid weights $w_{t, k} := \sum_{j=1}^k (p_t^{(r)}(j, +) - p_t^{(r)}(j, -)) \in [-1, 1]$ ($1 \le k \le M$) and draw $X_t^{(r)} \sim q_{r, t} \in \Delta(\mathcal{G}_M)$ by the adjacent-grid rule (point mass at $0$ if $w_{t, 1} \le 0$, at $1$ if $w_{t, M} \ge 0$, else split between adjacent $v_{j^*}, v_{j^*+1}$ with $w_{t, j^*} \ge 0 \ge w_{t, j^*+1}$). Then with probability at least $1 - \delta$, simultaneously for ALL $t \in \{0, \dots, n-1\}$ and ALL uncountably many real thresholds $a \in [0, 1]$:
   $$\sup_{0 \le t < n}\sup_{a \in [0, 1]} \left|\frac{1}{T}\sum_{r=1}^T \mathbf{1}_{\{X_t^{(r)} \ge a\}}\big(X_{t+1}^{(r)} - X_t^{(r)}\big)\right| \le \frac{1}{2\sqrt{T}} + 2\sqrt{\frac{\ln(2(M+1))}{T}} + \sqrt{\frac{2\ln(2n(M+1)/\delta)}{T}} = O\!\left(\sqrt{\frac{\ln(n T / \delta)}{T}}\right).$$
2. **(Exact Equivalence with ECE & The Breaking Point for Arbitrary Value-Subset Stopping)**  
   At $n = 1$, let $\mathcal{S}_{\mathrm{val}} := \{\tau_E := \mathbf{1}_{\{X_0 \in E\}} : E \subseteq [0, 1]\}$ be the class of all value-measurable stopping times, and let $\mathrm{ECE}(T) := \frac{1}{T}\sum_{v \in [0, 1]} \big|\sum_{r : X_0^{(r)} = v} (X_1^{(r)} - v)\big|$ be the online Expected Calibration Error. Then for **every** realization of $(X_0^{(r)}, X_1^{(r)})_{r=1}^T$:
   $$\frac{1}{2}\,\mathrm{ECE}(T) \;\le\; \Gamma_{\mathcal{S}_{\mathrm{val}}}(\widehat{\mathbb{P}}_T) \;\le\; \mathrm{ECE}(T) = \mathrm{Osc}_{\mathcal{S}_{\mathrm{val}}}(\widehat{\mathbb{P}}_T).$$
   Consequently, by the Qiao–Valiant (STOC 2021) lower bound $\mathbb{E}[\mathrm{ECE}(T)] = \Omega(T^{-0.472})$ (cumulative $\Omega(T^{0.528})$), **every** online forecaster—even randomized—suffers $\mathbb{E}[\Gamma_{\mathcal{S}_{\mathrm{val}}}(\widehat{\mathbb{P}}_T)] = \Omega(T^{-0.472})$, proving that the $O(T^{-1/2})$ rate **genuinely breaks** for unrestricted endogenous value-measurable stopping times.

*Proof.*
1. Because $X_t^{(r)} \in \mathcal{G}_M$ always, for every $a \in [0, 1]$ the indicator $\mathbf{1}_{\{X_t^{(r)} \ge a\}}$ coincides identically on $\mathcal{G}_M$ with $\mathbf{1}_{\{X_t^{(r)} \ge v_j\}}$ for $j = \min\{k : v_k \ge a\} \in \{1, \dots, M+1\}$. For any $x' \in [0, 1]$,
   $$\sum_{(j, s) \in \mathcal{A}_t} p_t^{(r)}(j, s)\,s\,\mathbf{1}_{\{v_k \ge v_j\}}(x' - v_k) = w_{t, k}(x' - v_k).$$
   By the adjacent-grid calculation of Theorem P4.2 (with spacing $v_{j^*+1} - v_{j^*} = \frac{1}{M-1}$ and $|w_{t, k}| \le 1$, using $\frac{w_{t, j^*}|w_{t, j^*+1}|}{w_{t, j^*} + |w_{t, j^*+1}|} \le \frac{w_{t, j^*} + |w_{t, j^*+1}|}{4} \le \frac{1}{2}$), $\mathbb{E}_{X_t \sim q_{r, t}}[w_{t, X_t}(x' - X_t)] \le \frac{1}{2(M-1)} \le \frac{1}{2\sqrt{T}}$ for every $x' \in [0, 1]$. Hence $\mathbb{E}_{(j, s) \sim p_t^{(r)}}[-\bar{\ell}_{r, t}(j, s)] \le \frac{1}{2\sqrt{T}}$ in every round $r$. If $T < 4\ln(2(M+1))$, then $2\sqrt{\ln(2(M+1))/T} > 1$ and the claimed bound holds trivially since $|X_{t+1}^{(r)} - X_t^{(r)}| \le 1$. Otherwise $\eta = \sqrt{\ln(2(M+1))/T} \le 1/2$, and applying Lemma P3.2a to the expected losses $\bar{\ell}_{r, t} \in [-1, 1]$ gives, for every $(j^*, s^*) \in \mathcal{A}_t$:
   $$\frac{1}{T}\sum_{r=1}^T (-\bar{\ell}_{r, t}(j^*, s^*)) \le \frac{1}{2\sqrt{T}} + 2\sqrt{\frac{\ln(2(M+1))}{T}}.$$
   Next, let $D_{r, t}(j, s) := s\mathbf{1}_{\{X_t^{(r)} \ge v_j\}}(X_{t+1}^{(r)} - X_t^{(r)}) - (-\bar{\ell}_{r, t}(j, s))$. Because $X_t^{(r)} \sim q_{r, t}$ is conditionally independent of $X_{t+1}^{(r)}$ given $\mathcal{H}_{r-1}$, $\mathbb{E}[D_{r, t}(j, s) \mid \mathcal{H}_{r-1}] = 0$, and $s\mathbf{1}_{\{X_t^{(r)} \ge v_j\}}(X_{t+1}^{(r)} - X_t^{(r)}) \in [-1, 1]$ has conditional range $\le 2$. By Azuma–Hoeffding's inequality ($\mathbb{P}(\frac{1}{T}\sum_{r=1}^T D_{r, t}(j, s) > \tau) \le \exp(-T\tau^2/2)$) and a union bound over all $2n(M+1)$ triples $(t, j, s)$, $\max_{t, j, s} \frac{1}{T}\sum_{r=1}^T D_{r, t}(j, s) \le \sqrt{\frac{2\ln(2n(M+1)/\delta)}{T}}$ with probability $\ge 1 - \delta$. Adding the two bounds yields part (1).
2. Let $d(v) := \frac{1}{T}\sum_{r : X_0^{(r)} = v} (X_1^{(r)} - v)$ for each realized prediction value $v$ (finitely many nonzero values!). Choosing $E_+ := \{v : d(v) > 0\}$ gives $\Gamma_{\mathcal{S}_{\mathrm{val}}}^+(\widehat{\mathbb{P}}_T) = \sum_{v : d(v) > 0} d(v)$, and $E_- := \{v : d(v) < 0\}$ gives $\Gamma_{\mathcal{S}_{\mathrm{val}}}^-(\widehat{\mathbb{P}}_T) = \sum_{v : d(v) < 0} (-d(v))$. Therefore $\mathrm{Osc}_{\mathcal{S}_{\mathrm{val}}}(\widehat{\mathbb{P}}_T) = \sum_v |d(v)| = \mathrm{ECE}(T)$, and $\frac{1}{2}\mathrm{Osc} \le \Gamma \le \mathrm{Osc}$ gives the sandwich. $\square$

---

## 2. Frontier C1: Friction-Adjusted Stopping and Bounded-TV Multi-Switching Trading

We now return to a filtered probability space $(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t=0}^n, \mathbb{P})$ with an adapted integrable process $X = (X_t)_{t=0}^n$, and investigate two fundamental economic extensions: (i) stopping under transaction costs / friction $\phi_t \ge 0$, and (ii) multi-switching predictable trading strategies with bounded total variation $\|H\|_{\mathrm{TV}} \le L$.

### 2.1 Generalized Friction-Adjusted Snell-Midpoint Identity & Bid–Ask Breakdown

Let $\phi = (\phi_t)_{t=0}^n$ be any $(\mathcal{F}_t)$-adapted integrable **friction process** with $\phi_0 = 0$ and $\phi_t \ge 0$ a.s. (covering fixed entry/exit cost $\phi_t = c\mathbf{1}_{\{t > 0\}}$, per-step holding cost $\phi_t = c t$, and path-dependent bid–ask half-spreads). Define the **friction-$\phi$ stopping gaps**:
$$\Gamma^{+(\phi)}(X) := \sup_{T \in \mathcal{T}_n} \mathbb{E}\big[X_T - X_0 - \phi_T\big], \qquad \Gamma^{-(\phi)}(X) := \sup_{T \in \mathcal{T}_n} \mathbb{E}\big[X_0 - X_T - \phi_T\big],$$
$$\Gamma^{(\phi)}(X) := \max\big(\Gamma^{+(\phi)}(X),\, \Gamma^{-(\phi)}(X)\big), \qquad \mathrm{Osc}^{(\phi)}(X) := \Gamma^{+(\phi)}(X) + \Gamma^{-(\phi)}(X).$$
(Since $\phi_0 = 0$ and $\mathrm{const}_0 \in \mathcal{T}_n$, both $\Gamma^{\pm(\phi)}(X) \ge 0$.)

**Theorem P4.4 (Exact Friction-Adjusted Snell-Midpoint Identity & Pointwise Bid–Ask Breakdown)** `[Lean 4]` `[Python]`  
Let $\widetilde{X}_t^+ := X_t - \phi_t$ and $\widetilde{X}_t^- := X_t + \phi_t$. Let $U_t^{(\phi)} = M_t^{U, \phi} - A_t^{U, \phi}$ be the Doob decomposition of the upper Snell envelope of $\widetilde{X}^+$, and $L_t^{(\phi)} = M_t^{L, \phi} + A_t^{L, \phi}$ be the Doob decomposition of the lower Snell envelope of $\widetilde{X}^-$. Define the **friction-$\phi$ Snell-midpoint martingale** $M^{*(\phi)} := \frac{1}{2}(M^{U, \phi} + M^{L, \phi}) \in \mathcal{M}_n$. Then:
1. **(Exact Friction-Adjusted Martingale Distance Identity)** For **every** friction process $\phi \ge 0$ ($\phi_0 = 0$):
   $$d_{\mathrm{opt}}^{(\phi)}(X, \mathcal{M}_n) := \inf_{M \in \mathcal{M}_n} \sup_{T \in \mathcal{T}_n} \mathbb{E}\Big[\big|X_T - M_T\big| - \phi_T\Big] = \sup_{T \in \mathcal{T}_n} \mathbb{E}\Big[\big|X_T - M_T^{*(\phi)}\big| - \phi_T\Big] = \frac{1}{2}\,\mathrm{Osc}^{(\phi)}(X).$$
   In particular, for constant transaction cost $\phi_t = c\mathbf{1}_{\{t > 0\}}$ ($c \ge 0$), the unpenalized stopping distance satisfies $\frac{1}{2}\mathrm{Osc}^{(c)}(X) \le d_{\mathrm{opt}}(X, \mathcal{M}_n) \le \frac{1}{2}\mathrm{Osc}^{(c)}(X) + c$.
2. **(Exact No-Stopping-Arbitrage Equivalence)**
   $$\Gamma^{(\phi)}(X) = 0 \quad \Longleftrightarrow \quad \exists\, M \in \mathcal{M}_n(X_0) \;\text{ such that }\; \mathbb{E}\big[|X_T - M_T|\big] \le \mathbb{E}[\phi_T] \quad \forall T \in \mathcal{T}_n.$$
3. **(Breaking Point of Pointwise Bid–Ask Containment)**  
   Under fixed friction $\phi_t = c\mathbf{1}_{\{t > 0\}}$ ($c > 0$), zero stopping arbitrage $\Gamma^{(c)}(X) = 0$ does **not** imply the existence of a martingale lying pointwise inside $[X_t - c, X_t + c]$: for every $n \ge 2$ and $\epsilon \in (0, 1)$, scaling the trivial-$\mathcal{F}_0$ alternating caterpillar of Phase 2 Theorem P2-2 so that $\Gamma(X) = c$ yields a process with $\Gamma^{(c)}(X) = 0$ identically, yet
   $$\inf_{M \in \mathcal{M}_n} \mathbb{E}\!\left[\max_{0 \le t \le n} |X_t - M_t|\right] \ge \frac{2n - 1}{3}(1 - \epsilon)\,c,$$
   which strictly exceeds $c$ for all $n \ge 3$ (with small $\epsilon$) and grows linearly as $\Theta(n)\,c$!

*Proof.*
1. By Snell super-/sub-martingale dominance and $A^{U, \phi}, A^{L, \phi} \ge 0$, we have $M_t^{U, \phi} \ge U_t^{(\phi)} \ge X_t - \phi_t$ and $M_t^{L, \phi} \le L_t^{(\phi)} \le X_t + \phi_t$ a.s. for every $t \in \{0, \dots, n\}$. Rearranging gives $M_t^{L, \phi} - \phi_t \le X_t \le M_t^{U, \phi} + \phi_t$ a.s. Subtracting $M_t^{*(\phi)} = \frac{1}{2}(M_t^{U, \phi} + M_t^{L, \phi})$ yields BOTH
   $$X_t - M_t^{*(\phi)} \le \frac{M_t^{U, \phi} - M_t^{L, \phi}}{2} + \phi_t \qquad \text{and} \qquad M_t^{*(\phi)} - X_t \le \frac{M_t^{U, \phi} - M_t^{L, \phi}}{2} + \phi_t \qquad \text{a.s.}$$
   (Notice that $M_t^{U, \phi} - M_t^{L, \phi}$ need NOT be nonnegative at $t \ge 1$, yet $\frac{1}{2}(M_t^{U, \phi} - M_t^{L, \phi}) + \phi_t \ge 0$ automatically since $M_t^{L, \phi} - \phi_t \le M_t^{U, \phi} + \phi_t$!). Hence $|X_t - M_t^{*(\phi)}| - \phi_t \le \frac{1}{2}(M_t^{U, \phi} - M_t^{L, \phi})$ a.s. for every $t$. Evaluating at any $T \in \mathcal{T}_n$, taking expectation, and applying Optional Stopping to the true martingale $M^{U, \phi} - M^{L, \phi}$ gives
   $$\mathbb{E}\big[|X_T - M_T^{*(\phi)}| - \phi_T\big] \le \frac{1}{2}\mathbb{E}\big[M_0^{U, \phi} - M_0^{L, \phi}\big] = \frac{1}{2}\mathbb{E}\big[U_0^{(\phi)} - L_0^{(\phi)}\big] = \frac{1}{2}\,\mathrm{Osc}^{(\phi)}(X).$$
   Conversely, for any $M \in \mathcal{M}_n$ and any $T_1, T_2 \in \mathcal{T}_n$, since $\mathbb{E}[M_{T_1}] = \mathbb{E}[M_{T_2}]$,
   $$\mathbb{E}[X_{T_1} - \phi_{T_1}] - \mathbb{E}[X_{T_2} + \phi_{T_2}] = \mathbb{E}[(X_{T_1} - M_{T_1}) - \phi_{T_1}] + \mathbb{E}[(M_{T_2} - X_{T_2}) - \phi_{T_2}] \le 2\sup_{T \in \mathcal{T}_n} \mathbb{E}\big[|X_T - M_T| - \phi_T\big].$$
   Taking the supremum over $T_1, T_2 \in \mathcal{T}_n$ yields $\frac{1}{2}\mathrm{Osc}^{(\phi)}(X) \le d_{\mathrm{opt}}^{(\phi)}(X, \mathcal{M}_n)$.
2. ($\Rightarrow$) If $\Gamma^{(\phi)}(X) = 0$, then $\mathrm{Osc}^{(\phi)}(X) = 0$. Since $M_0^{L, \phi} \le X_0 \le M_0^{U, \phi}$ a.s. and $\mathbb{E}[M_0^{U, \phi} - M_0^{L, \phi}] = 0$, we have $M_0^{U, \phi} = X_0 = M_0^{L, \phi}$ a.s., so $M^{*(\phi)} \in \mathcal{M}_n(X_0)$ and part (1) gives $\mathbb{E}[|X_T - M_T^{*(\phi)}|] \le \mathbb{E}[\phi_T]$ for all $T \in \mathcal{T}_n$. ($\Leftarrow$) If $M \in \mathcal{M}_n(X_0)$ satisfies $\mathbb{E}[|X_T - M_T|] \le \mathbb{E}[\phi_T]$ for all $T$, then $\pm\mathbb{E}[X_T - X_0] - \mathbb{E}[\phi_T] = \pm\mathbb{E}[X_T - M_T] - \mathbb{E}[\phi_T] \le \mathbb{E}[|X_T - M_T| - \phi_T] \le 0$.
3. Because $\mathcal{F}_0$ is trivial, any stopping time $T \in \mathcal{T}_n \setminus \{\mathrm{const}_0\}$ satisfies $\{T > 0\} = \Omega$ (as $\{T = 0\} \in \mathcal{F}_0$), so $\mathbb{E}[\pm(X_T - X_0) - c\mathbf{1}_{\{T > 0\}}] = \pm\mathbb{E}[X_T - X_0] - c \le \Gamma(X) - c = 0$, giving $\Gamma^{(c)}(X) = 0$. The lower bound on $d_{\infty, 1}(X, \mathcal{M}_n)$ is Phase 2 Theorem P2-2 scaled by $c$. $\square$

### 2.2 Bounded-Total-Variation Multi-Switching Trading and the Three-Norm Trading Trinity

Let $H = (H_0, \dots, H_{n-1})$ be a predictable trading strategy ($H_t$ is $\mathcal{F}_t$-measurable, with flat boundary conventions $H_{-1} := 0$ and $H_n := 0$). Define its **round-trip pathwise total variation**:
$$\|H\|_{\mathrm{TV}} := \sum_{t=0}^n |H_t - H_{t-1}| = |H_0| + \sum_{t=1}^{n-1} |H_t - H_{t-1}| + |H_{n-1}|.$$
(For any stopping time $T \in \mathcal{T}_n \setminus \{\mathrm{const}_0\}$, its continuation strategy $H_t = \mathbf{1}_{\{T > t\}}$ has $\|H\|_{\mathrm{TV}} = 2$ identically.)

**Theorem P4.5 (Exact Bounded-TV Multi-Switching Trading Identity & Three-Norm Duality Trinity)** `[Lean 4]` `[Python]`  
Let $X = (X_t)_{t=0}^n$ be an adapted integrable process on $(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t=0}^n, \mathbb{P})$.
1. **(Exact Pathwise-TV Trading Identity — Horizon-Independent)** For every $L > 0$ and every $n \ge 1$:
   $$\mathcal{V}_{\mathrm{TV}}(X; L) := \sup\left\{\mathbb{E}\!\left[\sum_{t=0}^{n-1} H_t \Delta_t\right] : H \text{ predictable},\; \|H\|_{\mathrm{TV}} \le L \text{ a.s.}\right\} = \frac{L}{2}\,\mathrm{Osc}(X) = L\,d_{\mathrm{opt}}(X, \mathcal{M}_n),$$
   attained (up to supremum) by two-stopping-time difference strategies $H_t = \frac{L}{2}(\mathbf{1}_{\{T_1 > t\}} - \mathbf{1}_{\{T_2 > t\}})$ (which automatically satisfy $|H_t| \le 1$ for all $L \in [0, 2]$!).
2. **(Bounded-Leverage $K$-Switch Trading — Exact Interpolation Between $\mathrm{Osc}(X)$ and $D_1(X)$)**  
   For any $L > 0$, let $\mathcal{V}_{1, L}(X) := \sup\big\{\mathbb{E}[\sum_{t=0}^{n-1} H_t \Delta_t] : H \text{ predictable},\, |H_t| \le 1 \text{ a.s.},\, \|H\|_{\mathrm{TV}} \le L \text{ a.s.}\big\}$. Then:
   $$\mathcal{V}_{1, L}(X) \le \min\!\left(\frac{L}{2}\,\mathrm{Osc}(X),\; D_1(X)\right).$$
   In particular, for $K$-switch strategies ($L = 2K$, $K \in \{1, \dots, n\}$), $\mathcal{V}_{1, 2K}(X) \le \min(K\,\mathrm{Osc}(X), D_1(X))$, with **exact equality** $\mathcal{V}_{1, 2K}(X) = K\,\mathrm{Osc}(X)$ for every $1 \le K \le n$ on the deterministic process $X_t := t \bmod 2$ (recovering $D_1(X) \le n\,\mathrm{Osc}(X)$ at $K = n$!).
3. **(Expected-TV / Proportional-Friction Duality & $n = 2$ Unbounded Separation)**  
   Assume $\Omega$ is finite with $\mathbb{P}(\omega) > 0$ for all $\omega$. Replacing the pathwise constraint $\|H\|_{\mathrm{TV}} \le 1$ a.s. by the **expected-TV** constraint $\mathbb{E}[\|H\|_{\mathrm{TV}}] \le 1$ yields the exact $L^\infty$ martingale distance:
   $$\sup\left\{\mathbb{E}\!\left[\sum_{t=0}^{n-1} H_t \Delta_t\right] : H \text{ predictable},\; \mathbb{E}\big[\|H\|_{\mathrm{TV}}\big] \le 1\right\} = d_{\infty, \infty}(X, \mathcal{M}_n) := \inf_{M \in \mathcal{M}_n} \max_{0 \le t \le n} \|X_t - M_t\|_{L^\infty}.$$
   Consequently, for any proportional turnover cost $c_{\mathrm{prop}} > 0$, zero proportional-cost trading arbitrage ($\mathbb{E}[\sum_{t=0}^{n-1} H_t \Delta_t - c_{\mathrm{prop}}\|H\|_{\mathrm{TV}}] \le 0$ for all predictable $H$) holds **if and only if** there exists a martingale $M \in \mathcal{M}_n$ lying **pointwise** in $[X_t - c_{\mathrm{prop}}, X_t + c_{\mathrm{prop}}]$ for all $t$. Yet even at $n = 2$ in the natural filtration (2 paths: $(0, \eta, 1)$ w.p. $\eta$ and $(0, 0, 0)$ w.p. $1 - \eta$ for $\eta \in (0, 1/2)$),
   $$\mathrm{Osc}(X) = \eta, \qquad d_{\infty, \infty}(X, \mathcal{M}_2) \ge \frac{1 - \eta}{2}, \qquad \frac{d_{\infty, \infty}(X, \mathcal{M}_2)}{\mathrm{Osc}(X)} \ge \frac{1 - \eta}{2\eta} \xrightarrow{\eta \downarrow 0} +\infty.$$

*Proof.*
1. *Upper bound*: Let $H$ be any predictable strategy with $\|H\|_{\mathrm{TV}} \le L$ a.s., and set $w_t := H_{t-1} - H_t$ ($0 \le t \le n$, with $H_{-1} = H_n = 0$). Then $w_t$ is $\mathcal{F}_t$-measurable and $\sum_{t=0}^n |w_t| = \|H\|_{\mathrm{TV}} \le L$ a.s. Let $M^* = \frac{1}{2}(M^U + M^L) \in \mathcal{M}_n$ be the Snell-midpoint martingale of Phase 1 Theorem 3.4, which satisfies $|X_t - M_t^*| \le \frac{1}{2}(M_t^U - M_t^L)$ a.s. and $M_t^U - M_t^L = \mathbb{E}[M_n^U - M_n^L \mid \mathcal{F}_t] \ge 0$ a.s. Because $M^*$ is a true martingale, $\mathbb{E}[\sum_{t=0}^{n-1} H_t(M_{t+1}^* - M_t^*)] = 0$; applying summation by parts $\sum_{t=0}^{n-1} H_t(Y_{t+1} - Y_t) = \sum_{t=0}^n w_t Y_t$ to $Y := X - M^*$ and the tower property gives:
   $$\begin{aligned}
   \mathbb{E}\!\left[\sum_{t=0}^{n-1} H_t \Delta_t\right] &= \mathbb{E}\!\left[\sum_{t=0}^n w_t (X_t - M_t^*)\right] \le \frac{1}{2}\mathbb{E}\!\left[\sum_{t=0}^n |w_t|\,(M_t^U - M_t^L)\right] \\
   &= \frac{1}{2}\mathbb{E}\!\left[\left(\sum_{t=0}^n |w_t|\right)(M_n^U - M_n^L)\right] \le \frac{L}{2}\mathbb{E}[M_n^U - M_n^L] = \frac{L}{2}\,\mathrm{Osc}(X).
   \end{aligned}$$
   *Lower bound*: For any $T_1, T_2 \in \mathcal{T}_n$, define $H_t := \frac{L}{2}(\mathbf{1}_{\{T_1 > t\}} - \mathbf{1}_{\{T_2 > t\}})$ ($\mathcal{F}_t$-measurable). Then $w_t = H_{t-1} - H_t = \frac{L}{2}(\mathbf{1}_{\{T_1 = t\}} - \mathbf{1}_{\{T_2 = t\}})$, so $\|H\|_{\mathrm{TV}} = \frac{L}{2}\sum_{t=0}^n |\mathbf{1}_{\{T_1 = t\}} - \mathbf{1}_{\{T_2 = t\}}| \le \frac{L}{2}(1 + 1) = L$ everywhere, and $\mathbb{E}[\sum_{t=0}^{n-1} H_t \Delta_t] = \frac{L}{2}\mathbb{E}[X_{T_1} - X_{T_2}]$. Taking $\sup_{T_1, T_2 \in \mathcal{T}_n}$ yields $\frac{L}{2}\mathrm{Osc}(X)$.
2. For any $H$ with $|H_t| \le 1$ and $\|H\|_{\mathrm{TV}} \le L$, part (1) bounds the profit by $\frac{L}{2}\mathrm{Osc}(X)$, while $|H_t| \le 1$ gives $\mathbb{E}[\sum_{t=0}^{n-1} H_t \mu_t] \le \sum_{t=0}^{n-1}\mathbb{E}[|\mu_t|] = D_1(X)$. On $X_t = t \bmod 2$, $\mathrm{Osc}(X) = 1$, $D_1(X) = n$, and $H_t = (-1)^t \mathbf{1}_{\{t < K\}}$ ($1 \le K \le n$) has $|H_t| \le 1$, $\|H\|_{\mathrm{TV}} = 1 + 2(K-1) + 1 = 2K$, and profit $K = K\,\mathrm{Osc}(X)$.
3. By summation by parts, $H \mapsto w = (H_{t-1} - H_t)_{t=0}^n$ is a bijection between predictable strategies with $\mathbb{E}[\|H\|_{\mathrm{TV}}] \le 1$ and adapted vectors $w \in \mathcal{W}_{\mathbb{E}\text{-}\ell_1} := \{w \in \mathcal{L}_2(\mathcal{F}) : \mathbb{E}[\sum_{t=0}^n |w_t|] \le 1\}$ with $S(w) = \sum_{t=0}^n w_t = 0$ (inverse $H_t = -\sum_{s=0}^t w_s$). Applying Phase 2 Corollary P2.6(2) to the compact convex ball $\mathcal{W}_{\mathbb{E}\text{-}\ell_1}$ yields
   $$\sup_{\substack{w \in \mathcal{W}_{\mathbb{E}\text{-}\ell_1} \\ S(w) = 0}} \langle w, X \rangle = \inf_{M \in \mathcal{M}_n} \sup_{w \in \mathcal{W}_{\mathbb{E}\text{-}\ell_1}} |\langle w, X - M \rangle| = \inf_{M \in \mathcal{M}_n} \max_{0 \le t \le n} \|X_t - M_t\|_{L^\infty},$$
   where the last equality holds because $|\mathbb{E}[\sum_t w_t Y_t]| \le \max_t \|Y_t\|_{L^\infty}$ for all $w \in \mathcal{W}_{\mathbb{E}\text{-}\ell_1}$, attained by concentrating $w_{t^*} := \frac{\mathrm{sign}(Y_{t^*}(\omega^*))}{\mathbb{P}(A)}\mathbf{1}_A$ on the $\mathcal{F}_{t^*}$-atom $A$ containing a maximizer $(t^*, \omega^*)$ of $|Y_t(\omega)|$. The proportional-cost equivalence follows immediately by homogeneity ($H \mapsto \lambda H$, $\lambda > 0$). Finally, on the 2-path process ($(0, \eta, 1)$ w.p. $\eta$, $(0, 0, 0)$ w.p. $1 - \eta$): $\mathrm{Osc}(X) = \mathbb{E}[X_2 - X_0] = \eta$, whereas on Path 1 the state $X_1 = \eta$ transitions deterministically to $X_2 = 1$, forcing $M_2(\text{Path 1}) = M_1(\text{Path 1}) =: m$ for every martingale $M \in \mathcal{M}_2$, hence $\max(|X_1 - M_1|, |X_2 - M_2|) \ge \max(|\eta - m|, |1 - m|) \ge \frac{1-\eta}{2}$ on Path 1 (also witnessed directly by $H_0 = 0$, $H_1(\text{Path 1}) = \frac{1}{2\eta}$, $H_1(\text{Path 2}) = 0$, which has $\mathbb{E}[\|H\|_{\mathrm{TV}}] = 1$ and profit $\frac{1-\eta}{2}$). $\square$

*(Synthesis — The Three-Norm Trading Trinity: comparing Theorem P4.5(1), Phase 3 Theorem P3-1 ($\mathrm{OP1}'$), and Theorem P4.5(3) reveals the exact hierarchy separating stopping-time martingality from strong martingale proximity:
- Pathwise-TV predictable trading ($\|H\|_{\mathrm{TV}} \le 1$ a.s.) $\iff$ $d_{\mathrm{opt}}(X, \mathcal{M}_n) = \frac{1}{2}\mathrm{Osc}(X)$ (horizon-independent);
- Non-adapted clairvoyant unit-TV ($\sum_t |w_t| \le 1$ a.s., $\sum_t \mathbb{E}[w_t \mid \mathcal{F}_t] = 0$) $\iff$ $d_{\infty, 1}(X, \mathcal{M}_n)$ (exact $\mathrm{OP1}'$ growth $\alpha_n \mathrm{Osc}(X) \sim \frac{n}{3}\mathrm{Osc}(X)$);
- Expected-TV predictable trading ($\mathbb{E}[\|H\|_{\mathrm{TV}}] \le 1$, proportional friction) $\iff$ $d_{\infty, \infty}(X, \mathcal{M}_n)$ (unbounded ratio $\to \infty$ even at $n = 2$!))*

---

## 3. Summary Map for Lean 4 Formalization and Python Verification

| Result | Exact Statement / Constant | Lean 4 Target | Python Lab Target |
| :--- | :--- | :---: | :---: |
| **Theorem P4.1** | Deterministic online MPP: $2\sqrt{\ln(2|\mathcal{S}|)/T}$ (Hedge) and $\frac{1}{\sqrt{T}}\sum_t \sqrt{M_t}$ ($O(n)$-time Blackwell $L^2$) | Yes (Blackwell $L^2$ potential) | Yes (adversarial online simulation) |
| **Theorem P4.2** | Endogenous value bins: deterministic $\ge 1/4$ lower bound ($n=1, M=2$) vs. randomized boundary-straddling $n(\sqrt{M/T} + \sqrt{M}/T)$ | Yes (det. $\ge 1/4$ lower bound) | Yes (det. failure + rand. recovery sim) |
| **Theorem P4.3** | Uncountable real thresholds $O(\sqrt{\ln(nT/\delta)/T})$ vs. exact $\frac{1}{2}\mathrm{ECE} \le \Gamma_{\mathcal{S}_{\mathrm{val}}} \le \mathrm{ECE} = \mathrm{Osc}_{\mathcal{S}_{\mathrm{val}}}$ | — | Yes (grid-Hedge threshold sim + ECE check) |
| **Theorem P4.4** | Exact friction-$\phi$ identity $d_{\mathrm{opt}}^{(\phi)}(X, \mathcal{M}_n) = \frac{1}{2}\mathrm{Osc}^{(\phi)}(X)$ + caterpillar bid–ask breakdown | Yes (`Phase4Friction.lean`) | Yes (exact `Fraction` + LP verification) |
| **Theorem P4.5** | Exact pathwise-TV identity $\mathcal{V}_{\mathrm{TV}}(X; L) = \frac{L}{2}\mathrm{Osc}(X)$, $K$-switch tightness, & expected-TV $= d_{\infty, \infty}$ ($n=2$ blowup) | Yes (`Phase4Friction.lean`) | Yes (exact `Fraction` LP for all 3 norms) |
