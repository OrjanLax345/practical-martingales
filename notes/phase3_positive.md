# Phase 3 Positive Theory: Resolutions of Frontier Problems $\mathrm{OP2}'$, $\mathrm{OP3}'$, and $\mathrm{OP4}'$

This note resolves the three positive frontier problems from Section 11 of our manuscript ($\mathrm{OP2}'$, $\mathrm{OP3}'$, and $\mathrm{OP4}'$), preserving Phase 1 (`notes/positive_theory.md`) and Phase 2 (`notes/phase2_positive.md`) untouched. Every theorem is proved in full with exact constants and explicit hypotheses; Section 4 flags the finite-horizon discrete cores targeted for Lean 4 formalization and Python verification.

---

## 1. Resolution of $\mathrm{OP2}'$: Eliminating the $M^2$ Burn-In via Quota-Subsampled Empirical-Model Snell DP

Phase 2 Theorem P2.2 reduced the black-box sample complexity of Markov optimal stopping from $O(n^3 M R^2 \ln(nM/\delta)/\varepsilon^2)$ to $O\!\left(\frac{n M R^2 \ln(nM/\delta)}{\varepsilon^2} + \frac{n^2 M^2 R \ln(nM/\delta)}{\varepsilon}\right)$. The remaining $M^2$ factor in the lower-order burn-in arose solely from union-bounding all $n M^2$ empirical transition entries $\widehat{P}_t(s' \mid s)$ to decouple $\widehat{P}_t$ from $\hat{U}_{t+1}$.

We completely eliminate the $M^2$ dependence—both from the burn-in term and from inside the logarithm—achieving
$$N = O\!\left(\frac{n M R^2 \ln(nM/\delta)}{\varepsilon^2} + \frac{n^2 M R \ln(nM/\delta)}{\varepsilon}\right)$$
trajectories in polynomial time $O(n N + n M^2)$. The key mechanism is **two-way quota subsampling**: using one half of the trajectories solely to fix deterministic per-state visit quotas $k_t(s)$, and truncating each state's empirical transitions in the second half to its first $k_t(s)$ visits. Under the exact Markov generative table coupling, this renders all $n$ empirical transition layers $(\overline{P}_0, \dots, \overline{P}_{n-1})$ **mutually independent** (zero $n$-way splitting!), allowing direct Bernstein concentration on $\overline{U}_{t+1}$ itself with zero $(s, s')$ union bound.

### 1.1 Algorithm P3.1: Quota-Subsampled Empirical-Model Two-Sided Snell DP

Consider a finite-state Markov process $(S_t)_{t=0}^n$ on finite state spaces $\mathcal{X}_t$ ($|\mathcal{X}_t| \le M$, $M \ge 1$) with payoffs $X_t = f_t(S_t) \in [a, b]$ ($R := b - a > 0$).

**Algorithm P3.1 (Two-Way Quota-Subsampled Empirical-Model Two-Sided Snell DP)**  
Input: $N = 2 N_1 + m_{\mathrm{val}}$ i.i.d. trajectories $(S_0^{(i)}, X_0^{(i)}, \dots, S_n^{(i)}, X_n^{(i)})_{i=1}^N$, partitioned into three disjoint sets: $\mathcal{D}_{\mathrm{est}}$ (size $N_1$), $\mathcal{D}_{\mathrm{dp}}$ (size $N_1$), and $\mathcal{D}_{\mathrm{val}}$ (size $m_{\mathrm{val}}$); confidence parameter $\delta \in (0, 1)$, and $L := \ln\!\big(\frac{24(n+1)M}{\delta}\big)$.
1. **Stage 1 (Deterministic Quotas & Payoffs from $\mathcal{D}_{\mathrm{est}}$)**:  
   For each $t \in \{0, \dots, n\}$ and $s \in \mathcal{X}_t$, compute $N_t^{\mathrm{est}}(s) := \sum_{i \in \mathcal{D}_{\mathrm{est}}} \mathbf{1}_{\{S_t^{(i)} = s\}}$, record $\hat{f}_t(s) := f_t(s)$ from any trajectory visiting $(t, s)$ whenever $N_t^{\mathrm{est}}(s) > 0$, and (for $0 \le t < n$) set the fixed quota
   $$k_t(s) := \max\!\left(0,\; \left\lfloor \frac{1}{2} N_t^{\mathrm{est}}(s) - 4 L \right\rfloor\right).$$
2. **Stage 2 (Quota-Truncated Empirical Kernel from $\mathcal{D}_{\mathrm{dp}}$)**:  
   Scan $\mathcal{D}_{\mathrm{dp}}$ in trajectory order $i = 1, \dots, N_1$, letting $N_t^{\mathrm{dp}}(s) := \sum_{i \in \mathcal{D}_{\mathrm{dp}}} \mathbf{1}_{\{S_t^{(i)} = s\}}$. For each $t \in \{0, \dots, n-1\}$ and $s \in \mathcal{X}_t$ with $k_t(s) \ge 1$:
   - If $N_t^{\mathrm{dp}}(s) \ge k_t(s)$, let $i_1 < i_2 < \dots < i_{k_t(s)}$ be the **first $k_t(s)$ trajectories** in $\mathcal{D}_{\mathrm{dp}}$ with $S_t^{(i)} = s$, and form
     $$\widetilde{P}_t(s' \mid s) := \frac{1}{k_t(s)} \sum_{j=1}^{k_t(s)} \mathbf{1}_{\{S_{t+1}^{(i_j)} = s'\}}, \qquad s' \in \mathcal{X}_{t+1}.$$
   - Otherwise ($N_t^{\mathrm{dp}}(s) < k_t(s)$), mark $(t, s)$ as STOP.
3. **Stage 3 (Exact Two-Sided Backward Snell DP on $\widetilde{P}$)**:  
   - *Upper DP*: Initialize $\hat{U}_n(s) := \hat{f}_n(s)$ if $N_n^{\mathrm{est}}(s) > 0$ else $a$. For $t = n-1, \dots, 0$ and $s \in \mathcal{X}_t$: if $k_t(s) \ge 1$ and $N_t^{\mathrm{dp}}(s) \ge k_t(s)$, set $\hat{Q}_t^+(s) := \widetilde{P}_t(\cdot \mid s)^\top \hat{U}_{t+1}$ and $\hat{U}_t(s) := \max(\hat{f}_t(s), \hat{Q}_t^+(s))$; else set $\hat{U}_t(s) := a$ and mark $(t, s)$ as STOP. Set $\hat{T}^+ := \inf\{t < n : (t, S_t) \text{ marked STOP or } \hat{f}_t(S_t) \ge \hat{Q}_t^+(S_t)\} \wedge n$.
   - *Lower DP*: Run the upper DP symmetrically on $-X$ using the **same** $\widetilde{P}$ and quotas $k_t(s)$ to obtain $\hat{T}^-$.
4. **Stage 4 (Validation Selection on $\mathcal{D}_{\mathrm{val}}$)**:  
   Compute $\hat{v}^+ := \frac{1}{m_{\mathrm{val}}}\sum_{i \in \mathcal{D}_{\mathrm{val}}}(X_{\hat{T}^+}^{(i)} - X_0^{(i)})$ and $\hat{v}^- := \frac{1}{m_{\mathrm{val}}}\sum_{i \in \mathcal{D}_{\mathrm{val}}}(X_0^{(i)} - X_{\hat{T}^-}^{(i)})$. Output $\hat{T}^* := \hat{T}^+$ if $\hat{v}^+ \ge \hat{v}^-$ else $\hat{T}^-$.

### 1.2 Main Theorem: Zero-$M^2$ Minimax-Optimal Sample Complexity

**Theorem P3.1 (Burn-In Elimination — Linear-in-$M$ Minimax-Optimal Snell DP)** `[Python]`  
Let $(S_t, X_t)_{t=0}^n$ be a finite-state Markov process with $|\mathcal{X}_t| \le M$ ($M \ge 1$) and $X_t = f_t(S_t) \in [a, b]$ ($R = b - a > 0$). For any $\varepsilon \in (0, R]$ and $\delta \in (0, 1)$, set $L := \ln\!\big(\frac{24(n+1)M}{\delta}\big)$ and run Algorithm P3.1 with
$$N_1 := \left\lceil \max\!\left(\frac{2731\, n M R^2 L}{\varepsilon^2},\; \frac{1184\, n^2 M R L}{\varepsilon}\right) \right\rceil, \qquad m_{\mathrm{val}} := \left\lceil \frac{32 R^2 \ln(12/\delta)}{\varepsilon^2} \right\rceil.$$
Then Algorithm P3.1 uses
$$N = 2 N_1 + m_{\mathrm{val}} = O\!\left(\frac{n M R^2 \ln(nM/\delta)}{\varepsilon^2} + \frac{n^2 M R \ln(nM/\delta)}{\varepsilon}\right)$$
trajectories and $O(n N + n M^2)$ time, and with probability at least $1 - \delta$ its output $\hat{T}^*$ satisfies
$$\big|\mathbb{E}[X_{\hat{T}^*}] - \mathbb{E}[X_0]\big| \ge \Gamma(X) - \varepsilon, \qquad \Gamma(X) - \frac{3}{4}\varepsilon \le \max(\hat{v}^+, \hat{v}^-) \le \Gamma(X) + \frac{1}{4}\varepsilon.$$
In particular, the sample complexity is strictly linear in $M$ across **all** accuracy regimes, and attains the minimax-optimal rate $O\!\left(\frac{n M R^2 \ln(nM/\delta)}{\varepsilon^2}\right)$ whenever $\varepsilon \le R / n$ (completely independent of $M$).

*Proof.* Write $p_t(s) := \mathbb{P}(S_t = s)$ and $\mu_t(s) := N_1 p_t(s)$. Since $n, M \ge 1$ and $\delta < 1$, we have $L \ge \ln 48 > 3.87$. Partition $\mathcal{X}_t$ into $S_{\mathrm{heavy}, t} := \{s \in \mathcal{X}_t : \mu_t(s) \ge 32 L\}$ and $S_{\mathrm{light}, t} := \mathcal{X}_t \setminus S_{\mathrm{heavy}, t}$.

**Step 1 (Exact Markov generative table coupling).** Condition on $\mathcal{D}_{\mathrm{est}}$, so all quotas $k_t(s)$ and recorded payoffs $\hat{f}_t(s)$ are deterministic. Realize the $N_1$ i.i.d. trajectories in $\mathcal{D}_{\mathrm{dp}}$ on an enriched space as follows:
- Draw $S_0^{(1)}, \dots, S_0^{(N_1)} \stackrel{\text{i.i.d.}}{\sim} \pi_0$.
- Independently of $(S_0^{(i)})$ and mutually independently across all $t \in \{0, \dots, n-1\}$, $s \in \mathcal{X}_t$, and $j \in \{1, \dots, N_1\}$, draw $Z_{t, s, j} \stackrel{\text{i.i.d.}}{\sim} P_t(\cdot \mid s)$. Denote layer $t$'s table by $\mathcal{Z}_t := (Z_{t, s, j})_{s, j}$.
- Inductively for $t = 0, \dots, n-1$: for each $s \in \mathcal{X}_t$, list the indices $i_1 < \dots < i_{N_t^{\mathrm{dp}}(s)}$ of trajectories in $\mathcal{D}_{\mathrm{dp}}$ with $S_t^{(i)} = s$, and set $S_{t+1}^{(i_j)} := Z_{t, s, j}$ for $j = 1, \dots, N_t^{\mathrm{dp}}(s)$.

By induction on $t$, conditioned on $(S_0^{(i)}, \dots, S_t^{(i)})_{i=1}^{N_1}$, the next states $S_{t+1}^{(i)}$ are mutually independent with law $P_t(\cdot \mid S_t^{(i)})$, so this coupling reproduces the exact joint distribution of $N_1$ i.i.d. Markov trajectories.

Now define the **idealized layer-independent empirical kernel** $\overline{P}_t(\cdot \mid s)$ for every $(t, s)$ with $k_t(s) \ge 1$ by
$$\overline{P}_t(s' \mid s) := \frac{1}{k_t(s)} \sum_{j=1}^{k_t(s)} \mathbf{1}_{\{Z_{t, s, j} = s'\}}.$$
Crucially, conditioned on $\mathcal{D}_{\mathrm{est}}$, $\overline{P}_t$ depends **solely on $\mathcal{Z}_t$**, so the transition kernels $\overline{P}_0, \overline{P}_1, \dots, \overline{P}_{n-1}$ are **mutually independent**! Let $\overline{U}_t, \overline{T}^+$ (and $\overline{L}_t, \overline{T}^-$) be the backward Snell envelopes and greedy stopping policies produced by Stage 3 using $\overline{P}_t$ whenever $k_t(s) \ge 1$ (and stopping whenever $k_t(s) = 0$). On the quota-feasibility event
$$\mathcal{Q} := \bigcap_{t=0}^{n-1} \bigcap_{s \in \mathcal{X}_t : k_t(s) \ge 1} \big\{N_t^{\mathrm{dp}}(s) \ge k_t(s)\big\},$$
we have $\widetilde{P}_t(\cdot \mid s) = \overline{P}_t(\cdot \mid s)$ identically for all $(t, s)$ with $k_t(s) \ge 1$, hence $\hat{U}_t = \overline{U}_t$, $\hat{T}^+ = \overline{T}^+$, $\hat{L}_t = \overline{L}_t$, and $\hat{T}^- = \overline{T}^-$ pointwise on $\mathcal{Q}$.

**Step 2 (High-probability concentration events).** Recall the one-sided Bernstein inequality for $W \sim \mathrm{Bin}(N_1, p)$ with mean $\mu = N_1 p$ (summands centered in $[-1, 1]$, variance sum $\le \mu$): for $\tau = \sqrt{2\mu L} + \frac{2}{3}L$, $\frac{\tau^2}{2\mu + \frac{2}{3}\tau} \ge L$, so $\mathbb{P}(W > \mu + \tau) \le e^{-L}$ and $\mathbb{P}(W < \mu - \tau) \le e^{-L}$. Define:
- $\mathcal{A}_{t, s}^{\mathrm{est}, +}$ ($0 \le t \le n, s \in \mathcal{X}_t$): $N_t^{\mathrm{est}}(s) \le \mu_t(s) + \sqrt{2\mu_t(s)L} + \frac{2}{3}L$.
- $\mathcal{A}_{t, s}^{\mathrm{est}, -}$ ($0 \le t \le n, s \in \mathcal{X}_t$): $N_t^{\mathrm{est}}(s) \ge \mu_t(s) - \sqrt{2\mu_t(s)L} - \frac{2}{3}L$.
- $\mathcal{A}_{t, s}^{\mathrm{dp}, -}$ ($0 \le t < n, s \in \mathcal{X}_t$): $N_t^{\mathrm{dp}}(s) \ge \mu_t(s) - \sqrt{2\mu_t(s)L} - \frac{2}{3}L$.
- $\mathcal{E}_{t, s}^+$ ($0 \le t < n, s \in \mathcal{X}_t$): either $k_t(s) = 0$ or
  $$\left|\big(\overline{P}_t(\cdot \mid s) - P_t(\cdot \mid s)\big)^\top \overline{U}_{t+1}\right| \le \sqrt{\frac{2\,\mathrm{Var}_P(\overline{U}_{t+1}(S_{t+1}) \mid S_t = s)\,L}{k_t(s)}} + \frac{2 R L}{3 k_t(s)}.$$
  Because $\overline{U}_{t+1}$ is a function solely of $(\mathcal{D}_{\mathrm{est}}, \mathcal{Z}_{t+1}, \dots, \mathcal{Z}_{n-1})$, conditioned on $(\mathcal{D}_{\mathrm{est}}, \mathcal{Z}_{> t})$ both $k_t(s)$ and $\overline{U}_{t+1} \in [a, b]^{\mathcal{X}_{t+1}}$ are deterministic and independent of $\mathcal{Z}_t$. Two-sided Bernstein's inequality yields $\mathbb{P}((\mathcal{E}_{t, s}^+)^c \mid \mathcal{D}_{\mathrm{est}}, \mathcal{Z}_{> t}) \le 2 e^{-L}$, hence unconditionally $\mathbb{P}((\mathcal{E}_{t, s}^+)^c) \le 2 e^{-L}$. Analogously define $\mathcal{E}_{t, s}^-$ for $-\overline{L}_{t+1}$ with $\mathbb{P}((\mathcal{E}_{t, s}^-)^c) \le 2 e^{-L}$.

Let $\mathcal{G}$ be the intersection of all $\mathcal{A}^{\mathrm{est}, \pm}_{t,s}$, $\mathcal{A}^{\mathrm{dp}, -}_{t,s}$, and $\mathcal{E}^{\pm}_{t,s}$. By a union bound:
$$\mathbb{P}(\mathcal{G}^c) \le \big(2(n+1)M + n M + 4 n M\big)e^{-L} \le 7(n+1)M \cdot \frac{\delta}{24(n+1)M} = \frac{7}{24}\delta < \frac{2}{3}\delta.$$

**Step 3 (Verification of $\mathcal{G} \subseteq \mathcal{Q}$ and heavy-state quota lower bound).** Assume $\mathcal{G}$ holds. By AM–GM:
- $\sqrt{2\mu L} \le \frac{1}{2}\mu + L$, so $\mathcal{A}_{t, s}^{\mathrm{est}, +}$ gives $N_t^{\mathrm{est}}(s) \le \frac{3}{2}\mu_t(s) + \frac{5}{3}L$, whence $\frac{1}{2} N_t^{\mathrm{est}}(s) - 4L \le \frac{3}{4}\mu_t(s) - \frac{19}{6}L < \frac{3}{4}\mu_t(s) - 3L$.
- $\sqrt{2\mu L} \le \frac{1}{4}\mu + 2L$, so $\mathcal{A}_{t, s}^{\mathrm{dp}, -}$ gives $N_t^{\mathrm{dp}}(s) \ge \frac{3}{4}\mu_t(s) - \frac{8}{3}L > \frac{3}{4}\mu_t(s) - 3L$.
Combining both inequalities shows that whenever $k_t(s) \ge 1$, $k_t(s) \le \frac{1}{2} N_t^{\mathrm{est}}(s) - 4L < N_t^{\mathrm{dp}}(s)$, proving $\mathcal{G} \subseteq \mathcal{Q}$ (so $\hat{U} = \overline{U}$ and $\hat{T}^\pm = \overline{T}^\pm$).

Moreover, by $\mathcal{A}_{t, s}^{\mathrm{est}, -}$ and AM–GM, $N_t^{\mathrm{est}}(s) \ge \frac{3}{4}\mu_t(s) - \frac{8}{3}L$. For every $s \in S_{\mathrm{heavy}, t}$ ($\mu_t(s) \ge 32 L$ and $L > 3.87 > 1.5$):
- $N_t^{\mathrm{est}}(s) \ge 24L - \frac{8}{3}L > 21L > 0$, so $\hat{f}_t(s) = f_t(s)$ for all $0 \le t \le n$;
- For $0 \le t < n$:
  $$k_t(s) \ge \frac{1}{2} N_t^{\mathrm{est}}(s) - 4L - 1 \ge \frac{3}{8}\mu_t(s) - \frac{16}{3}L - 1 \ge \frac{3}{8}\mu_t(s) - 6L \ge \left(\frac{3}{8} - \frac{6}{32}\right)\mu_t(s) = \frac{3}{16} N_1 p_t(s). \tag{1}$$

**Step 4 (Variance-aware recursion without $M^2$).** We analyze the upper DP on $\mathcal{G}$ (the lower DP follows identically for $-X$). Let $U_t$ be the true upper Snell envelope, $v_t^+(s) := \mathrm{Var}_P(U_{t+1}(S_{t+1}) \mid S_t = s)$, $\Delta_t(s) := |\overline{U}_t(s) - U_t(s)| \in [0, R]$, $\mathcal{E}_t := \mathbb{E}[\Delta_t(S_t)]$, and $\mathcal{E}^* := \max_{0 \le t \le n} \mathcal{E}_t$. For $0 \le t < n$ and $s \in S_{\mathrm{heavy}, t}$, set $\delta_t(s) := |(\overline{P}_t(\cdot \mid s) - P_t(\cdot \mid s))^\top \overline{U}_{t+1}|$. By Minkowski's inequality for conditional standard deviation:
$$\sqrt{\mathrm{Var}_P(\overline{U}_{t+1}(S_{t+1}) \mid S_t = s)} \le \sqrt{v_t^+(s)} + \sqrt{\mathrm{Var}_P(\overline{U}_{t+1}(S_{t+1}) - U_{t+1}(S_{t+1}) \mid S_t = s)} \le \sqrt{v_t^+(s)} + \sqrt{\mathbb{E}[\Delta_{t+1}(S_{t+1})^2 \mid S_t = s]}.$$
Applying $\mathcal{E}_{t, s}^+$ and (1) ($k_t(s) \ge \frac{3}{16} N_1 p_t(s)$, so $\frac{2}{3/16} = \frac{32}{3}$ and $\frac{2/3}{3/16} = \frac{32}{9}$), then summing over $s \in S_{\mathrm{heavy}, t}$:
$$\sum_{s \in S_{\mathrm{heavy}, t}} p_t(s)\,\delta_t(s) \le \underbrace{\sqrt{\frac{32 L}{3 N_1}} \sum_{s \in \mathcal{X}_t} \sqrt{p_t(s) v_t^+(s)}}_{=: \tau_t} + \sqrt{\frac{32 L}{3 N_1}} \sum_{s \in \mathcal{X}_t} \sqrt{p_t(s)\,\mathbb{E}[\Delta_{t+1}(S_{t+1})^2 \mid S_t = s]} + \frac{32 M R L}{9 N_1}.$$
By Cauchy–Schwarz over $s \in \mathcal{X}_t$ and $\Delta_{t+1}(s')^2 \le R\Delta_{t+1}(s')$:
$$\sum_{s \in \mathcal{X}_t} \sqrt{p_t(s)\,\mathbb{E}[\Delta_{t+1}(S_{t+1})^2 \mid S_t = s]} \le \sqrt{M\,\mathbb{E}[\Delta_{t+1}(S_{t+1})^2]} \le \sqrt{M R\,\mathcal{E}_{t+1}} \le \sqrt{M R\,\mathcal{E}^*}. \tag{2}$$
Also, by Cauchy–Schwarz over all $\le nM$ pairs $(t, s)$ and Phase 2 Lemma P2.1 (since $U_t(S_t) \in [a, b]$ is a supermartingale):
$$\sum_{t=0}^{n-1} \tau_t \le \sqrt{\frac{32 L}{3 N_1}} \cdot \sqrt{n M \sum_{t=0}^{n-1} \mathbb{E}[v_t^+(S_t)]} \le R\sqrt{\frac{32 n M L}{3 N_1}}. \tag{3}$$

Now bound $\mathcal{E}_t$: at $t = n$, $\Delta_n(s) = 0$ on $S_{\mathrm{heavy}, n}$ and $\Delta_n(s) \le R$ on $S_{\mathrm{light}, n}$, so $\mathcal{E}_n \le \frac{32 M R L}{N_1}$. For $0 \le t < n$ and $s \in S_{\mathrm{heavy}, t}$, $|\overline{U}_t(s) - U_t(s)| \le \delta_t(s) + P_t(\cdot \mid s)^\top \Delta_{t+1}$; bounding $S_{\mathrm{light}, t}$ by $\frac{32 M R L}{N_1}$ and using (2) gives
$$\mathcal{E}_t \le \mathcal{E}_{t+1} + \tau_t + \sqrt{\frac{32 M R L}{3 N_1}}\sqrt{\mathcal{E}^*} + \frac{(32 + \frac{32}{9}) M R L}{N_1} \le \mathcal{E}_{t+1} + \tau_t + \sqrt{\frac{32 M R L}{3 N_1}}\sqrt{\mathcal{E}^*} + \frac{36 M R L}{N_1}.$$
Summing from $r = t$ to $n - 1$ and applying (3) yields, for every $t \in \{0, \dots, n\}$,
$$\mathcal{E}_t \le R\sqrt{\frac{32 n M L}{3 N_1}} + n\sqrt{\frac{32 M R L}{3 N_1}}\sqrt{\mathcal{E}^*} + \frac{(36 n + 32) M R L}{N_1}.$$
Taking $\max_{0 \le t \le n}$ on the LHS, applying AM–GM ($n\sqrt{\frac{32 M R L}{3 N_1}}\sqrt{\mathcal{E}^*} \le \frac{1}{2}\mathcal{E}^* + \frac{16 n^2 M R L}{3 N_1}$), noting $\frac{16}{3} n^2 + 36 n + 32 \le 74 n^2$ for all $n \ge 1$, and setting $A := R\sqrt{\frac{32 n M L}{3 N_1}} + \frac{74\, n^2 M R L}{N_1}$:
$$\frac{1}{2}\mathcal{E}^* \le A \implies \mathcal{E}^* \le 2A = 2 R\sqrt{\frac{32 n M L}{3 N_1}} + \frac{148\, n^2 M R L}{N_1}. \tag{4}$$

Next, let $V_t : \mathcal{X}_t \to [a, b]$ be the true policy value of $\overline{T}^+$ defined by backward induction ($V_n = f_n$; $V_t(s) = f_t(s)$ if $\overline{T}^+$ stops at $(t, s)$, else $P_t(\cdot \mid s)^\top V_{t+1}$), and set $e_t(s) := |\overline{U}_t(s) - V_t(s)|$. For $s \in S_{\mathrm{heavy}, t}$, $e_t(s) \le \delta_t(s) + P_t(\cdot \mid s)^\top e_{t+1}$ (holding both when $\overline{T}^+$ stops and when it continues). Summing over $s$ and $t = 0, \dots, n - 1$ (with $\mathbb{E}[e_n(S_n)] \le \frac{32 M R L}{N_1}$) and applying the same AM–GM bound and (4) yields
$$\mathbb{E}[e_0(S_0)] \le R\sqrt{\frac{32 n M L}{3 N_1}} + n\sqrt{\frac{32 M R L}{3 N_1}}\sqrt{\mathcal{E}^*} + \frac{(36 n + 32) M R L}{N_1} \le \frac{1}{2}\mathcal{E}^* + A \le 2A.$$
Combining $\mathcal{E}_0 \le \mathcal{E}^* \le 2A$ with $\mathbb{E}[e_0(S_0)] \le 2A$:
$$0 \le \Gamma^+(X) - \mathbb{E}[X_{\hat{T}^+} - X_0] \le \mathcal{E}_0 + \mathbb{E}[e_0(S_0)] \le 4A = 4 R\sqrt{\frac{32 n M L}{3 N_1}} + \frac{296\, n^2 M R L}{N_1}.$$
For $N_1 \ge \max\!\left(\frac{2731\, n M R^2 L}{\varepsilon^2},\; \frac{1184\, n^2 M R L}{\varepsilon}\right)$: the first term is $\le R\sqrt{\frac{512}{3 \cdot 2731}}\,\frac{\varepsilon}{R} = \sqrt{\frac{512}{8193}}\,\varepsilon < \frac{\varepsilon}{4}$, and the second term is $\le \frac{296}{1184}\varepsilon = \frac{\varepsilon}{4}$, yielding $\mathbb{E}[X_{\hat{T}^+} - X_0] \ge \Gamma^+(X) - \frac{\varepsilon}{2}$ (and identically $\mathbb{E}[X_0 - X_{\hat{T}^-}] \ge \Gamma^-(X) - \frac{\varepsilon}{2}$).

**Step 5 (Validation).** Exactly as in Phase 1 Theorem 3.1 Step C, $\mathcal{D}_{\mathrm{val}}$ of size $m_{\mathrm{val}} = \lceil \frac{32 R^2 \ln(12/\delta)}{\varepsilon^2} \rceil$ estimates both values to within $\frac{\varepsilon}{4}$ with failure probability $\le \frac{\delta}{3}$, giving total failure probability $< \frac{2}{3}\delta + \frac{1}{3}\delta = \delta$. $\square$

---

## 2. Resolution of $\mathrm{OP3}'$: Computational Distributional Dense-Martingale & Superhedging Duality

Phase 2 Theorem P2.8 established distributional dense-martingale indistinguishability via Sion's minimax theorem and unrestricted LP superhedging—non-constructive and without circuit-complexity control on the trading strategy $H$. Here we unify Aldous's MPP framework, Shafer–Vovk game-theoretic superhedging, and Trevisan–Tulsiani–Vadhan (TTV) / Outcome Indistinguishability boosting via two **completely constructive, Hahn–Banach-free** Multiplicative Weights theorems:
1. **Theorem P3.2 (Complexity-Preserving $(\mathcal{F}, \mathcal{H})$ Superhedging / Pseudo-Martingale Dichotomy)**: Restricting betting to a low-complexity class $\mathcal{H}$ yields a constructive $K$-round dichotomy with explicit circuit-size overhead $O(K)$ and universal limited-liability floor $> -2$, with a matching soundness converse.
2. **Theorem P3.3 (Constructive Finite-$\mathcal{F}$ Sparse-Martingale Dichotomy)**: For any finite test class $\mathcal{F}$ (e.g., all size-$s$ circuits, $\ln|\mathcal{F}| = O(s\log s)$) with an approximate martingale/superhedging oracle, $K = O(\ln|\mathcal{F}|/\varepsilon^2)$ rounds constructively output either an explicit $K$-sparse mixture of exact true martingales $\bar{\nu} \in \mathcal{P}_{\mathrm{mart}}(\mathcal{X})$ or a limited-liability superhedging witness.

### 2.1 Setup: Path Space, Predictable Strategies, and MWU Regret Lemma

Let $\mathcal{X} \subseteq [-1, 1]^{n+1}$ be a finite path domain with $|\mathcal{X}| \ge 2$ (e.g., $G^{n+1}$ for a finite grid $G \subseteq [-1, 1]$, where $\ln|\mathcal{X}| = (n+1)\ln|G|$), and let $\mu \in \Delta(\mathcal{X})$ be a trajectory law. For any predictable trading strategy $H = (H_0, \dots, H_{n-1})$ ($H_t$ depending only on the prefix $y_{\le t} = (y_0, \dots, y_t)$), define its **cumulative wealth gain** on path $y \in \mathcal{X}$:
$$W_H(y) := \sum_{t=0}^{n-1} H_t(y_{\le t})\,(y_{t+1} - y_t).$$

**Lemma P3.2a (Elementary Multiplicative Weights Regret Bound)** `[Lean 4]`  
Let $\mathcal{A}$ be a finite set with $|\mathcal{A}| \ge 2$, $M_{\mathrm{loss}} > 0$, $\eta \in \big(0, \frac{1}{2 M_{\mathrm{loss}}}\big]$, and let $\ell_0, \dots, \ell_{K-1} : \mathcal{A} \to [-M_{\mathrm{loss}}, M_{\mathrm{loss}}]$ be any sequence of $K \ge 1$ bounded loss functions. Define $p^{(0)} := \mathrm{Unif}(\mathcal{A})$ and $p^{(k+1)}(a) \propto p^{(k)}(a)\exp(-\eta\,\ell_k(a))$ ($0 \le k < K$). Then for **every** $a^* \in \mathcal{A}$:
$$\frac{1}{K}\sum_{k=0}^{K-1} \mathbb{E}_{a \sim p^{(k)}}[\ell_k(a)] \le \frac{1}{K}\sum_{k=0}^{K-1} \ell_k(a^*) + \eta M_{\mathrm{loss}}^2 + \frac{\ln|\mathcal{A}|}{\eta K}.$$

*Proof.* First observe that $g(x) := 1 - x + x^2 - e^{-x}$ satisfies $g(0) = g'(0) = 0$ and $g''(x) = 2 - e^{-x} \ge 2 - e^{1/2} > 0$ on $[-1/2, 1/2]$, so $e^{-x} \le 1 - x + x^2$ for all $x \in [-1/2, 1/2]$. Let $Z_k := \sum_{a \in \mathcal{A}} \exp\!\big(-\eta\sum_{j < k} \ell_j(a)\big)$ (so $Z_0 = |\mathcal{A}|$ and $p^{(k)}(a) = Z_k^{-1}\exp(-\eta\sum_{j < k}\ell_j(a))$). Since $|\eta\ell_k(a)| \le 1/2$, we have
$$\frac{Z_{k+1}}{Z_k} = \mathbb{E}_{a \sim p^{(k)}}\big[e^{-\eta \ell_k(a)}\big] \le 1 - \eta\,\mathbb{E}_{p^{(k)}}[\ell_k] + \eta^2 M_{\mathrm{loss}}^2 \le \exp\!\big(-\eta\,\mathbb{E}_{p^{(k)}}[\ell_k] + \eta^2 M_{\mathrm{loss}}^2\big).$$
Taking logarithms, summing over $k = 0, \dots, K-1$, and using $Z_K \ge \exp(-\eta\sum_{k=0}^{K-1} \ell_k(a^*))$ gives
$$-\eta\sum_{k=0}^{K-1} \ell_k(a^*) - \ln|\mathcal{A}| \le \ln Z_K - \ln Z_0 \le -\eta\sum_{k=0}^{K-1} \mathbb{E}_{p^{(k)}}[\ell_k] + K\eta^2 M_{\mathrm{loss}}^2.$$
Rearranging and dividing by $\eta K$ completes the proof. $\square$

### 2.2 Complexity-Preserving $(\mathcal{F}, \mathcal{H})$ Superhedging / Pseudo-Martingale Dichotomy

Fix a bounded test class $\mathcal{F} \subseteq [-1, 1]^{\mathcal{X}}$ and a restricted class $\mathcal{H}$ of low-complexity predictable trading strategies with bounded wealth $W_H : \mathcal{X} \to [-B, B]$ ($B \ge 1$; e.g., circuits of size $s'$ with $\sum_{t=0}^{n-1} |H_t(y_{\le t})| \le B/2$). Fix a scaling parameter $\Lambda > 0$ (controlling the target martingale tolerance $\gamma := \varepsilon/\Lambda$) and define the **joint $(\mathcal{F}, \mathcal{H})$ auditing oracle** $\mathcal{O}_{\mathrm{joint}}(\mathcal{F}, \mathcal{H}, \Lambda, \varepsilon)$: given $\nu \in \Delta(\mathcal{X})$, it either returns `PASS` (certifying both $\sup_{f \in \mathcal{F}} |\mathbb{E}_\mu[f] - \mathbb{E}_\nu[f]| \le \varepsilon$ and $\sup_{H \in \mathcal{H}} \mathbb{E}_\nu[W_H] \le \varepsilon/\Lambda$), or returns either a Type-1 witness $f \in \pm\mathcal{F}$ with $\mathbb{E}_\mu[f] - \mathbb{E}_\nu[f] > \varepsilon$ or a Type-2 witness $H \in \mathcal{H}$ with $\Lambda\,\mathbb{E}_\nu[W_H] > \varepsilon$.

**Theorem P3.2 (Computational Distributional $(\mathcal{F}, \mathcal{H})$ Superhedging & Pseudo-Martingale Dichotomy)** `[Lean 4]` `[Python]`  
Let $\mathcal{X} \subseteq [-1, 1]^{n+1}$ ($|\mathcal{X}| \ge 2$), $\mu \in \Delta(\mathcal{X})$, $\mathcal{F} \subseteq [-1, 1]^{\mathcal{X}}$, $\mathcal{H}$ be a class of predictable strategies with $W_H \in [-B, B]^{\mathcal{X}}$ ($B \ge 1$), $\Lambda > 0$, and $\varepsilon \in (0, 2]$. Set
$$M_{\mathrm{loss}} := \max(1, \Lambda B), \qquad \eta := \frac{\varepsilon}{4 M_{\mathrm{loss}}^2}, \qquad K := \left\lceil \frac{16 M_{\mathrm{loss}}^2 \ln|\mathcal{X}|}{\varepsilon^2} \right\rceil.$$
Initialize $\nu^{(0)} := \mathrm{Unif}(\mathcal{X})$. For $k = 0, \dots, K - 1$, query $\mathcal{O}_{\mathrm{joint}}(\mathcal{F}, \mathcal{H}, \Lambda, \varepsilon)$ on $\nu^{(k)}$: if `PASS`, halt and output $\nu^{(k)}$; if Type-1 $f_k \in \pm\mathcal{F}$ is returned, set $\ell_k := -f_k$; if Type-2 $H_k \in \mathcal{H}$ is returned, set $\ell_k := \Lambda W_{H_k}$; and update $\nu^{(k+1)}(y) \propto \nu^{(k)}(y)\exp(-\eta\,\ell_k(y))$.

Then within $K$ oracle calls, **at least one** of the following holds:
1. **(Explicit $(\mathcal{F}, \varepsilon)$-Indistinguishable $(\mathcal{H}, \varepsilon/\Lambda)$-Practical Martingale Law)** The algorithm halts at some $k < K$ and outputs $\nu^{(k)} \in \Delta(\mathcal{X})$ (an exponential tilt of $\mathrm{Unif}(\mathcal{X})$ by $k$ functions from $\mathcal{F} \cup \mathcal{H}$) satisfying
   $$\sup_{f \in \mathcal{F}} \big|\mathbb{E}_\mu[f] - \mathbb{E}_{\nu^{(k)}}[f]\big| \le \varepsilon \qquad \text{and} \qquad \sup_{H \in \mathcal{H}} \mathbb{E}_{\nu^{(k)}}\big[W_H\big] \le \frac{\varepsilon}{\Lambda}.$$
2. **(Low-Complexity Limited-Liability Superhedging Strategy)** Let $I_1, I_2$ partition $\{0, \dots, K-1\}$ into Type-1 and Type-2 rounds, and define the $K$-sparse test $\bar{f} := \frac{1}{K}\sum_{k \in I_1} f_k \in [-1, 1]^{\mathcal{X}}$, constant $c^* := \mathbb{E}_\mu[\bar{f}] - \frac{\varepsilon}{2}$, and **$K$-sparse predictable trading strategy**
   $$H^*_t(y_{\le t}) := \frac{\Lambda}{K}\sum_{k \in I_2} H_{k, t}(y_{\le t}) \qquad \Big(\text{circuit size } O(K \cdot \mathrm{size}(\mathcal{H}))\Big).$$
   Then $H^*$ simultaneously satisfies:
   - *(Strict superhedging)* $c^* + W_{H^*}(y) > \bar{f}(y)$ for **every** path $y \in \mathcal{X}$;
   - *(Universal limited-liability floor, independent of $\Lambda$ and $B$!)* $W_{H^*}(y) > -2 + \frac{\varepsilon}{2} > -2$ for **every** path $y \in \mathcal{X}$ (and $|W_{H^*}(y)| \le \Lambda B$);
   - *(Profit extraction against $\mu$)* $\mathbb{E}_\mu[W_{H^*}] > \frac{\varepsilon}{2}$.
3. **(Exact Soundness Converse)** Conversely, if (2) holds (i.e., $c^* + W_{H^*} > \bar{f}$ everywhere for $c^* = \mathbb{E}_\mu[\bar{f}] - \frac{\varepsilon}{2}$ with $\bar{f} = \frac{1}{K}\sum_{k \in I_1} f_k$ and $H^* = \frac{\Lambda}{K}\sum_{k \in I_2} H_k$), then for any $\varepsilon_1, \gamma_1 \ge 0$ with $\max(\varepsilon_1, \Lambda \gamma_1) \le \frac{\varepsilon}{2}$ (in particular whenever $\varepsilon_1 + \Lambda \gamma_1 \le \frac{\varepsilon}{2}$), **no** distribution $\nu \in \Delta(\mathcal{X})$ can satisfy both $\sup_{f \in \mathcal{F}} |\mathbb{E}_\mu[f] - \mathbb{E}_\nu[f]| \le \varepsilon_1$ and $\sup_{H \in \mathcal{H}} \mathbb{E}_\nu[W_H] \le \gamma_1$ (and in particular no exact true martingale $\nu \in \mathcal{P}_{\mathrm{mart}}(\mathcal{X})$ can match $\mu$ on $\mathcal{F}$ within $\frac{\varepsilon}{2}$!).

*(Complexity scaling on $\mathcal{X} = G^{n+1}$: $\ln|\mathcal{X}| = (n+1)\ln|G|$, so $K = O\!\left(\frac{n \ln|G| \cdot \max(1, \Lambda^2 B^2)}{\varepsilon^2}\right)$, which is strictly polynomial in $n, \log|G|, \Lambda, B, 1/\varepsilon$!)*

*Proof.* Since $M_{\mathrm{loss}} \ge 1$ and $\varepsilon \le 2$, we have $\eta = \frac{\varepsilon}{4 M_{\mathrm{loss}}^2} \le \frac{1}{2 M_{\mathrm{loss}}}$ and $|\ell_k(y)| \le M_{\mathrm{loss}}$ for all $k, y$. Suppose the algorithm does not halt in $K$ rounds. By definition of the oracle:
- For $k \in I_1$: $\mathbb{E}_{\nu^{(k)}}[\ell_k] = -\mathbb{E}_{\nu^{(k)}}[f_k] > \varepsilon - \mathbb{E}_\mu[f_k]$.
- For $k \in I_2$: $\mathbb{E}_{\nu^{(k)}}[\ell_k] = \Lambda\,\mathbb{E}_{\nu^{(k)}}[W_{H_k}] > \varepsilon$.

Averaging over $k = 0, \dots, K-1$ yields $\frac{1}{K}\sum_{k=0}^{K-1} \mathbb{E}_{\nu^{(k)}}[\ell_k] > \varepsilon - \mathbb{E}_\mu[\bar{f}]$. On the other hand, for every $y \in \mathcal{X}$, $\frac{1}{K}\sum_{k=0}^{K-1} \ell_k(y) = -\bar{f}(y) + W_{H^*}(y)$ (by linearity of $H \mapsto W_H$), and $\eta M_{\mathrm{loss}}^2 + \frac{\ln|\mathcal{X}|}{\eta K} \le \frac{\varepsilon}{4} + \frac{\varepsilon}{4} = \frac{\varepsilon}{2}$. Applying Lemma P3.2a with $\mathcal{A} = \mathcal{X}$ gives, for every $y \in \mathcal{X}$:
$$\varepsilon - \mathbb{E}_\mu[\bar{f}] < -\bar{f}(y) + W_{H^*}(y) + \frac{\varepsilon}{2} \iff c^* + W_{H^*}(y) > \bar{f}(y).$$
Since $|\bar{f}(y)| \le \frac{|I_1|}{K} \le 1$ and $|\mathbb{E}_\mu[\bar{f}]| \le 1$, it follows immediately that for every $y \in \mathcal{X}$,
$$W_{H^*}(y) > \bar{f}(y) - \mathbb{E}_\mu[\bar{f}] + \frac{\varepsilon}{2} \ge -2 + \frac{\varepsilon}{2} > -2,$$
and taking expectation under $\mu$ gives $\mathbb{E}_\mu[W_{H^*}] > \mathbb{E}_\mu[\bar{f}] - c^* = \frac{\varepsilon}{2}$, proving (2).

For (3), taking expectation under any $\nu \in \Delta(\mathcal{X})$ of $c^* + W_{H^*} > \bar{f}$ and using $|I_1| + |I_2| = K$ with $\varepsilon_1, \gamma_1 \ge 0$ yields
$$\frac{\varepsilon}{2} < \big(\mathbb{E}_\mu[\bar{f}] - \mathbb{E}_\nu[\bar{f}]\big) + \mathbb{E}_\nu[W_{H^*}] \le \frac{|I_1|}{K}\sup_{f \in \mathcal{F}}|\mathbb{E}_\mu[f] - \mathbb{E}_\nu[f]| + \frac{|I_2|}{K}\Lambda\sup_{H \in \mathcal{H}} \mathbb{E}_\nu[W_H] \le \frac{|I_1|}{K}\varepsilon_1 + \frac{|I_2|}{K}\Lambda\gamma_1 \le \max(\varepsilon_1, \Lambda\gamma_1),$$
contradicting $\max(\varepsilon_1, \Lambda\gamma_1) \le \frac{\varepsilon}{2}$. For any exact martingale $\nu \in \mathcal{P}_{\mathrm{mart}}(\mathcal{X})$, $\mathbb{E}_\nu[W_H] = 0$ ($\gamma_1 = 0$), forcing $\sup_{f \in \mathcal{F}}|\mathbb{E}_\mu[f] - \mathbb{E}_\nu[f]| > \frac{\varepsilon}{2}$. $\square$

### 2.3 Constructive Sparse-Martingale Dichotomy for Finite Test Classes $\mathcal{F}$

When an *exact* true martingale law $\bar{\nu} \in \mathcal{P}_{\mathrm{mart}}(\mathcal{X})$ is desired (with zero martingale error $\gamma = 0$), running MWU on the finite test class $\pm\mathcal{F}$ (e.g., all size-$s$ circuits, where $\ln(2|\mathcal{F}|) = O(s\log s)$) constructively produces a **$K$-sparse mixture of true martingales** without Sion's minimax theorem.

**Theorem P3.3 (Constructive Sparse-Martingale / Superhedging Dichotomy)** `[Lean 4]` `[Python]`  
Let $\mathcal{X} \subseteq [-1, 1]^{n+1}$ be a finite path domain with $\mathcal{P}_{\mathrm{mart}}(\mathcal{X}) \neq \emptyset$, $\mu \in \Delta(\mathcal{X})$, $\mathcal{F} \subseteq [-1, 1]^{\mathcal{X}}$ be a finite nonempty test class, and $\varepsilon \in (0, 2]$. Assume access to an approximate martingale-maximization oracle $\mathcal{O}_{\mathrm{mart}}(f, \tau)$ that, given $f \in \mathrm{conv}(\pm\mathcal{F})$ and $\tau > 0$, returns $\nu \in \mathcal{P}_{\mathrm{mart}}(\mathcal{X})$ with $\mathbb{E}_\nu[f] \ge \pi_{\mathrm{sup}}(f) - \tau$ (where $\pi_{\mathrm{sup}}(f) = \max_{\nu \in \mathcal{P}_{\mathrm{mart}}(\mathcal{X})} \mathbb{E}_\nu[f]$). Set
$$\eta := \frac{\varepsilon}{32}, \qquad K := \left\lceil \frac{256 \ln(2|\mathcal{F}|)}{\varepsilon^2} \right\rceil.$$
Run MWU over the signed-pair index set $\mathcal{A} := \mathcal{F} \times \{-1, +1\}$ (so $|\mathcal{A}| = 2|\mathcal{F}| \ge 2$ always, even when $\mathcal{F} = \{0\}$!) initialized at $p^{(0)} = \mathrm{Unif}(\mathcal{A})$: at round $k = 0, \dots, K-1$, form $\bar{f}^{(k)} := \sum_{(f, s) \in \mathcal{A}} p^{(k)}(f, s)\,s f \in \mathrm{conv}(\pm\mathcal{F})$, call $\nu^{(k)} := \mathcal{O}_{\mathrm{mart}}(\bar{f}^{(k)}, \varepsilon/4)$, and if $\mathbb{E}_\mu[\bar{f}^{(k)}] - \mathbb{E}_{\nu^{(k)}}[\bar{f}^{(k)}] > \frac{3}{4}\varepsilon$ halt; otherwise set $\ell_k(f, s) := -s(\mathbb{E}_\mu[f] - \mathbb{E}_{\nu^{(k)}}[f]) \in [-2, 2]$ and update $p^{(k+1)}(f, s) \propto p^{(k)}(f, s)\exp(-\eta\,\ell_k(f, s))$.

Then within $K$ oracle calls, **at least one** of the following holds:
1. **(Explicit $K$-Sparse Exact Martingale Mixture)** The algorithm completes all $K$ rounds and outputs the **exact true martingale law** $\bar{\nu} := \frac{1}{K}\sum_{k=0}^{K-1} \nu^{(k)} \in \mathcal{P}_{\mathrm{mart}}(\mathcal{X})$ satisfying
   $$\sup_{f \in \mathcal{F}} \big|\mathbb{E}_\mu[f] - \mathbb{E}_{\bar{\nu}}[f]\big| \le \varepsilon.$$
2. **(Superhedging Profit Witness)** At some round $k < K$, $\bar{f}^{(k)} \in \mathrm{conv}(\pm\mathcal{F})$ satisfies $\mathbb{E}_\mu[\bar{f}^{(k)}] - \pi_{\mathrm{sup}}(\bar{f}^{(k)}) > \frac{\varepsilon}{2}$, hence there exists a limited-liability predictable trading strategy $H^*$ ($W_{H^*}(y) \ge -2$ for all $y \in \mathcal{X}$) earning $\mathbb{E}_\mu[W_{H^*}] > \frac{\varepsilon}{2}$.

*Proof.* Since the martingale equations $\sum_{y : y_{\le t} = p} q(y)(y_{t+1} - y_t) = 0$ are linear in $q \in \Delta(\mathcal{X})$, $\mathcal{P}_{\mathrm{mart}}(\mathcal{X})$ is convex, so $\bar{\nu} = \frac{1}{K}\sum_{k=0}^{K-1} \nu^{(k)} \in \mathcal{P}_{\mathrm{mart}}(\mathcal{X})$. If the algorithm halts at round $k < K$, then by the oracle guarantee $\mathbb{E}_{\nu^{(k)}}[\bar{f}^{(k)}] \ge \pi_{\mathrm{sup}}(\bar{f}^{(k)}) - \frac{\varepsilon}{4}$, we obtain
$$\mathbb{E}_\mu[\bar{f}^{(k)}] - \pi_{\mathrm{sup}}(\bar{f}^{(k)}) \ge \mathbb{E}_\mu[\bar{f}^{(k)}] - \mathbb{E}_{\nu^{(k)}}[\bar{f}^{(k)}] - \frac{\varepsilon}{4} > \frac{3}{4}\varepsilon - \frac{1}{4}\varepsilon = \frac{\varepsilon}{2},$$
and Phase 2 Theorem P2.8 yields $H^*$ with $W_{H^*} \ge -2$ everywhere and $\mathbb{E}_\mu[W_{H^*}] > \frac{\varepsilon}{2}$. Otherwise, $\mathbb{E}_{p^{(k)}}[-\ell_k] = \mathbb{E}_\mu[\bar{f}^{(k)}] - \mathbb{E}_{\nu^{(k)}}[\bar{f}^{(k)}] \le \frac{3}{4}\varepsilon$ for every $k < K$. Applying Lemma P3.2a with $|\mathcal{A}| = 2|\mathcal{F}| \ge 2$ and $M_{\mathrm{loss}} = 2$ (noting $\eta = \frac{\varepsilon}{32} \le \frac{1}{16} < \frac{1}{4} = \frac{1}{2 M_{\mathrm{loss}}}$ and $\eta M_{\mathrm{loss}}^2 + \frac{\ln(2|\mathcal{F}|)}{\eta K} \le \frac{\varepsilon}{8} + \frac{\varepsilon}{8} = \frac{\varepsilon}{4}$) gives, for every $(f^*, s^*) \in \mathcal{A}$:
$$s^*\big(\mathbb{E}_\mu[f^*] - \mathbb{E}_{\bar{\nu}}[f^*]\big) = \frac{1}{K}\sum_{k=0}^{K-1} (-\ell_k(f^*, s^*)) \le \frac{1}{K}\sum_{k=0}^{K-1} \mathbb{E}_{p^{(k)}}[-\ell_k] + \frac{\varepsilon}{4} \le \frac{3}{4}\varepsilon + \frac{1}{4}\varepsilon = \varepsilon. \quad \square$$

---

## 3. Resolution of $\mathrm{OP4}'$: Continuous-Time Non-Markov & Path-Dependent Barrier Checklists

Phase 2 Theorem P2.10 required $X_t$ to be a 1D Markov diffusion ($b_s = b(s, X_s)$). We now drop the Markov assumption completely and prove two polynomial-size continuous-time checklist theorems for **non-Markov Itô semimartingales** $X_t = X_0 + \int_0^t b_s(\omega)\,ds + \int_0^t \sigma_s(\omega)\,dW_s$ ($t \in [0, 1]$):
1. **Theorem P3.4 (Distribution-Free Continuous-Time Two-Sided Barrier Checklist)**: Certifies ALL uncountably many continuous-time two-sided barrier exit times $\tau_{a, b}^{\mathrm{cl}}$ and $\tau_{a, b}^{\mathrm{op}}$ ($a, b \in \mathbb{R}$) with **zero** Markov, drift-smoothness, atom, or diffusion-bound assumptions—using a checklist of size $O(B_0^3/\varepsilon^3 + 1)$ completely independent of $\sigma_s$!
2. **Theorem P3.5 & Corollary P3.6 (Continuous-Time Path-Dependent $d$-Dimensional Feature Checklist)**: Certifies ALL continuous-time stopping times $\tau \in \mathcal{T}_{[0, 1]}$ of a non-Markov semimartingale whose drift depends smoothly on an adapted $d$-dimensional running statistic $Z_t$ (such as $(X_t, m_t, M_t, \int_0^t X_r\,dr)$), with explicit Doob-$L^2$ regularity constants.

### 3.1 Continuous-Time Non-Markov Two-Sided Barrier Checklist

Let $X_t = X_0 + \int_0^t b_s\,ds + \int_0^t \sigma_s\,dW_s$ ($t \in [0, 1]$) be a continuous $(\mathcal{F}_t)$-adapted Itô semimartingale with $X_0 \in L^1(\mathbb{P})$, arbitrary progressively measurable bounded drift $|b_s(\omega)| \le B_0$ a.s., and square-integrable diffusion $Q := \mathbb{E}[\int_0^1 \sigma_s^2\,ds] < \infty$ (no $L^\infty$ bound on $\sigma_s$ and no Markov assumption!). Define the continuous-time running extrema
$$m_t := \inf_{0 \le s \le t} X_s, \qquad M_t := \sup_{0 \le s \le t} X_s \qquad (t \in [0, 1]),$$
and the two uncountable families of continuous-time two-sided barrier exit times (for all $a, b \in \mathbb{R}$):
$$\tau_{a, b}^{\mathrm{cl}} := \inf\big\{t \in [0, 1] : X_t \le a \text{ or } X_t \ge b\big\} \wedge 1, \qquad \tau_{a, b}^{\mathrm{op}} := \inf\big\{t \in [0, 1] : X_t < a \text{ or } X_t > b\big\} \wedge 1.$$

**Theorem P3.4 (Continuous-Time Non-Markov Two-Sided Barrier Checklist — Diffusion-Free Size $O(B_0^3/\varepsilon^3)$)** `[Python]`  
Fix integers $n \ge 1$ ($\Delta t := 1/n$, $t_k := k/n$) and $M \ge 2$. For each $k \in \{0, \dots, n-1\}$, let $q_{k, i}^- := \inf\{y : \mathbb{P}(m_{t_k} \le y) \ge i/M\}$ and $q_{k, i}^+ := \inf\{y : \mathbb{P}(M_{t_k} \le y) \ge i/M\}$ ($1 \le i \le M - 1$) be the $1/M$-quantiles of $m_{t_k}$ and $M_{t_k}$, and define the $\mathcal{F}_{t_k}$-measurable quantile-rectangle family
$$\mathcal{C}_k^{\mathrm{bar}}(M) := \big\{E_1 \cap E_2 : E_1 \in \mathcal{Q}_{m_{t_k}},\; E_2 \in \mathcal{Q}'_{M_{t_k}}\big\},$$
where $\mathcal{Q}_{m_{t_k}} := \{\emptyset, \Omega\} \cup \{\{m_{t_k} > q_{k, i}^-\}\}_{i=1}^{M-1}$ and $\mathcal{Q}'_{M_{t_k}} := \{\emptyset, \Omega\} \cup \{\{M_{t_k} < q_{k, i}^+\}\}_{i=1}^{M-1}$. Let $\mathcal{K}_{\mathrm{bar}}(n, M) := \{\mathrm{const}_{k/n} : 1 \le k \le n\} \cup \{\tau_{k/n, A} : 0 \le k < n,\, A \in \mathcal{C}_k^{\mathrm{bar}}(M)\}$ be the one-step probe checklist on $\mathbb{T}_n$, of cardinality
$$|\mathcal{K}_{\mathrm{bar}}(n, M)| \le n\big((M + 1)^2 + 1\big).$$
If $X$ is $(\mathcal{K}_{\mathrm{bar}}(n, M), \varepsilon_0)$-MPP, then for **every** $a, b \in \mathbb{R}$ and both $\tau \in \{\tau_{a, b}^{\mathrm{cl}}, \tau_{a, b}^{\mathrm{op}}\}$:
$$\big|\mathbb{E}[X_\tau] - \mathbb{E}[X_0]\big| \le (2n - 1)\varepsilon_0 + \frac{2 B_0}{M} + B_0 \Delta t.$$
In particular, choosing $n := \max(1, \lceil 3 B_0 / \varepsilon \rceil)$, $M := \max(2, \lceil 6 B_0 / \varepsilon \rceil)$, and $\varepsilon_0 := \frac{\varepsilon}{3(2n - 1)}$ yields an explicit checklist of size
$$|\mathcal{K}_{\mathrm{bar}}(n, M)| = O\!\left(\frac{B_0^3}{\varepsilon^3} + 1\right)$$
(completely independent of the diffusion $\sigma_s$!) certifying ALL uncountably many continuous-time two-sided barrier exit times $\tau_{a, b}^{\mathrm{cl}}$ and $\tau_{a, b}^{\mathrm{op}}$ to within $\varepsilon$.

*(Discrete-grid observable variant: Replacing $(m_{t_k}, M_{t_k})$ with the grid-only running extrema $(\tilde{m}_{t_k}, \tilde{M}_{t_k}) := (\min_{0 \le j \le k} X_{t_j}, \max_{0 \le j \le k} X_{t_j})$ gives the exact same bound $(2n - 1)\varepsilon_0 + \frac{2B_0}{M}$ across all uncountably many grid-monitored two-sided barrier exit times $\tau_{a, b}^{\mathrm{grid}} := \inf\{t_k \in \mathbb{T}_n : X_{t_k} \le a \text{ or } X_{t_k} \ge b\} \wedge 1$.)*

*Proof.* First fix arbitrary $a, b \in \mathbb{R}$ and consider the closed-barrier exit time $\tau := \tau_{a, b}^{\mathrm{cl}} \in \mathcal{T}_{[0, 1]}$. By Phase 2 Lemma P2.9(1) (martingale cancellation under right-rounding $\tau^{(n)} := \lceil n\tau \rceil / n \in \mathcal{T}_{\Delta t}$):
$$\big|\mathbb{E}[X_\tau] - \mathbb{E}[X_0]\big| \le \big|\mathbb{E}[X_{\tau^{(n)}}] - \mathbb{E}[X_0]\big| + B_0 \Delta t.$$
Because $X$ has continuous sample paths, it attains its minimum $m_{t_k}$ and maximum $M_{t_k}$ on the compact interval $[0, t_k]$. Hence for every $k \in \{0, \dots, n-1\}$, everywhere on $\Omega$:
$$\big\{\tau^{(n)} > t_k\big\} = \big\{\tau > t_k\big\} = \big\{m_{t_k} > a\big\} \cap \big\{M_{t_k} < b\big\}.$$

Next we approximate $\{m_{t_k} > a\}$ in $\mathcal{Q}_{m_{t_k}}$ and $\{M_{t_k} < b\}$ in $\mathcal{Q}'_{M_{t_k}}$ to $L^1$ error $\le 1/M$ (with zero atom assumptions). For any real random variable $Y$ with CDF $F_Y(y) = \mathbb{P}(Y \le y)$ and quantiles $q_0 := -\infty$, $q_i := \inf\{y : F_Y(y) \ge i/M\}$ ($1 \le i \le M-1$), $q_M := +\infty$: whenever $q_i < q_{i+1}$, right-continuity gives $F_Y(q_i) \ge i/M$ and $F_Y(q_{i+1}^-) = \mathbb{P}(Y < q_{i+1}) \le (i+1)/M$, so $\mathbb{P}(q_i < Y < q_{i+1}) \le 1/M$ (trivially $0$ if $q_i = q_{i+1}$). Also $F_Y(q_1^-) \le 1/M$ and $1 - F_Y(q_{M-1}) \le 1/M$.
- *Approximating $\{m_{t_k} > a\}$*: If $a = q_{k, i}^-$ for some $1 \le i \le M - 1$, pick $A_1 := \{m_{t_k} > q_{k, i}^-\} \in \mathcal{Q}_{m_{t_k}}$ (error $0$). If $a < q_{k, 1}^-$, pick $A_1 := \Omega$ (symmetric difference $\{m_{t_k} \le a\} \subseteq \{m_{t_k} < q_{k, 1}^-\}$, prob $\le 1/M$). If $q_{k, i}^- < a < q_{k, i+1}^-$ ($1 \le i \le M - 2$), pick $A_1 := \{m_{t_k} > q_{k, i}^-\}$ (difference $\{q_{k, i}^- < m_{t_k} \le a\} \subseteq \{q_{k, i}^- < m_{t_k} < q_{k, i+1}^-\}$, prob $\le 1/M$). If $a > q_{k, M-1}^-$, pick $A_1 := \emptyset$ (difference $\{m_{t_k} > a\} \subseteq \{m_{t_k} > q_{k, M-1}^-\}$, prob $\le 1/M$).
- *Approximating $\{M_{t_k} < b\}$*: If $b = q_{k, i}^+$ ($1 \le i \le M - 1$), pick $A_2 := \{M_{t_k} < q_{k, i}^+\} \in \mathcal{Q}'_{M_{t_k}}$ (error $0$). If $b < q_{k, 1}^+$, pick $A_2 := \emptyset$ (difference $\{M_{t_k} < b\} \subseteq \{M_{t_k} < q_{k, 1}^+\}$, prob $\le 1/M$). If $q_{k, i}^+ < b < q_{k, i+1}^+$ ($1 \le i \le M - 2$), pick $A_2 := \{M_{t_k} < q_{k, i+1}^+\}$ (difference $\{b \le M_{t_k} < q_{k, i+1}^+\} \subseteq \{q_{k, i}^+ < M_{t_k} < q_{k, i+1}^+\}$, prob $\le 1/M$). If $b > q_{k, M-1}^+$, pick $A_2 := \Omega$ (difference $\{M_{t_k} \ge b\} \subseteq \{M_{t_k} > q_{k, M-1}^+\}$, prob $\le 1/M$).

Setting $\hat{A}_k := A_1 \cap A_2 \in \mathcal{C}_k^{\mathrm{bar}}(M)$ yields $\mathbb{P}(\{\tau^{(n)} > t_k\} \triangle \hat{A}_k) \le \frac{2}{M}$. Because both $\{\tau^{(n)} > t_k\}$ and $\hat{A}_k$ are $\mathcal{F}_{t_k}$-measurable and $M_t^c = \int_0^t \sigma_s\,dW_s$ is a true $L^2$-martingale, the diffusion increment cancels completely:
$$\left|\mathbb{E}\big[(\mathbf{1}_{\{\tau^{(n)} > t_k\}} - \mathbf{1}_{\hat{A}_k})(X_{t_{k+1}} - X_{t_k})\big]\right| = \left|\mathbb{E}\!\left[(\mathbf{1}_{\{\tau^{(n)} > t_k\}} - \mathbf{1}_{\hat{A}_k})\int_{t_k}^{t_{k+1}} b_s\,ds\right]\right| \le B_0 \Delta t \cdot \frac{2}{M}.$$
By Phase 1 Theorem 1.1 (telescoping on $\mathbb{T}_n$) and Phase 1 Lemma 2.1(3) ($|\mathbb{E}[\mathbf{1}_{\hat{A}_0}\Delta_0]| \le \varepsilon_0$ and $|\mathbb{E}[\mathbf{1}_{\hat{A}_k}\Delta_k]| \le 2\varepsilon_0$ for $1 \le k < n$):
$$\big|\mathbb{E}[X_{\tau^{(n)}}] - \mathbb{E}[X_0]\big| \le \sum_{k=0}^{n-1} \big|\mathbb{E}[\mathbf{1}_{\hat{A}_k}\Delta_k]\big| + \sum_{k=0}^{n-1} \frac{2 B_0 \Delta t}{M} \le (2n - 1)\varepsilon_0 + \frac{2 B_0}{M}.$$
Adding $B_0 \Delta t$ establishes the bound for all closed-barrier exit times $\tau_{a, b}^{\mathrm{cl}}$.

Finally, for any open-barrier exit time $\tau_{a, b}^{\mathrm{op}}$, as $\delta \downarrow 0$ we have $\tau_{a - \delta, b + \delta}^{\mathrm{cl}} \downarrow \tau_{a, b}^{\mathrm{op}}$ pointwise everywhere on $\Omega$ (indeed $\tau_{a - \delta, b + \delta}^{\mathrm{cl}} \ge \tau_{a, b}^{\mathrm{op}}$ always, and for any $t > \tau_{a, b}^{\mathrm{op}}$ there exists $s < t$ with $X_s < a$ or $X_s > b$, hence $\tau_{a - \delta, b + \delta}^{\mathrm{cl}} \le s < t$ for small $\delta$). By continuity of $X$, $X_{\tau_{a - \delta, b + \delta}^{\mathrm{cl}}} \to X_{\tau_{a, b}^{\mathrm{op}}}$ pointwise, and by Doob's $L^2$ maximal inequality $\sup_{t \in [0, 1]} |X_t| \le |X_0| + B_0 + \sup_{t \in [0, 1]} |M_t^c| \in L^1(\mathbb{P})$ (since $\mathbb{E}[\sup_t |M_t^c|] \le 2\sqrt{Q} < \infty$). By the Dominated Convergence Theorem,
$$\big|\mathbb{E}[X_{\tau_{a, b}^{\mathrm{op}}}] - \mathbb{E}[X_0]\big| = \lim_{\delta \downarrow 0} \big|\mathbb{E}[X_{\tau_{a - \delta, b + \delta}^{\mathrm{cl}}}] - \mathbb{E}[X_0]\big| \le (2n - 1)\varepsilon_0 + \frac{2 B_0}{M} + B_0 \Delta t. \quad \square$$

### 3.2 Continuous-Time Path-Dependent $d$-Dimensional Feature Checklist

**Theorem P3.5 (Continuous-Time Path-Dependent Feature / Running-Statistic Checklist)** `[Python]`  
Let $X_t = X_0 + \int_0^t b_s\,ds + \int_0^t \sigma_s\,dW_s$ ($t \in [0, 1]$) be a continuous Itô semimartingale with $|b_s| \le B_0$ a.s. and $\mathbb{E}[\int_0^1 \sigma_s^2\,ds] < \infty$, and let $Z = (Z_t)_{t \in [0, 1]}$ be an $(\mathcal{F}_t)$-adapted continuous $d$-dimensional feature process taking values in $[0, 1]^d$. Suppose:
1. *(Feature drift approximation)* There exists $\bar{b} : [0, 1] \times [0, 1]^d \to [-B_0, B_0]$ satisfying $|\bar{b}(t, z) - \bar{b}(t, z')| \le L_z \|z - z'\|_\infty$ and $|\bar{b}(t, z) - \bar{b}(s, z)| \le L_t |t - s|^\alpha$ ($\alpha \in (0, 1]$), with residual $\delta_{\mathrm{feat}} := \mathbb{E}\!\left[\int_0^1 |b_s - \bar{b}(s, Z_s)|\,ds\right]$.
2. *(Feature regularity)* $\mathbb{E}[\|Z_t - Z_s\|_\infty] \le C_Z (t - s)^\beta$ for all $0 \le s \le t \le 1$ (with $C_Z \ge 0$, $\beta \in (0, 1]$).

For integers $n \ge 1$ ($\Delta t = 1/n$) and $M \ge 2$, partition $[0, 1]^d$ into $M^d$ uniform hypercube cells $\{C_{\mathbf{j}}\}_{\mathbf{j} \in \{1, \dots, M\}^d}$ of $\ell_\infty$-diameter $1/M$, and let $\mathcal{K}_{\mathrm{feat}}(n, M)$ be the one-step probe checklist on $\mathbb{T}_n$ and $\mathcal{P}_k := \{\{Z_{t_k} \in C_{\mathbf{j}}\}\}_{\mathbf{j}}$, of size $|\mathcal{K}_{\mathrm{feat}}(n, M)| \le n(M^d + 1)$. Define
$$\tilde{\delta}_{\mathrm{feat}}(n) := \delta_{\mathrm{feat}} + \frac{L_t}{\alpha + 1}(\Delta t)^\alpha + \frac{L_z C_Z}{\beta + 1}(\Delta t)^\beta.$$
If $X$ is $(\mathcal{K}_{\mathrm{feat}}(n, M), \varepsilon_0)$-MPP, then:
$$D_{1, [0, 1]}(X) := \mathbb{E}\!\left[\int_0^1 |b_s|\,ds\right] \le n M^d \varepsilon_0 + \frac{L_z}{2 M} + 2\tilde{\delta}_{\mathrm{feat}}(n),$$
and for **every** continuous-time stopping time $\tau \in \mathcal{T}_{[0, 1]}$ (arbitrary path-dependent stopping times, with no Markov assumption on $X$ or $Z$!):
$$\Gamma_{[0, 1]}(X) \le \frac{n M^d + 1}{2}\,\varepsilon_0 + \frac{L_z}{2 M} + 2\tilde{\delta}_{\mathrm{feat}}(n) + B_0 \Delta t.$$
In particular, when $\delta_{\mathrm{feat}} = 0$, $\alpha = 1$, and $\beta = 1/2$, choosing $M := \max(2, \lceil 2 L_z / \varepsilon \rceil)$, $n := \left\lceil \max\!\left(1,\; \frac{256 L_z^2 C_Z^2}{9\varepsilon^2},\; \frac{4(L_t + B_0)}{\varepsilon}\right) \right\rceil$, and $\varepsilon_0 := \frac{\varepsilon}{2(n M^d + 1)}$ gives a polynomial-size checklist (for fixed feature dimension $d$) of size
$$|\mathcal{K}_{\mathrm{feat}}(n, M)| \le n(M^d + 1) = O\!\left(\left(\frac{L_z}{\varepsilon} + 1\right)^d \!\left(\frac{L_z^2 C_Z^2}{\varepsilon^2} + \frac{L_t + B_0}{\varepsilon} + 1\right)\right)$$
certifying that $X$ is $(\mathcal{T}_{[0, 1]}, \varepsilon)$-MPP.

*Proof.* Set $\mu_k := \mathbb{E}[X_{t_{k+1}} - X_{t_k} \mid \mathcal{F}_{t_k}] = \mathbb{E}[\int_{t_k}^{t_{k+1}} b_s\,ds \mid \mathcal{F}_{t_k}]$ and $\bar{g}_k(z) := \Delta t \cdot \bar{b}(t_k, z)$. First bound the frozen-feature grid residual:
$$\tilde{\Delta} := \sum_{k=0}^{n-1} \mathbb{E}\!\left[\int_{t_k}^{t_{k+1}} |b_s - \bar{b}(t_k, Z_{t_k})|\,ds\right] \le \delta_{\mathrm{feat}} + \sum_{k=0}^{n-1} \int_{t_k}^{t_{k+1}} \Big(L_t(s - t_k)^\alpha + L_z C_Z (s - t_k)^\beta\Big)\,ds = \tilde{\delta}_{\mathrm{feat}}(n),$$
and by Jensen's inequality $\delta_{\mathrm{M}} := \sum_{k=0}^{n-1} \mathbb{E}[|\mu_k - \bar{g}_k(Z_{t_k})|] \le \tilde{\Delta} \le \tilde{\delta}_{\mathrm{feat}}(n)$.

On each cell $C_{\mathbf{j}}$ with $p_{k, \mathbf{j}} := \mathbb{P}(Z_{t_k} \in C_{\mathbf{j}}) > 0$, define $\bar{\mu}_{k, \mathbf{j}} := \mathbb{E}[\bar{g}_k(Z_{t_k}) \mid Z_{t_k} \in C_{\mathbf{j}}]$. Since $\bar{g}_k$ is $(\Delta t \cdot L_z)$-Lipschitz in $\|\cdot\|_\infty$ and $\mathrm{diam}_\infty(C_{\mathbf{j}}) \le 1/M$, $\bar{g}_k(Z_{t_k})$ conditioned on $\{Z_{t_k} \in C_{\mathbf{j}}\}$ lies in an interval of length $\le \Delta t \cdot L_z / M$. By Popoviciu's inequality, $\mathbb{E}[|\bar{g}_k(Z_{t_k}) - \bar{\mu}_{k, \mathbf{j}}| \mid Z_{t_k} \in C_{\mathbf{j}}] \le \frac{\Delta t \cdot L_z}{2 M}$; weighting by $p_{k, \mathbf{j}}$ and summing over $\mathbf{j}$ and $k = 0, \dots, n-1$ gives $\frac{L_z}{2 M}$.

Set $d_{k, \mathbf{j}} := \mathbb{E}[\mathbf{1}_{\{Z_{t_k} \in C_{\mathbf{j}}\}} \Delta_k]$ and $e_{k, \mathbf{j}} := p_{k, \mathbf{j}}\bar{\mu}_{k, \mathbf{j}} - d_{k, \mathbf{j}} = \mathbb{E}[\mathbf{1}_{\{Z_{t_k} \in C_{\mathbf{j}}\}}(\bar{g}_k(Z_{t_k}) - \mu_k)]$, so $\sum_{k, \mathbf{j}} |e_{k, \mathbf{j}}| \le \delta_{\mathrm{M}}$. Since $|\mathcal{P}_k| = M^d \ge 2$, Phase 1 Theorem 2.3(1) gives $\sum_{k, \mathbf{j}} |d_{k, \mathbf{j}}| \le n M^d \varepsilon_0$, whence
$$D_{1, [0, 1]}(X) \le \tilde{\Delta} + \sum_{k=0}^{n-1} \mathbb{E}[|\bar{g}_k(Z_{t_k})|] \le \tilde{\Delta} + \frac{L_z}{2 M} + \sum_{k, \mathbf{j}} (|d_{k, \mathbf{j}}| + |e_{k, \mathbf{j}}|) \le n M^d \varepsilon_0 + \frac{L_z}{2 M} + 2\tilde{\delta}_{\mathrm{feat}}(n).$$
For any grid stopping time $T \in \mathcal{T}_{\Delta t}$, expanding $\mathbb{E}[\mathbf{1}_{\{T > t_k\}} \mu_k]$ identically to Phase 1 Theorem 2.5 and applying the telescoping bound of Phase 1 Theorem 2.3(2) yields
$$\big|\mathbb{E}[X_T] - \mathbb{E}[X_0]\big| \le \frac{n M^d + 1}{2}\,\varepsilon_0 + \frac{L_z}{2 M} + 2\delta_{\mathrm{M}} \le \frac{n M^d + 1}{2}\,\varepsilon_0 + \frac{L_z}{2 M} + 2\tilde{\delta}_{\mathrm{feat}}(n).$$
Adding Lemma P2.9(1) ($\Gamma_{[0, 1]}(X) \le \Gamma_{\Delta t}(X) + B_0 \Delta t$) proves the bound on $\Gamma_{[0, 1]}(X)$. For $\delta_{\mathrm{feat}} = 0, \alpha = 1, \beta = 1/2$, substituting the stated $(M, n, \varepsilon_0)$ bounds each of the four terms $\frac{nM^d+1}{2}\varepsilon_0$, $\frac{L_z}{2M}$, $\frac{4}{3} L_z C_Z \sqrt{\Delta t}$, and $(L_t + B_0)\Delta t$ by $\frac{\varepsilon}{4}$, summing to $\varepsilon$. $\square$

**Corollary P3.6 (Explicit Regularity for Running Price, Extrema, and Time-Integral Features)**  
Let $X_t = X_0 + \int_0^t b_s\,ds + \int_0^t \sigma_s\,dW_s$ take values in $[0, 1]$ with $|b_s| \le B_0$ and $|\sigma_s| \le \Sigma$ a.s. Consider the $4$-dimensional path-dependent feature vector
$$Z_t := \left(X_t,\; m_t,\; M_t,\; \int_0^t X_r\,dr\right) \in [0, 1]^4.$$
Then $Z$ satisfies hypothesis (2) of Theorem P3.5 with $\beta = 1/2$ and $C_Z = \max(1, B_0) + 2\Sigma$ (with no dimensional factor $d = 4$!). Consequently, any non-Markov diffusion whose drift is a Lipschitz function of $(t, X_t, m_t, M_t, \int_0^t X_r\,dr)$ is certified across ALL continuous-time stopping times by a polynomial-size checklist of size $O\!\left((\frac{L_z}{\varepsilon} + 1)^4(\frac{L_z^2(\max(1, B_0) + 2\Sigma)^2}{\varepsilon^2} + \frac{L_t + B_0}{\varepsilon} + 1)\right)$.

*Proof.* Fix $0 \le s \le t \le 1$. Pointwise on $\Omega$: $|X_t - X_s| \le \sup_{r \in [s, t]} |X_r - X_s|$; $0 \le M_t - M_s = \max(M_s, \sup_{r \in [s, t]} X_r) - M_s \le \sup_{r \in [s, t]} (X_r - X_s) \le \sup_{r \in [s, t]} |X_r - X_s|$; symmetrically $0 \le m_s - m_t \le \sup_{r \in [s, t]} |X_r - X_s|$; and $|\int_s^t X_r\,dr| \le t - s$. Letting $N_r := \int_s^r \sigma_u\,dW_u$ ($r \in [s, t]$), we have $\sup_{r \in [s, t]} |X_r - X_s| \le B_0(t - s) + \sup_{r \in [s, t]} |N_r|$, hence
$$\|Z_t - Z_s\|_\infty \le \max(1, B_0)(t - s) + \sup_{r \in [s, t]} |N_r|.$$
By Cauchy–Schwarz, Doob's $L^2$ maximal inequality, and Itô's isometry:
$$\mathbb{E}\!\left[\sup_{r \in [s, t]} |N_r|\right] \le \sqrt{\mathbb{E}\!\left[\sup_{r \in [s, t]} N_r^2\right]} \le 2\sqrt{\mathbb{E}[N_t^2]} = 2\sqrt{\mathbb{E}\!\left[\int_s^t \sigma_u^2\,du\right]} \le 2\Sigma\sqrt{t - s}.$$
Since $t - s \le \sqrt{t - s}$ on $[0, 1]$, $\mathbb{E}[\|Z_t - Z_s\|_\infty] \le (\max(1, B_0) + 2\Sigma)\sqrt{t - s}$. $\square$

---

## 4. Summary Map for Lean 4 Formalization and Python Verification

| Result | Exact Statement / Constant | Lean 4 Target | Python Lab Target |
| :--- | :--- | :---: | :---: |
| **Alg P3.1 & Thm P3.1** | Quota-Subsampled Empirical-Model Snell DP: $N = O\!\left(\frac{n M R^2 \ln(nM/\delta)}{\varepsilon^2} + \frac{n^2 M R \ln(nM/\delta)}{\varepsilon}\right)$ (zero $M^2$!) | — | Yes (large-$M$ empirical scaling vs Alg P2.1 & Alg 1) |
| **Lemma P3.2a** | Elementary MWU regret bound: $\frac{1}{K}\sum_k \mathbb{E}_{p^{(k)}}[\ell_k] \le \frac{1}{K}\sum_k \ell_k(a^*) + \eta M_{\mathrm{loss}}^2 + \frac{\ln|\mathcal{A}|}{\eta K}$ | Yes (`Phase3Duality.lean`) | Yes (exact numerical check) |
| **Theorem P3.2** | Constructive $(\mathcal{F}, \mathcal{H})$ Superhedging / Pseudo-Martingale Dichotomy ($K = \lceil 16 M_{\mathrm{loss}}^2 \ln|\mathcal{X}| / \varepsilon^2 \rceil$, floor $> -2$, profit $> \varepsilon/2$, exact soundness converse) | Yes (`Phase3Duality.lean`) | Yes (constructive MWU boosting demo on finite path space) |
| **Theorem P3.3** | Constructive Finite-$\mathcal{F}$ Sparse-Martingale Dichotomy ($K = \lceil 256\ln(2|\mathcal{F}|)/\varepsilon^2\rceil$, $K$-sparse exact martingale mixture $\bar{\nu} \in \mathcal{P}_{\mathrm{mart}}(\mathcal{X})$) | Yes (`Phase3Duality.lean`) | Yes (sparse martingale mixture construction demo) |
| **Theorem P3.4** | Continuous-time non-Markov two-sided barrier checklist: size $\le n((M+1)^2+1) = O(B_0^3/\varepsilon^3 + 1)$ (diffusion-free!), certifies all $\tau_{a,b}^{\mathrm{cl}}, \tau_{a,b}^{\mathrm{op}}$ | — | Yes (non-Markov barrier Euler–Maruyama simulation) |
| **Theorem P3.5 & Cor P3.6** | Continuous-time $d$-dimensional path-dependent feature checklist + explicit Doob-$L^2$ regularity for $(X_t, m_t, M_t, \int_0^t X_r\,dr)$ | — | Yes (path-dependent running-max drift simulation) |
