# Phase 2 Positive Theory: Resolutions of Open Problems OP1, OP2, and OP4

This note resolves three of the four open problems posed in Section 10 of our paper (OP1, OP2, and OP4), while preserving Phase 1 (`notes/positive_theory.md`) unchanged. Every theorem below is proved in full with exact constants and explicit hypotheses; Section 4 summarizes the Lean 4 formalization and Python verification targets.

We retain the standing notation of Phase 1: $(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t=0}^n, \mathbb{P})$ is a discrete-time filtered probability space with finite horizon $n \ge 1$, $X = (X_t)_{t=0}^n$ is an $(\mathcal{F}_t)$-adapted process bounded in $[a, b]$ with range $R := b - a > 0$, $\mathcal{T}_n$ is the set of $(\mathcal{F}_t)$-stopping times in $\{0, \dots, n\}$, $\mathcal{M}_n$ is the set of integrable $(\mathcal{F}_t)$-martingales, and $\Gamma^\pm(X), \Gamma(X), \mathrm{Osc}(X)$ are the one-sided, two-sided, and oscillation Snell gaps.

---

## 1. Resolution of OP1: Minimax-Optimal Sample Complexity of Black-Box Fitted Snell DP

Phase 1 Algorithm 1 (Sample-Split Fitted Two-Sided Snell DP) required $N = O\!\left(\frac{n^3 M R^2 \ln(nM/\delta)}{\varepsilon^2}\right)$ trajectories on an $M$-state horizon-$n$ Markov process. We eliminate **two full factors of $n$** from the leading $\varepsilon^{-2}$ term—reducing it from $O(n^3 M R^2 / \varepsilon^2)$ all the way to $\widetilde{O}(n M R^2 / \varepsilon^2)$ in polynomial time $O(n M^2 + n N)$—by combining:
1. A sharp, horizon-independent total conditional variance bound for bounded supermartingales (Lemma P2.1);
2. Non-splitting empirical-model Snell DP (Algorithm P2.1) with a reference-value decomposition $\hat{U}_{t+1} = U_{t+1} + (\hat{U}_{t+1} - U_{t+1})$ separating the deterministic first-order Bernstein error from a second-order $O(1/N)$ burn-in term (Theorem P2.2).

This matches the unconstrained-compute information-theoretic ERM sample complexity $O(n M R^2 / \varepsilon^2)$ (Proposition P2.3) up to logarithmic factors and a lower-order $O(\varepsilon^{-1})$ burn-in.

### 1.1 Sharp Total Conditional Variance Bound for Bounded Supermartingales

**Lemma P2.1 (Bounded Supermartingale Total Variance Bound)** `[Lean 4]` `[Python]`  
Let $U = (U_t)_{t=0}^n$ be any $(\mathcal{F}_t)$-supermartingale taking values in $[a, b]$ a.s. ($R := b - a \ge 0$). Then
$$\sum_{t=0}^{n-1} \mathbb{E}\big[\mathrm{Var}(U_{t+1} \mid \mathcal{F}_t)\big] \le R^2,$$
where $\mathrm{Var}(U_{t+1} \mid \mathcal{F}_t) := \mathbb{E}\big[(U_{t+1} - \mathbb{E}[U_{t+1} \mid \mathcal{F}_t])^2 \mid \mathcal{F}_t\big]$. Moreover, the constant $R^2$ is asymptotically sharp as $n \to \infty$.

*Proof.* Set $Y_t := U_t - a \in [0, R]$ a.s., which is a nonnegative $(\mathcal{F}_t)$-supermartingale with $\mathrm{Var}(Y_{t+1} \mid \mathcal{F}_t) = \mathrm{Var}(U_{t+1} \mid \mathcal{F}_t)$. For each $t \in \{0, \dots, n-1\}$, write $m_t := \mathbb{E}[Y_{t+1} \mid \mathcal{F}_t]$. By the supermartingale property and boundedness, $0 \le m_t \le Y_t \le R$ a.s., so $Y_t - m_t \ge 0$ and $Y_t + m_t \le 2R$. Hence
$$\begin{aligned}
\mathrm{Var}(Y_{t+1} \mid \mathcal{F}_t) &= \mathbb{E}[Y_{t+1}^2 \mid \mathcal{F}_t] - m_t^2 \\
&= \big(\mathbb{E}[Y_{t+1}^2 \mid \mathcal{F}_t] - Y_t^2\big) + (Y_t + m_t)(Y_t - m_t) \\
&\le \big(\mathbb{E}[Y_{t+1}^2 \mid \mathcal{F}_t] - Y_t^2\big) + 2R\big(Y_t - \mathbb{E}[Y_{t+1} \mid \mathcal{F}_t]\big).
\end{aligned}$$
Taking expectations and summing over $t = 0, \dots, n-1$ telescopes both sums:
$$\sum_{t=0}^{n-1} \mathbb{E}\big[\mathrm{Var}(U_{t+1} \mid \mathcal{F}_t)\big] \le \mathbb{E}[Y_n^2 - Y_0^2] + 2R\,\mathbb{E}[Y_0 - Y_n] = \mathbb{E}\big[g(Y_0) - g(Y_n)\big],$$
where $g(y) := 2Ry - y^2 = R^2 - (R - y)^2$. Since $g(y) \in [0, R^2]$ for all $y \in [0, R]$, we have $g(Y_0) - g(Y_n) \le R^2 - 0 = R^2$ a.s., proving the bound.

*Asymptotic sharpness*: Fix $p \in (0, 1)$, set $Y_0 := R$, and let $(Y_t)$ absorb at $0$ with probability $p$ and stay at $R$ with probability $1 - p$ at each step while at $R$. Then $Y$ is a $[0, R]$-valued supermartingale with
$$\sum_{t=0}^{n-1} \mathbb{E}\big[\mathrm{Var}(Y_{t+1} \mid \mathcal{F}_t)\big] = \sum_{t=0}^{n-1} (1 - p)^t \cdot R^2 p(1 - p) = R^2(1 - p)\big(1 - (1 - p)^n\big).$$
Choosing $p = n^{-1/2}$ gives $\ge R^2(1 - n^{-1/2})(1 - e^{-\sqrt{n}}) \to R^2$ as $n \to \infty$ (since $(1 - n^{-1/2})^n \le e^{-\sqrt{n}}$). $\square$

### 1.2 Non-Splitting Empirical-Model Two-Sided Snell DP

Consider a finite-state Markov process $(S_t)_{t=0}^n$ on finite state spaces $\mathcal{X}_t$ ($|\mathcal{X}_t| \le M$, $M \ge 1$) with payoffs $X_t = f_t(S_t) \in [a, b]$ ($R = b - a$).

**Algorithm P2.1 (Non-Splitting Empirical-Model Two-Sided Snell DP)**  
Input: $N = N_{\mathrm{model}} + m_{\mathrm{val}}$ i.i.d. trajectories $(S_0^{(i)}, X_0^{(i)}, \dots, S_n^{(i)}, X_n^{(i)})_{i=1}^N$, split into a single model-estimation set $\mathcal{D}_{\mathrm{model}}$ (size $N_{\mathrm{model}}$) and a validation set $\mathcal{D}_{\mathrm{val}}$ (size $m_{\mathrm{val}}$).
1. **Empirical Markov model** (using ALL $N_{\mathrm{model}}$ trajectories in $\mathcal{D}_{\mathrm{model}}$, with NO per-step splitting and NO upper/lower splitting):
   For each $t \in \{0, \dots, n\}$ and $s \in \mathcal{X}_t$, compute $N_t(s) := \sum_{i \in \mathcal{D}_{\mathrm{model}}} \mathbf{1}_{\{S_t^{(i)} = s\}}$, and whenever $N_t(s) > 0$, record $\hat{f}_t(s) := f_t(s)$ from any trajectory visiting $(t, s)$ (or use $f_t(s)$ if known). For $0 \le t < n$ and $N_t(s) > 0$, form the empirical transition kernel
   $$\widehat{P}_t(s' \mid s) := \frac{1}{N_t(s)} \sum_{i \in \mathcal{D}_{\mathrm{model}}} \mathbf{1}_{\{S_t^{(i)} = s,\; S_{t+1}^{(i)} = s'\}}, \qquad s' \in \mathcal{X}_{t+1}.$$
2. **Upper empirical Snell DP**: Initialize $\hat{U}_n(s) := \hat{f}_n(s)$ if $N_n(s) > 0$ else $a$. For $t = n-1, \dots, 0$ and $s \in \mathcal{X}_t$:
   - If $N_t(s) > 0$: set $\hat{Q}_t^+(s) := \sum_{s' \in \mathcal{X}_{t+1}} \widehat{P}_t(s' \mid s)\,\hat{U}_{t+1}(s')$ and $\hat{U}_t(s) := \max(\hat{f}_t(s), \hat{Q}_t^+(s))$.
   - If $N_t(s) = 0$: set $\hat{U}_t(s) := a$ and mark $(t, s)$ as STOP.
   Define the greedy stopping time $\hat{T}^+ := \inf\big\{t < n : N_t(S_t) = 0 \text{ or } \hat{f}_t(S_t) \ge \hat{Q}_t^+(S_t)\big\} \wedge n$.
3. **Lower empirical Snell DP**: Run Step 2 on $-X$ (using the **same** $\widehat{P}_t$ and $\mathcal{D}_{\mathrm{model}}$) to obtain $\hat{T}^-$.
4. **Validation selection**: Using $\mathcal{D}_{\mathrm{val}}$, compute $\hat{v}^+ := \frac{1}{m_{\mathrm{val}}} \sum_{i \in \mathcal{D}_{\mathrm{val}}} (X_{\hat{T}^+}^{(i)} - X_0^{(i)})$ and $\hat{v}^- := \frac{1}{m_{\mathrm{val}}} \sum_{i \in \mathcal{D}_{\mathrm{val}}} (X_0^{(i)} - X_{\hat{T}^-}^{(i)})$. Output $\hat{T}^* := \hat{T}^+$ if $\hat{v}^+ \ge \hat{v}^-$ else $\hat{T}^-$.

**Theorem P2.2 (Minimax-Optimal Leading Sample Complexity of Non-Splitting Fitted Snell DP)** `[Python]`  
Let $(S_t, X_t)_{t=0}^n$ be a finite-state Markov process with $|\mathcal{X}_t| \le M$ ($M \ge 1$) and $X_t = f_t(S_t) \in [a, b]$ ($R = b - a > 0$). For any $\varepsilon \in (0, R]$ and $\delta \in (0, 1)$, set $L := \ln\!\big(\frac{12(n+1) M^2}{\delta}\big)$ and run Algorithm P2.1 with
$$N_{\mathrm{model}} := \left\lceil \max\!\left(\frac{2704\, n M R^2 L}{\varepsilon^2},\; \frac{520\, n^2 M^2 R L}{\varepsilon}\right) \right\rceil, \qquad m_{\mathrm{val}} := \left\lceil \frac{32 R^2 \ln(12/\delta)}{\varepsilon^2} \right\rceil.$$
Then Algorithm P2.1 uses
$$N = N_{\mathrm{model}} + m_{\mathrm{val}} = O\!\left(\frac{n M R^2 \ln(nM/\delta)}{\varepsilon^2} + \frac{n^2 M^2 R \ln(nM/\delta)}{\varepsilon}\right)$$
trajectories and $O(n N + n M^2)$ time, and with probability at least $1 - \delta$ its output $\hat{T}^*$ satisfies
$$\big|\mathbb{E}[X_{\hat{T}^*}] - \mathbb{E}[X_0]\big| \ge \Gamma(X) - \varepsilon, \qquad \Gamma(X) - \frac{3}{4}\varepsilon \le \max(\hat{v}^+, \hat{v}^-) \le \Gamma(X) + \frac{1}{4}\varepsilon.$$
In particular, in the high-accuracy regime $\varepsilon \le \frac{R}{n M}$, the total sample complexity is $O\!\left(\frac{n M R^2 \ln(nM/\delta)}{\varepsilon^2}\right)$, eliminating two factors of $n$ relative to Phase 1 Algorithm 1.

*Proof.* Write $N_0 := N_{\mathrm{model}}$ and $p_t(s) := \mathbb{P}(S_t = s)$. For each $t \in \{0, \dots, n\}$, partition $\mathcal{X}_t$ into heavy and light states:
$$S_{\mathrm{heavy}, t} := \left\{s \in \mathcal{X}_t : p_t(s) \ge \frac{8 L}{N_0}\right\}, \qquad S_{\mathrm{light}, t} := \mathcal{X}_t \setminus S_{\mathrm{heavy}, t}.$$
Let $U_t$ and $L_t$ be the **true (deterministic)** upper and lower Snell envelopes of $X$, and let $v_t^+(s) := \mathrm{Var}(U_{t+1}(S_{t+1}) \mid S_t = s)$ and $v_t^-(s) := \mathrm{Var}((-L_{t+1})(S_{t+1}) \mid S_t = s)$.

**Step 1 (High-probability concentration event on $\mathcal{D}_{\mathrm{model}}$).** Define the following events:
- For each $0 \le t \le n$ and $s \in S_{\mathrm{heavy}, t}$, let $\mathcal{A}_{t, s} := \{N_t(s) \ge \frac{1}{2} N_0 p_t(s)\}$. Since $N_t(s) \sim \mathrm{Bin}(N_0, p_t(s))$ and $N_0 p_t(s) \ge 8L$, the multiplicative Chernoff bound gives $\mathbb{P}(\mathcal{A}_{t, s}^c) \le \exp(-N_0 p_t(s)/8) \le e^{-L}$. Note that on $\mathcal{A}_{t,s}$, $N_t(s) \ge 4L > 0$, so $\hat{f}_t(s) = f_t(s)$ and $\widehat{P}_t(\cdot \mid s)$ is a valid probability distribution.
- For each $0 \le t < n$ and $s \in \mathcal{X}_t$, conditioned on the indicator vector $(\mathbf{1}_{\{S_t^{(i)} = s\}})_{i \in \mathcal{D}_{\mathrm{model}}}$ with $N_t(s) = k \ge 1$, the next states $\{S_{t+1}^{(i)} : S_t^{(i)} = s\}$ are i.i.d. draws from $P_t(\cdot \mid s)$. Because $U_{t+1}$ is deterministic and $|U_{t+1}(S_{t+1}) - P_t(\cdot \mid s)^\top U_{t+1}| \le R$ with conditional variance $v_t^+(s)$, two-sided Bernstein's inequality yields that the event
  $$\mathcal{B}_{t, s}^+ := \left\{N_t(s) = 0 \;\text{ or }\; \left|\big(\widehat{P}_t(\cdot \mid s) - P_t(\cdot \mid s)\big)^\top U_{t+1}\right| \le \sqrt{\frac{2 v_t^+(s) L}{N_t(s)}} + \frac{2 R L}{3 N_t(s)}\right\}$$
  satisfies $\mathbb{P}((\mathcal{B}_{t, s}^+)^c) \le 2 e^{-L}$. (Indeed, for $\tau = \sqrt{\frac{2vL}{k}} + \frac{2RL}{3k}$, $k\tau^2 \ge \frac{2RL}{3}\tau + 2vL$, so $\frac{k\tau^2}{2v + \frac{2}{3}R\tau} \ge L$.) Analogously define $\mathcal{B}_{t, s}^-$ for $-L_{t+1}$ with $\mathbb{P}((\mathcal{B}_{t, s}^-)^c) \le 2 e^{-L}$.
- For each $0 \le t < n$, $s \in \mathcal{X}_t$, and $s' \in \mathcal{X}_{t+1}$, the indicator $\mathbf{1}_{\{S_{t+1} = s'\}}$ has centered range $\le 1$ and variance $\le P_t(s' \mid s)$, so two-sided Bernstein's inequality yields that the event
  $$\mathcal{C}_{t, s, s'} := \left\{N_t(s) = 0 \;\text{ or }\; \big|\widehat{P}_t(s' \mid s) - P_t(s' \mid s)\big| \le \sqrt{\frac{2 P_t(s' \mid s) L}{N_t(s)}} + \frac{2 L}{3 N_t(s)}\right\}$$
  satisfies $\mathbb{P}(\mathcal{C}_{t, s, s'}^c) \le 2 e^{-L}$.

Let $\mathcal{G}_{\mathrm{model}}$ be the intersection of all $\mathcal{A}_{t,s}$, $\mathcal{B}_{t,s}^\pm$, and $\mathcal{C}_{t,s,s'}$. By a union bound and $L = \ln(12(n+1)M^2/\delta)$ (using $M \ge 1$):
$$\mathbb{P}(\mathcal{G}_{\mathrm{model}}^c) \le \big((n+1)M + 4nM + 2nM^2\big)e^{-L} \le 7(n+1)M^2 \cdot \frac{\delta}{12(n+1)M^2} = \frac{7}{12}\delta < \frac{2}{3}\delta.$$

**Step 2 (First-order variance-aware error bound via Lemma P2.1).** Assume $\mathcal{G}_{\mathrm{model}}$ holds. We analyze the upper DP (the lower DP follows identically for $-X$). For each $0 \le t < n$, define the first-order reference error
$$\tau_t := \sum_{s \in S_{\mathrm{heavy}, t}} p_t(s)\,\left|\big(\widehat{P}_t(\cdot \mid s) - P_t(\cdot \mid s)\big)^\top U_{t+1}\right|.$$
On $\mathcal{A}_{t, s} \cap \mathcal{B}_{t, s}^+$, we have $N_t(s) \ge \frac{1}{2} N_0 p_t(s)$, so
$$\tau_t \le \sum_{s \in S_{\mathrm{heavy}, t}} p_t(s)\left(\sqrt{\frac{4 v_t^+(s) L}{N_0 p_t(s)}} + \frac{4 R L}{3 N_0 p_t(s)}\right) \le \sqrt{\frac{4 L}{N_0}} \sum_{s \in \mathcal{X}_t} \sqrt{p_t(s) v_t^+(s)} + \frac{4 M R L}{3 N_0}.$$
Summing over $t = 0, \dots, n-1$, applying Cauchy–Schwarz over all $\le nM$ pairs $(t, s)$, and invoking Lemma P2.1 (since $U_t(S_t) \in [a, b]$ is a supermartingale!):
$$\sum_{t=0}^{n-1} \tau_t \le \sqrt{\frac{4 L}{N_0}} \cdot \sqrt{n M \sum_{t=0}^{n-1} \sum_{s \in \mathcal{X}_t} p_t(s) v_t^+(s)} + \frac{4 n M R L}{3 N_0} \le 2 R \sqrt{\frac{n M L}{N_0}} + \frac{4 n M R L}{3 N_0}. \tag{1}$$

**Step 3 (Second-order error bound via Bernstein + AM–GM).** For $0 \le t \le n$, set $\Delta_t(s) := |\hat{U}_t(s) - U_t(s)| \in [0, R]$ and $\mathcal{E}_t := \mathbb{E}[\Delta_t(S_t)] = \sum_{s \in \mathcal{X}_t} p_t(s)\Delta_t(s)$. For each $0 \le t < n$, define the second-order error
$$\rho_t := \sum_{s \in S_{\mathrm{heavy}, t}} p_t(s)\,\left|\big(\widehat{P}_t(\cdot \mid s) - P_t(\cdot \mid s)\big)^\top (\hat{U}_{t+1} - U_{t+1})\right|.$$
On $\mathcal{A}_{t,s} \cap \bigcap_{s'} \mathcal{C}_{t,s,s'}$ (so $N_t(s) \ge \frac{1}{2} N_0 p_t(s)$):
$$\begin{aligned}
\rho_t &\le \sum_{s \in S_{\mathrm{heavy}, t}} p_t(s) \sum_{s' \in \mathcal{X}_{t+1}} \left(\sqrt{\frac{4 P_t(s' \mid s) L}{N_0 p_t(s)}} + \frac{4 L}{3 N_0 p_t(s)}\right) \Delta_{t+1}(s') \\
&\le \sqrt{\frac{4 L}{N_0}} \sum_{s' \in \mathcal{X}_{t+1}} \Delta_{t+1}(s') \sum_{s \in \mathcal{X}_t} \sqrt{p_t(s) P_t(s' \mid s)} + \frac{4 M^2 R L}{3 N_0}.
\end{aligned}$$
By Cauchy–Schwarz over $s \in \mathcal{X}_t$, $\sum_{s \in \mathcal{X}_t} \sqrt{p_t(s) P_t(s' \mid s)} \le \sqrt{M \sum_s p_t(s) P_t(s' \mid s)} = \sqrt{M p_{t+1}(s')}$. Applying Cauchy–Schwarz over $s' \in \mathcal{X}_{t+1}$ and using $\Delta_{t+1}(s')^2 \le R \Delta_{t+1}(s')$:
$$\sum_{s' \in \mathcal{X}_{t+1}} \sqrt{p_{t+1}(s')}\,\Delta_{t+1}(s') \le \sqrt{M \sum_{s'} p_{t+1}(s') \Delta_{t+1}(s')^2} \le \sqrt{M R\,\mathcal{E}_{t+1}}.$$
Hence, by AM–GM ($2\sqrt{uv} \le u + v$ with $u = \frac{1}{n}\mathcal{E}_{t+1}$ and $v = \frac{n M^2 R L}{N_0}$):
$$\rho_t \le 2 M \sqrt{\frac{R L}{N_0}\,\mathcal{E}_{t+1}} + \frac{4 M^2 R L}{3 N_0} \le \frac{1}{n}\mathcal{E}_{t+1} + \frac{(n + \frac{4}{3}) M^2 R L}{N_0}. \tag{2}$$

**Step 4 (Backward recursion for $\mathcal{E}_t$ and policy-evaluation error $e_t$).**
At $t = n$, $\Delta_n(s) = 0$ on $S_{\mathrm{heavy}, n}$ and $\Delta_n(s) \le R$ on $S_{\mathrm{light}, n}$, so $\mathcal{E}_n \le \frac{8 M R L}{N_0}$. For $0 \le t < n$ and $s \in S_{\mathrm{heavy}, t}$ (where $\hat{f}_t(s) = f_t(s)$), using $|\max(f, a_1) - \max(f, a_2)| \le |a_1 - a_2|$ and the exact decomposition
$$\widehat{P}_t^\top \hat{U}_{t+1} - P_t^\top U_{t+1} = P_t^\top(\hat{U}_{t+1} - U_{t+1}) + (\widehat{P}_t - P_t)^\top U_{t+1} + (\widehat{P}_t - P_t)^\top(\hat{U}_{t+1} - U_{t+1}),$$
we obtain
$$\Delta_t(s) \le P_t(\cdot \mid s)^\top \Delta_{t+1} + \big|(\widehat{P}_t(\cdot \mid s) - P_t(\cdot \mid s))^\top U_{t+1}\big| + \big|(\widehat{P}_t(\cdot \mid s) - P_t(\cdot \mid s))^\top (\hat{U}_{t+1} - U_{t+1})\big|.$$
Multiplying by $p_t(s)$, summing over $s \in S_{\mathrm{heavy}, t}$, bounding $s \in S_{\mathrm{light}, t}$ by $p_t(s) R \le \frac{8 R L}{N_0}$, and substituting (2) gives
$$\mathcal{E}_t \le \left(1 + \frac{1}{n}\right)\mathcal{E}_{t+1} + \tau_t + B_N, \qquad B_N := \frac{\big(n M^2 + \frac{4}{3} M^2 + 8 M\big) R L}{N_0}.$$
Unrolling from $t = n$ to $t$ (using $(1 + 1/n)^r \le e$ for $0 \le r \le n$):
$$\mathcal{E}_t \le e\,\mathcal{E}_n + e \sum_{r=t}^{n-1} \tau_r + e n B_N \le e \left(\sum_{r=0}^{n-1} \tau_r + n B_N + \frac{8 M R L}{N_0}\right) \quad \forall t \in \{0, \dots, n\}. \tag{3}$$

Next, define the true policy value $V_t : \mathcal{X}_t \to [a, b]$ of $\hat{T}^+$ by backward induction: $V_n(s) := f_n(s)$, and for $t < n$, $V_t(s) := f_t(s)$ if $\hat{T}^+$ stops at $(t, s)$ and $V_t(s) := P_t(\cdot \mid s)^\top V_{t+1}$ if $\hat{T}^+$ continues at $(t, s)$ (so $\mathbb{E}[V_0(S_0)] = \mathbb{E}[X_{\hat{T}^+}]$). Set $e_t(s) := |\hat{U}_t(s) - V_t(s)| \in [0, R]$.
- At $t = n$: $e_n(s) = 0$ on $S_{\mathrm{heavy}, n}$, so $\mathbb{E}[e_n(S_n)] \le \frac{8 M R L}{N_0}$.
- For $t < n$ and $s \in S_{\mathrm{heavy}, t}$: if $\hat{T}^+$ stops at $(t, s)$ then $e_t(s) = 0$; if $\hat{T}^+$ continues then $\hat{U}_t(s) = \widehat{P}_t^\top \hat{U}_{t+1}$ and $V_t(s) = P_t^\top V_{t+1}$, so
  $$e_t(s) = \big|(\widehat{P}_t - P_t)^\top U_{t+1} + (\widehat{P}_t - P_t)^\top(\hat{U}_{t+1} - U_{t+1}) + P_t^\top(\hat{U}_{t+1} - V_{t+1})\big|$$
  $$\le \big|(\widehat{P}_t - P_t)^\top U_{t+1}\big| + \big|(\widehat{P}_t - P_t)^\top(\hat{U}_{t+1} - U_{t+1})\big| + P_t(\cdot \mid s)^\top e_{t+1}.$$
  Since all RHS terms are nonnegative, this holds for every $s \in S_{\mathrm{heavy}, t}$. Multiplying by $p_t(s)$, summing over $s$ (bounding $S_{\mathrm{light}, t}$ by $\frac{8 M R L}{N_0}$), and applying (2) yields
  $$\mathbb{E}[e_t(S_t)] \le \mathbb{E}[e_{t+1}(S_{t+1})] + \tau_t + \frac{1}{n}\mathcal{E}_{t+1} + B_N.$$
  Summing over $t = 0, \dots, n-1$ and applying (3) to bound $\frac{1}{n}\sum_{t=0}^{n-1} \mathcal{E}_{t+1} \le \max_{t} \mathcal{E}_t$:
  $$\mathbb{E}[e_0(S_0)] \le \frac{8 M R L}{N_0} + \sum_{t=0}^{n-1} \tau_t + \max_{t} \mathcal{E}_t + n B_N \le (1 + e)\left(\sum_{t=0}^{n-1} \tau_t + n B_N + \frac{8 M R L}{N_0}\right).$$

Combining with (3) at $t = 0$, then plugging in (1) and noting $n^2 M^2 + \frac{4}{3} n M^2 + \frac{28}{3} n M + 8 M \le 20 n^2 M^2$ (for all $n, M \ge 1$) and $1 + 2e < 6.5$:
$$0 \le \Gamma^+(X) - \mathbb{E}[X_{\hat{T}^+} - X_0] \le \mathcal{E}_0 + \mathbb{E}[e_0(S_0)] \le (1 + 2e)\left(\sum_{t=0}^{n-1} \tau_t + n B_N + \frac{8 M R L}{N_0}\right)$$
$$< 13 R \sqrt{\frac{n M L}{N_0}} + \frac{130\, n^2 M^2 R L}{N_0}.$$
By our choice of $N_0 = N_{\mathrm{model}}$, the first term is $\le \frac{\varepsilon}{4}$ (since $52^2 = 2704$) and the second term is $\le \frac{\varepsilon}{4}$ (since $4 \times 130 = 520$), giving $\mathbb{E}[X_{\hat{T}^+} - X_0] \ge \Gamma^+(X) - \frac{\varepsilon}{2}$. Identically on $\mathcal{G}_{\mathrm{model}}$, $\mathbb{E}[X_0 - X_{\hat{T}^-}] \ge \Gamma^-(X) - \frac{\varepsilon}{2}$.

**Step 5 (Validation step).** Identically to Phase 1 Theorem 3.1 Step C, on $\mathcal{D}_{\mathrm{val}}$ (size $m_{\mathrm{val}} = \lceil \frac{32 R^2 \ln(12/\delta)}{\varepsilon^2} \rceil$), both $|\hat{v}^+ - \mathbb{E}[X_{\hat{T}^+} - X_0]| \le \frac{\varepsilon}{4}$ and $|\hat{v}^- - \mathbb{E}[X_0 - X_{\hat{T}^-}]| \le \frac{\varepsilon}{4}$ hold with probability $\ge 1 - \frac{\delta}{3}$. Intersecting with $\mathcal{G}_{\mathrm{model}}$ (total failure probability $< \frac{2}{3}\delta + \frac{1}{3}\delta = \delta$) completes the proof. $\square$

### 1.3 Information-Theoretic ERM Benchmark

**Proposition P2.3 (Information-Theoretic ERM Sample Complexity over $\Pi_{\mathrm{Mark}}$)**  
Let $\Pi_{\mathrm{Mark}}$ be the set of all deterministic Markov stopping rules on $(\mathcal{X}_t)_{t=0}^{n-1}$ ($|\mathcal{X}_t| \le M$, so $|\Pi_{\mathrm{Mark}}| \le 2^{nM}$). Given $N \ge \frac{8 R^2 (n M \ln 2 + \ln(2/\delta))}{\varepsilon^2}$ i.i.d. trajectories of any bounded Markov process $X_t \in [a, b]$, maximizing the empirical payoff $\big|\frac{1}{N}\sum_{i=1}^N (X_T^{(i)} - X_0^{(i)})\big|$ over $T \in \Pi_{\mathrm{Mark}}$ outputs $\hat{T}_{\mathrm{ERM}}$ satisfying $|\mathbb{E}[X_{\hat{T}_{\mathrm{ERM}}} - X_0]| \ge \Gamma(X) - \varepsilon$ with probability $\ge 1 - \delta$.

*Proof.* For each fixed $T \in \Pi_{\mathrm{Mark}}$, $X_T^{(i)} - X_0^{(i)} \in [-R, R]$ has range $2R$, so Hoeffding's inequality and a union bound over all $\le 2^{nM}$ policies give uniform estimation error $\le \varepsilon/2$ with failure probability $\le 2 \cdot 2^{nM}\exp(-N\varepsilon^2/(8R^2)) \le \delta$. $\square$

*(Remark: Direct ERM over $\Pi_{\mathrm{Mark}}$ on empirical trajectories is NP-hard by Phase 1 Theorem 7.4 since the empirical trajectory law is non-Markov! Theorem P2.2 shows that running exact backward Snell DP on the empirical Markov model $\widehat{P}$ achieves the **same** $\widetilde{O}(n M R^2 / \varepsilon^2)$ leading sample complexity in polynomial time $O(n N + n M^2)$.)*

---

## 2. Resolution of OP2: Computational Dense-Martingale Duality

We resolve OP2 in two complementary formulations:
1. **Coupled Linear-Test Dense-Martingale Duality** (Lemma P2.4, Theorem P2.5, and Corollary P2.6): given a process $X$ on $(\Omega, (\mathcal{F}_t)_{t=0}^n, \mathbb{P})$ and a class $\mathcal{W}$ of adapted linear trajectory tests, we give an **exact minimax characterization** and a **constructive, complexity-preserving $O(B^2 L_2^2 / \varepsilon^2)$ projected-boosting algorithm** characterizing when a $B$-bounded true martingale $M \in \mathcal{M}_n(B)$ on the same space is $(\mathcal{W}, \varepsilon)$-indistinguishable from $X$—and prove via an exact counterexample (Example P2.7) why the bound $B$ must blow up in the presence of near-annihilators.
2. **Distributional Dense-Martingale Indistinguishability** (Theorem P2.8): on finite path spaces, we characterize when the law $\mathbb{P}$ of $X$ is $(\mathcal{D}, \varepsilon)$-indistinguishable from *some* martingale law $\mathbb{Q} \in \mathcal{P}_{\mathrm{mart}}(\mathcal{X})$ via exact superhedging duality.

### 2.1 Setup: Adapted Linear Trajectory Tests and Path-Sum Operator

Let $\mathcal{L}_2(\mathcal{F}) := \prod_{t=0}^n L^2(\Omega, \mathcal{F}_t, \mathbb{P})$ be the space of square-integrable adapted processes, equipped with the inner product
$$\langle w, Y \rangle := \mathbb{E}\!\left[\sum_{t=0}^n w_t Y_t\right].$$
Note that $\mathcal{L}_2(\mathcal{F})$ captures all stopping-time payoffs ($w_t = \mathbf{1}_{\{T = t\}}$), stopping differences ($w_t = \mathbf{1}_{\{T = t\}} - \mathbf{1}_{\{t = 0\}}$), stopped bounded functionals ($w_t = g \mathbf{1}_{\{T = t\}}$ with $g \in \mathcal{F}_T$, $|g| \le 1$), and increment probes ($w_t = -h$, $w_{t+1} = +h$ for $h \in \mathcal{F}_t$).

For any $w = (w_0, \dots, w_n) \in \mathcal{L}_2(\mathcal{F})$, define its **path-sum**
$$S(w) := \sum_{t=0}^n w_t \in L^2(\Omega, \mathcal{F}_n, \mathbb{P}).$$
For any $B > 0$, let $\mathcal{M}_n(B) := \big\{M \in \mathcal{M}_n : \max_{0 \le t \le n} \|M_t\|_{L^\infty} \le B\big\}$ be the set of $B$-bounded $(\mathcal{F}_t)$-martingales.

**Lemma P2.4 (Terminal-Value Representation & Support Function of $\mathcal{M}_n(B)$)** `[Lean 4]`  
The map $Z \mapsto (\mathbb{E}[Z \mid \mathcal{F}_t])_{t=0}^n$ is a bijection between $\mathcal{B}_B := \{Z \in L^\infty(\Omega, \mathcal{F}_n, \mathbb{P}) : \|Z\|_{L^\infty} \le B\}$ and $\mathcal{M}_n(B)$. For every $w \in \mathcal{L}_2(\mathcal{F})$ and $M \in \mathcal{M}_n(B)$ with terminal value $Z = M_n \in \mathcal{B}_B$:
$$\langle w, M \rangle = \mathbb{E}\big[S(w)\,Z\big], \qquad \sup_{M \in \mathcal{M}_n(B)} \langle w, M \rangle = B\,\mathbb{E}\big[|S(w)|\big] = B\,\|S(w)\|_{L^1}.$$
In particular, $w$ is orthogonal to $\mathcal{M}_n(B)$—equivalently to $\mathcal{M}_n \cap \mathcal{L}_2(\mathcal{F})$—(a *martingale-annihilating test*, i.e., a predictable trading strategy) if and only if $S(w) = 0$ a.s.

*Proof.* By the martingale property, $M_t = \mathbb{E}[M_n \mid \mathcal{F}_t]$ a.s., and by Jensen's inequality $\|M_t\|_{L^\infty} \le \|M_n\|_{L^\infty}$, so $M \in \mathcal{M}_n(B) \iff M_n \in \mathcal{B}_B$. Since $w_t$ is $\mathcal{F}_t$-measurable, the tower property gives
$$\langle w, M \rangle = \sum_{t=0}^n \mathbb{E}\big[w_t \mathbb{E}[Z \mid \mathcal{F}_t]\big] = \sum_{t=0}^n \mathbb{E}[w_t Z] = \mathbb{E}\big[S(w)\,Z\big].$$
Clearly $\mathbb{E}[S(w)\,Z] \le B\,\mathbb{E}[|S(w)|]$ for all $Z \in \mathcal{B}_B$, with equality attained at $Z^* := B\,\mathrm{sign}(S(w)) \in \mathcal{B}_B$ (taking $\mathrm{sign}(0) := 1$). $\square$

### 2.2 Constructive TTV Boosting and Exact Minimax Dense-Martingale Duality

For any nonempty test class $\mathcal{W} \subseteq \mathcal{L}_2(\mathcal{F})$, let $\pm\mathcal{W} := \{w, -w : w \in \mathcal{W}\}$, let $\mathrm{conv}(\pm\mathcal{W})$ be its convex hull, and let $\mathrm{conv}_K(\pm\mathcal{W}) := \{\frac{1}{K}\sum_{k=0}^{K-1} w^{(k)} : w^{(k)} \in \pm\mathcal{W}\}$ be the set of $K$-sparse uniform averages. Define a **distinguisher oracle** $\mathcal{O}_{\mathrm{dist}}(\mathcal{W}, \varepsilon)$ which, given $M \in \mathcal{M}_n(B)$, returns `PASS` if $\sup_{w \in \mathcal{W}} |\langle w, X - M \rangle| \le \varepsilon$, and otherwise returns $w \in \pm\mathcal{W}$ with $\langle w, X - M \rangle > \varepsilon$.

**Theorem P2.5 (Constructive Complexity-Preserving Dense-Martingale Duality — TTV Martingale Boosting)** `[Lean 4]` `[Python]`  
Let $(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t=0}^n, \mathbb{P})$ be **any** filtered probability space, $X \in \mathcal{L}_2(\mathcal{F})$, and $\mathcal{W} \subseteq \mathcal{L}_2(\mathcal{F})$ be any nonempty test class with $L_2 := \sup_{w \in \mathcal{W}} \|S(w)\|_{L^2} < \infty$ (with $L_2 > 0$; e.g., $L_2 \le 1$ for all stopped bounded tests $w_t = g \mathbf{1}_{\{T = t\}}$ with $|g| \le 1$). Fix $B > 0$ and $\varepsilon > 0$. Initialize $Z^{(0)} := 0 \in \mathcal{B}_B$ and iterate for $k = 0, 1, \dots, K - 1$ with step size $\eta > 0$:
1. Let $M_t^{(k)} := \mathbb{E}[Z^{(k)} \mid \mathcal{F}_t] \in \mathcal{M}_n(B)$ and query $\mathcal{O}_{\mathrm{dist}}(\mathcal{W}, \varepsilon)$ on $M^{(k)}$.
2. If `PASS`, halt and output $M^{(k)}$.
3. Otherwise, given $w^{(k)} \in \pm\mathcal{W}$ with $\langle w^{(k)}, X - M^{(k)} \rangle > \varepsilon$, update
   $$Z^{(k+1)} := \Pi_{[-B, B]}\!\Big(Z^{(k)} + \eta\,S(w^{(k)})\Big), \qquad \text{where } \Pi_{[-B, B]}(z) := \max(-B, \min(B, z)).$$

For any $\delta_0 \in (0, \varepsilon)$, setting $\eta := \frac{\delta_0}{L_2^2}$ and $K := \left\lceil \frac{B^2 L_2^2}{\delta_0^2} \right\rceil$ guarantees that **at least one** of the following holds within $K$ oracle calls:
1. **(Dense $B$-Bounded Martingale of Bounded Complexity)** The algorithm halts at some $k < K$ (within $K$ oracle calls) and outputs $M^{(k)} \in \mathcal{M}_n(B)$ (whose terminal value $Z^{(k)}$ is a $k$-round clipped linear combination of $\{S(w) : w \in \mathcal{W}\}$) satisfying
   $$\sup_{w \in \mathcal{W}} \big|\langle w, X - M^{(k)} \rangle\big| \le \varepsilon;$$
2. **(Low-Complexity Refuting Witness)** The $K$-sparse average $\bar{u} := \frac{1}{K}\sum_{k=0}^{K-1} w^{(k)} \in \mathrm{conv}_K(\pm\mathcal{W})$ satisfies
   $$\langle \bar{u}, X \rangle - B\,\mathbb{E}\!\left[\left|\sum_{t=0}^n \bar{u}_t\right|\right] > \varepsilon - \delta_0.$$
In particular, taking $\delta_0 = \varepsilon/2$ yields $K = \left\lceil \frac{4 B^2 L_2^2}{\varepsilon^2} \right\rceil$ and witness gap $> \varepsilon/2$.

*Proof.* Suppose the algorithm does not halt in $K$ rounds, generating $w^{(0)}, \dots, w^{(K-1)} \in \pm\mathcal{W}$ with $\langle w^{(k)}, X - M^{(k)} \rangle > \varepsilon$ for every $k$. Fix **any** $Z^* \in \mathcal{B}_B$ and let $M^*_t := \mathbb{E}[Z^* \mid \mathcal{F}_t] \in \mathcal{M}_n(B)$. Because $\Pi_{[-B, B]}$ is the Euclidean projection onto $[-B, B]$ and $Z^* \in [-B, B]$ a.s., we have $|Z^{(k+1)} - Z^*| \le |Z^{(k)} + \eta S(w^{(k)}) - Z^*|$ pointwise a.s. Squaring and taking expectations gives
$$\mathbb{E}\big[(Z^{(k+1)} - Z^*)^2\big] \le \mathbb{E}\big[(Z^{(k)} - Z^*)^2\big] + 2\eta\,\mathbb{E}\big[S(w^{(k)})(Z^{(k)} - Z^*)\big] + \eta^2 \mathbb{E}\big[S(w^{(k)})^2\big].$$
Rearranging and using Lemma P2.4 ($\mathbb{E}[S(w^{(k)})(Z^* - Z^{(k)})] = \langle w^{(k)}, M^* - M^{(k)} \rangle$) together with $\mathbb{E}[S(w^{(k)})^2] \le L_2^2$:
$$2\eta\,\langle w^{(k)}, M^* - M^{(k)} \rangle \le \mathbb{E}\big[(Z^{(k)} - Z^*)^2\big] - \mathbb{E}\big[(Z^{(k+1)} - Z^*)^2\big] + \eta^2 L_2^2.$$
Summing over $k = 0, \dots, K-1$, dividing by $2\eta K$, and using $Z^{(0)} = 0$ ($\mathbb{E}[(Z^{(0)} - Z^*)^2] \le B^2$) and $\mathbb{E}[(Z^{(K)} - Z^*)^2] \ge 0$:
$$\frac{1}{K}\sum_{k=0}^{K-1} \langle w^{(k)}, M^* - M^{(k)} \rangle \le \frac{B^2}{2\eta K} + \frac{\eta L_2^2}{2}.$$
Set $\bar{u} := \frac{1}{K}\sum_{k=0}^{K-1} w^{(k)} \in \mathrm{conv}_K(\pm\mathcal{W})$. Since $\langle w^{(k)}, X - M^* \rangle = \langle w^{(k)}, X - M^{(k)} \rangle - \langle w^{(k)}, M^* - M^{(k)} \rangle$ and $\langle w^{(k)}, X - M^{(k)} \rangle > \varepsilon$:
$$\langle \bar{u}, X - M^* \rangle > \varepsilon - \frac{B^2}{2\eta K} - \frac{\eta L_2^2}{2} \ge \varepsilon - \frac{\delta_0}{2} - \frac{\delta_0}{2} = \varepsilon - \delta_0$$
for $\eta = \delta_0 / L_2^2$ and $K \ge B^2 L_2^2 / \delta_0^2$. Taking $Z^* := B\,\mathrm{sign}(S(\bar{u})) \in \mathcal{B}_B$ gives $\langle \bar{u}, M^* \rangle = B\,\mathbb{E}[|S(\bar{u})|]$ by Lemma P2.4, yielding $\langle \bar{u}, X \rangle - B\,\mathbb{E}[|S(\bar{u})|] > \varepsilon - \delta_0$. $\square$

**Corollary P2.6 (Exact Minimax Dense-Martingale Duality — Bounded $B$ and Unconstrained $B = \infty$)** `[Lean 4]` `[Python]`  
Let $X \in \mathcal{L}_2(\mathcal{F})$ and $\mathcal{W} \subseteq \mathcal{L}_2(\mathcal{F})$ be nonempty with $\sup_{w \in \mathcal{W}} \|S(w)\|_{L^2} < \infty$.
1. **(Bounded Martingales — Arbitrary Probability Space, Zero Compactness Needed)** For every $B > 0$:
   $$\Delta_{\mathcal{W}}(X; B) := \inf_{M \in \mathcal{M}_n(B)} \sup_{w \in \mathcal{W}} \big|\langle w, X - M \rangle\big| = \sup_{u \in \mathrm{conv}(\pm\mathcal{W})} \Big(\langle u, X \rangle - B\,\|S(u)\|_{L^1}\Big).$$
   (On a finite probability space, the infimum is attained by compactness of $\mathcal{M}_n(B)$.)
2. **(Unconstrained Martingales $B = \infty$ — Finite Probability Space & Compact $\mathcal{W}$)** If $\Omega$ is finite (with $\mathbb{P}(\omega) > 0$ for all $\omega$) and $\mathcal{W}$ is finite (or compact), then
   $$\Delta_{\mathcal{W}}(X; \infty) := \inf_{M \in \mathcal{M}_n} \sup_{w \in \mathcal{W}} \big|\langle w, X - M \rangle\big| = \max_{\substack{u \in \mathrm{conv}(\pm\mathcal{W}) \\ S(u) = 0}} \langle u, X \rangle.$$
   *(Remark on $d_{\mathrm{opt}}$ vs. $d_{\infty, 1}$: Taking the adapted unit $\ell_1$-ball $\mathcal{W}_{\mathrm{ad}} := \{w \in \mathcal{L}_2(\mathcal{F}) : \sum_{t=0}^n |w_t| \le 1\}$ gives $\sup_{w \in \mathcal{W}_{\mathrm{ad}}} |\langle w, X - M \rangle| = \sup_{\tau \in \mathcal{T}_n} \mathbb{E}[|X_\tau - M_\tau|]$ by layer-cake equivalence (Phase 1 Proposition 1.4), so Corollary P2.6(2) recovers **$d_{\mathrm{opt}}(X, \mathcal{M}_n) = \frac{1}{2}\mathrm{Osc}(X)$** (Phase 1 Theorem 3.4). By contrast, extending Lemma P2.4 to non-adapted $w \in L^2(\Omega, \mathcal{F}_n)^{n+1}$ replaces $S(w)$ by the projected path-sum $\widetilde{S}(w) := \sum_{t=0}^n \mathbb{E}[w_t \mid \mathcal{F}_t]$ (since $\mathbb{E}[w_t M_t] = \mathbb{E}[\mathbb{E}[w_t \mid \mathcal{F}_t] M_n]$), and taking the non-adapted unit $\ell_1$-ball recovers the exact OP3 dual $d_{\infty, 1}(X, \mathcal{M}_n) = \max\{\langle u, X \rangle : u \in L^2(\mathcal{F}_n)^{n+1},\; \sum_{t=0}^n |u_t| \le 1,\; \sum_{t=0}^n \mathbb{E}[u_t \mid \mathcal{F}_t] = 0\}$.)*

*Proof.*
1. *Weak duality ($\ge$)*: For any $M \in \mathcal{M}_n(B)$ and $u = \sum_j \lambda_j s_j w_j \in \mathrm{conv}(\pm\mathcal{W})$ ($\lambda_j \ge 0, \sum \lambda_j = 1, s_j \in \{\pm 1\}, w_j \in \mathcal{W}$), Lemma P2.4 gives $\langle u, M \rangle \le B\|S(u)\|_{L^1}$, so
   $$\langle u, X \rangle - B\|S(u)\|_{L^1} \le \langle u, X - M \rangle = \sum_j \lambda_j s_j \langle w_j, X - M \rangle \le \sup_{w \in \mathcal{W}} |\langle w, X - M \rangle|.$$
   *Strong duality ($\le$)*: Let $\alpha := \Delta_{\mathcal{W}}(X; B)$. Since $0 = \frac{1}{2}w + \frac{1}{2}(-w) \in \mathrm{conv}(\pm\mathcal{W})$, the RHS is $\ge 0$, so the case $\alpha = 0$ is immediate. If $\alpha > 0$, fix any $\varepsilon \in (0, \alpha)$ and $\delta_0 \in (0, \varepsilon)$. (If $L_2 = 0$, then $S(w) = 0$ a.s. for all $w \in \mathcal{W}$, so $\langle w, M \rangle = 0$ for all $M$, giving $\alpha = \sup_{w \in \mathcal{W}} |\langle w, X \rangle| = \mathrm{RHS}$ trivially.) For $L_2 > 0$, by definition of $\alpha > \varepsilon$, case (1) of Theorem P2.5 cannot occur, so case (2) produces $\bar{u} \in \mathrm{conv}(\pm\mathcal{W})$ with $\langle \bar{u}, X \rangle - B\|S(\bar{u})\|_{L^1} > \varepsilon - \delta_0$. Letting $\delta_0 \downarrow 0$ and $\varepsilon \uparrow \alpha$ yields $\mathrm{RHS} \ge \alpha$.
2. On finite $\Omega$ with compact $\mathcal{W}$, $C := \mathrm{conv}(\pm\mathcal{W})$ is compact (by Carathéodory's theorem) and contains $0$. Let $f(B) := \Delta_{\mathcal{W}}(X; B) = \max_{u \in C} (\langle u, X \rangle - B\|S(u)\|_{L^1})$ and $f(\infty) := \max_{u \in C,\, S(u) = 0} \langle u, X \rangle$. Clearly $\Delta_{\mathcal{W}}(X; \infty) = \inf_{B > 0} f(B) = \lim_{B \to \infty} f(B) \ge f(\infty) \ge 0$. For each integer $k \ge 1$, pick $u^{(k)} \in C$ attaining $f(k)$, and pass to a convergent subsequence $u^{(k_j)} \to u^* \in C$. Because $k_j \|S(u^{(k_j)})\|_{L^1} \le \langle u^{(k_j)}, X \rangle \le \max_{u \in C} \langle u, X \rangle < \infty$, we have $\|S(u^{(k_j)})\|_{L^1} \to 0$, so $S(u^*) = 0$. Hence
   $$\lim_{B \to \infty} f(B) = \lim_{j \to \infty} \big(\langle u^{(k_j)}, X \rangle - k_j \|S(u^{(k_j)})\|_{L^1}\big) \le \lim_{j \to \infty} \langle u^{(k_j)}, X \rangle = \langle u^*, X \rangle \le f(\infty). \quad \square$$

### 2.3 Exact Sharpness: Why Boundedness $B$ Must Blow Up Without Near-Annihilator Control

Corollary P2.6 explains the exact tradeoff between the martingale bound $B$ and **near-annihilators** $u \in \mathrm{conv}(\pm\mathcal{W})$ with small $\|S(u)\|_{L^1}$: even when $X$ is $[0, 1]$-bounded and satisfies $\Delta_{\mathcal{W}}(X; \infty) = 0$ (zero error on all exact annihilators), $B$ must grow arbitrarily large whenever near-annihilators exist.

**Example P2.7 (Exact $B$-Blowup Counterexample)** `[Python]`  
Let $n = 1$, $\Omega = \{a, b\}$ with $\mathbb{P}(a) = 1 - \eta$ and $\mathbb{P}(b) = \eta$ for $\eta \in (0, 1/2)$, trivial $\mathcal{F}_0$, and full $\mathcal{F}_1$. Define the $[0, 1]$-bounded process $X_0 \equiv 0$, $X_1(a) := 1$, $X_1(b) := 0$. Take the two-test class $\mathcal{W} := \{w^{(1)}, w^{(2)}\}$ where $w^{(1)} := (1, 0)$ (testing $\mathbb{E}[M_0]$) and $w^{(2)} := (0, \mathbf{1}_{\{a\}})$ (testing $\mathbb{E}[\mathbf{1}_{\{a\}} M_1]$). Then:
1. **Unconstrained exact match ($B = \infty$)**: $S(\alpha w^{(1)} + \beta w^{(2)}) = \alpha + \beta \mathbf{1}_{\{a\}} = 0$ iff $\alpha = \beta = 0$, so $\Delta_{\mathcal{W}}(X; \infty) = 0$, attained by $M_0 \equiv 0$, $M_1(a) = 1$, $M_1(b) = -\frac{1-\eta}{\eta}$.
2. **Exact $B$-bounded gap**: For every $B \ge 1$,
   $$\Delta_{\mathcal{W}}(X; B) = \max\!\left(0,\; \frac{1 - \eta - B\eta}{2}\right).$$
   In particular, zero error requires $B \ge \frac{1-\eta}{\eta} \to \infty$ as $\eta \downarrow 0$, while at $B = 1$ (matching the range of $X$) the indistinguishability gap is $\Delta_{\mathcal{W}}(X; 1) = \frac{1 - 2\eta}{2} \to \frac{1}{2}$.

*Proof.* For the lower bound, plug $u := \frac{1}{2}w^{(2)} - \frac{1}{2}w^{(1)} \in \mathrm{conv}(\pm\mathcal{W})$ into Corollary P2.6(1): $S(u) = \frac{1}{2}\mathbf{1}_{\{a\}} - \frac{1}{2} = -\frac{1}{2}\mathbf{1}_{\{b\}}$, so $\|S(u)\|_{L^1} = \frac{\eta}{2}$ and $\langle u, X \rangle = \frac{1 - \eta}{2}$, giving $\Delta_{\mathcal{W}}(X; B) \ge \frac{1 - \eta - B\eta}{2}$ (and trivially $\ge 0$). For the upper bound when $1 \le B < \frac{1-\eta}{\eta}$, choose $M \in \mathcal{M}_1(B)$ with $M_1(b) := -B$ and $M_1(a) := \frac{1 - \eta + B\eta}{2(1 - \eta)}$ (note $0 < M_1(a) \le B$ since $(2 - 3\eta)B \ge 2 - 3\eta > 1 - \eta$ for $B \ge 1, \eta < 1/2$). Then $\langle w^{(1)}, M - X \rangle = \mathbb{E}[M_1] = \frac{1 - \eta - B\eta}{2}$ and $\langle w^{(2)}, X - M \rangle = (1 - \eta)(1 - M_1(a)) = \frac{1 - \eta - B\eta}{2}$, matching the lower bound identically. $\square$

### 2.4 Distributional Dense-Martingale Indistinguishability via Superhedging

In cryptographic settings such as Phase 1 Theorem 7.3 (the PRG process $X^{(\lambda)}$), $X$ is indistinguishable from a bounded martingale $\widetilde{X}^{(\lambda)}$ in *distribution* (on an uncoupled martingale measure $\mathbb{Q}$), rather than on the same sample space $\Omega$. We establish the exact minimax duality for distributional martingale indistinguishability on finite path spaces.

**Theorem P2.8 (Distributional Dense-Martingale Indistinguishability & Superhedging Duality)** `[Python]`  
Let $G \subset [-B, B]$ be a finite nonempty state grid, $\mathcal{X} := G^{n+1}$ be the path space, $\mathbb{P}$ be the law of $X = (X_0, \dots, X_n)$ on $\mathcal{X}$, and $\mathcal{P}_{\mathrm{mart}}(\mathcal{X})$ be the set of all probability measures $\mathbb{Q}$ on $\mathcal{X}$ under which the coordinate process $(Y_0, \dots, Y_n)$ is a martingale ($\mathbb{E}_{\mathbb{Q}}[Y_{t+1} - Y_t \mid Y_0, \dots, Y_t] = 0$). Let $\mathcal{D} \subseteq [-1, 1]^{\mathcal{X}}$ be any nonempty class of trajectory distinguishers. Then:
$$\inf_{\mathbb{Q} \in \mathcal{P}_{\mathrm{mart}}(\mathcal{X})} \sup_{D \in \mathcal{D}} \big|\mathbb{E}_{\mathbb{P}}[D(X)] - \mathbb{E}_{\mathbb{Q}}[D(Y)]\big| = \sup_{f \in \mathrm{conv}(\pm\mathcal{D})} \Big(\mathbb{E}_{\mathbb{P}}[f(X)] - \pi_{\mathrm{sup}}(f)\Big),$$
where $\pi_{\mathrm{sup}}(f)$ is the exact discrete **superhedging price** of $f$:
$$\pi_{\mathrm{sup}}(f) := \inf\left\{c \in \mathbb{R} : \exists\, H_t : G^{t+1} \to \mathbb{R} \;\text{ s.t. }\; c + \sum_{t=0}^{n-1} H_t(y_{\le t})(y_{t+1} - y_t) \ge f(y) \;\;\forall y \in \mathcal{X}\right\}.$$
Consequently, if $\mathbb{P}$ has $\mathcal{D}$-indistinguishability distance $> \varepsilon$ from every martingale law on $\mathcal{X}$, then there exists a **limited-liability** predictable trading strategy $H = (H_0, \dots, H_{n-1})$ on $\mathcal{X}$ satisfying $\sum_{t=0}^{n-1} H_t(y_{\le t})(y_{t+1} - y_t) \ge -2$ for every $y \in \mathcal{X}$ while earning strictly positive expected profit
$$\mathbb{E}_{\mathbb{P}}\!\left[\sum_{t=0}^{n-1} H_t(X_{\le t})(X_{t+1} - X_t)\right] > \varepsilon.$$

*Proof.* First observe that $\mathcal{P}_{\mathrm{mart}}(\mathcal{X}) \subset \Delta(\mathcal{X})$ is nonempty (any point mass on a constant path $(g, \dots, g)$ is a martingale), closed, and bounded (hence compact convex), and $\mathrm{conv}(\pm\mathcal{D})$ is convex. By Sion's Minimax Theorem applied to the bilinear continuous map $(\mathbb{Q}, f) \mapsto \mathbb{E}_{\mathbb{P}}[f(X)] - \mathbb{E}_{\mathbb{Q}}[f(Y)]$:
$$\inf_{\mathbb{Q} \in \mathcal{P}_{\mathrm{mart}}(\mathcal{X})} \sup_{f \in \mathrm{conv}(\pm\mathcal{D})} \big(\mathbb{E}_{\mathbb{P}}[f(X)] - \mathbb{E}_{\mathbb{Q}}[f(Y)]\big) = \sup_{f \in \mathrm{conv}(\pm\mathcal{D})} \Big(\mathbb{E}_{\mathbb{P}}[f(X)] - \max_{\mathbb{Q} \in \mathcal{P}_{\mathrm{mart}}(\mathcal{X})} \mathbb{E}_{\mathbb{Q}}[f(Y)]\Big).$$
Next, for any fixed $f : \mathcal{X} \to \mathbb{R}$, the problem $\max_{q \in \mathcal{P}_{\mathrm{mart}}(\mathcal{X})} \sum_{y \in \mathcal{X}} q(y) f(y)$ is a feasible bounded finite-dimensional linear program over $q \in \mathbb{R}_{\ge 0}^{\mathcal{X}}$ subject to $\sum_y q(y) = 1$ and $\sum_{y : y_{\le t} = p} q(y)(y_{t+1} - y_t) = 0$ for each $0 \le t < n$ and $p \in G^{t+1}$. Assigning dual scalar $c \in \mathbb{R}$ to normalization and $-H_t(p) \in \mathbb{R}$ to each martingale constraint gives the exact dual LP: minimize $c$ subject to $c - \sum_{t=0}^{n-1} H_t(y_{\le t})(y_{t+1} - y_t) \ge f(y)$ for all $y \in \mathcal{X}$. Replacing $H$ by $-H$ and applying strong LP duality yields $\max_{\mathbb{Q} \in \mathcal{P}_{\mathrm{mart}}(\mathcal{X})} \mathbb{E}_{\mathbb{Q}}[f(Y)] = \pi_{\mathrm{sup}}(f)$.

Finally, if the minimax value exceeds $\varepsilon$, there exists $f \in \mathrm{conv}(\pm\mathcal{D}) \subseteq [-1, 1]^{\mathcal{X}}$ with $\mathbb{E}_{\mathbb{P}}[f(X)] - \pi_{\mathrm{sup}}(f) > \varepsilon$. Because $c = 1, H \equiv 0$ is dual-feasible and $\pi_{\mathrm{sup}}(f) = \max_{\mathbb{Q} \in \mathcal{P}_{\mathrm{mart}}(\mathcal{X})} \mathbb{E}_{\mathbb{Q}}[f(Y)] \in [-1, 1]$, the finite-dimensional dual LP attains its minimum at some $(c^*, H^*)$ with $c^* = \pi_{\mathrm{sup}}(f) \le 1$. Thus for every $y \in \mathcal{X}$,
$$\sum_{t=0}^{n-1} H^*_t(y_{\le t})(y_{t+1} - y_t) \ge f(y) - \pi_{\mathrm{sup}}(f) \ge -1 - 1 = -2,$$
and taking expectation under $\mathbb{P}$ gives
$$\mathbb{E}_{\mathbb{P}}\!\left[\sum_{t=0}^{n-1} H^*_t(X_{\le t})(X_{t+1} - X_t)\right] \ge \mathbb{E}_{\mathbb{P}}[f(X)] - \pi_{\mathrm{sup}}(f) > \varepsilon. \quad \square$$

---

## 3. Resolution of OP4: Continuous-Time and Diffusive Practical Martingales

We now extend our two flagship discrete positive theorems—the Sharp Partition Checklist Theorem (Phase 1 Theorems 2.3 & 2.5) and the Exact Snell-Midpoint Martingale Distance Identity (Phase 1 Theorem 3.4)—to continuous-time bounded processes and Itô semimartingales on $[0, 1]$, and clarify the continuous-time fate of the discrete $\sqrt{n}$ calibrated-drift ceiling.

Let $(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \in [0, 1]}, \mathbb{P})$ be a continuous-time filtered probability space satisfying the usual conditions. Let $\mathcal{T}_{[0, 1]}$ be the set of all $(\mathcal{F}_t)$-stopping times taking values in $[0, 1]$, and let $\mathcal{M}_{[0, 1]}$ be the set of all uniformly integrable càdlàg $(\mathcal{F}_t)$-martingales on $[0, 1]$. For an integer $n \ge 1$, set $\Delta t := 1/n$, $\mathbb{T}_n := \{t_k := k/n : 0 \le k \le n\}$, and $\mathcal{T}_{\Delta t} := \{\tau \in \mathcal{T}_{[0, 1]} : \tau \in \mathbb{T}_n \text{ a.s.}\}$. Define
$$\Gamma_{[0, 1]}^\pm(X) := \sup_{\tau \in \mathcal{T}_{[0, 1]}} \pm\big(\mathbb{E}[X_\tau] - \mathbb{E}[X_0]\big), \qquad \Gamma_{[0, 1]}(X) := \max(\Gamma_{[0, 1]}^+(X), \Gamma_{[0, 1]}^-(X)),$$
$$\mathrm{Osc}_{[0, 1]}(X) := \Gamma_{[0, 1]}^+(X) + \Gamma_{[0, 1]}^-(X),$$
and analogously $\Gamma_{\Delta t}^\pm(X), \Gamma_{\Delta t}(X), \mathrm{Osc}_{\Delta t}(X)$ over $\mathcal{T}_{\Delta t}$.

### 3.1 Right-Rounding Stopping-Time Discretization

**Lemma P2.9 (Right-Rounding Discretization Bound — Exact Martingale Cancellation)**  
For any $\tau \in \mathcal{T}_{[0, 1]}$, its right-rounding $\tau^{(n)} := \lceil n\tau \rceil / n$ belongs to $\mathcal{T}_{\Delta t}$ and satisfies $\tau \le \tau^{(n)} < (\tau + \Delta t) \wedge (1 + \Delta t)$ with $\tau^{(n)} \le 1$. Define $\delta_{\mathrm{round}}(\Delta t) := \sup_{\tau \in \mathcal{T}_{[0, 1]}} |\mathbb{E}[X_{\tau^{(n)}} - X_\tau]|$. Then
$$0 \le \Gamma_{[0, 1]}^\pm(X) - \Gamma_{\Delta t}^\pm(X) \le \delta_{\mathrm{round}}(\Delta t), \qquad 0 \le \Gamma_{[0, 1]}(X) - \Gamma_{\Delta t}(X) \le \delta_{\mathrm{round}}(\Delta t),$$
and:
1. **(Itô Semimartingale — $O(\Delta t)$ Cancellation of Diffusion)** If $X_t = X_0 + \int_0^t b_s\,ds + M_t^c$ where $M^c \in \mathcal{M}_{[0, 1]}$ is a uniformly integrable martingale and $b$ is progressively measurable with $\|b\|_{L^p} := \big(\mathbb{E}[\int_0^1 |b_s|^p\,ds]\big)^{1/p} < \infty$ for some $p \in (1, \infty]$ (interpreting $\|b\|_{L^\infty} = \operatorname*{ess\,sup}_{\omega, s} |b_s(\omega)|$), then
   $$\delta_{\mathrm{round}}(\Delta t) \le (\Delta t)^{1 - 1/p}\,\|b\|_{L^p} \qquad \big(= B_0 \Delta t \text{ when } |b_s| \le B_0 \text{ a.s.}\big).$$
2. **(General Continuous Process)** For any bounded continuous adapted process $X$ with $L^1$ modulus of continuity $\omega_X(\delta) := \mathbb{E}\big[\sup_{|s - t| \le \delta} |X_t - X_s|\big]$, we have $\delta_{\mathrm{round}}(\Delta t) \le \omega_X(\Delta t)$.

*Proof.* For every $k \in \{0, \dots, n\}$, $\{\tau^{(n)} \le k/n\} = \{\lceil n\tau \rceil \le k\} = \{n\tau \le k\} = \{\tau \le k/n\} \in \mathcal{F}_{k/n}$, so $\tau^{(n)} \in \mathcal{T}_{\Delta t}$. Since $\mathcal{T}_{\Delta t} \subseteq \mathcal{T}_{[0, 1]}$, $\Gamma_{\Delta t}^\pm(X) \le \Gamma_{[0, 1]}^\pm(X)$, and for any $\tau \in \mathcal{T}_{[0, 1]}$, $\pm\mathbb{E}[X_\tau - X_0] = \pm\mathbb{E}[X_{\tau^{(n)}} - X_0] \mp \mathbb{E}[X_{\tau^{(n)}} - X_\tau] \le \Gamma_{\Delta t}^\pm(X) + \delta_{\mathrm{round}}(\Delta t)$.
1. Since $M^c \in \mathcal{M}_{[0, 1]}$ is uniformly integrable, the continuous-time Optional Stopping Theorem yields $\mathbb{E}[M_{\tau^{(n)}}^c - M_\tau^c] = 0$! Hence, by Hölder's inequality (with conjugate exponent $q = \frac{p}{p-1}$, and $q = 1$ for $p = \infty$):
   $$\big|\mathbb{E}[X_{\tau^{(n)}} - X_\tau]\big| = \left|\mathbb{E}\!\left[\int_\tau^{\tau^{(n)}} b_s\,ds\right]\right| \le \mathbb{E}\!\left[\int_0^1 \mathbf{1}_{\{\tau \le s < \tau^{(n)}\}}|b_s|\,ds\right] \le \left(\mathbb{E}[\tau^{(n)} - \tau]\right)^{1 - 1/p} \|b\|_{L^p} \le (\Delta t)^{1 - 1/p}\|b\|_{L^p}.$$
2. Immediate from $|\mathbb{E}[X_{\tau^{(n)}} - X_\tau]| \le \mathbb{E}[|X_{\tau^{(n)}} - X_\tau|] \le \omega_X(\Delta t)$ since $0 \le \tau^{(n)} - \tau \le \Delta t$. $\square$

### 3.2 Continuous-Time Diffusive Partition Checklist Theorem

**Theorem P2.10 (Continuous-Time Diffusive Value-Bin Checklist Theorem)** `[Python]`  
Let $X_t = X_0 + \int_0^t b(s, X_s)\,ds + \int_0^t \sigma_s\,dW_s$ be a $[0, 1]$-valued continuous Itô semimartingale on $[0, 1]$ with $Q := \mathbb{E}[\int_0^1 \sigma_s^2\,ds] < \infty$ (where $W$ is a standard $(\mathcal{F}_t)$-Brownian motion, so $M_t^c := \int_0^t \sigma_s\,dW_s$ is an $L^2$-bounded martingale in $\mathcal{M}_{[0, 1]}$). Assume the drift function $b : [0, 1] \times [0, 1] \to [-B_0, B_0]$ satisfies:
$$|b(t, x)| \le B_0, \qquad |b(t, x) - b(t, y)| \le L_x |x - y|, \qquad |b(t, x) - b(s, x)| \le L_t |t - s|^\alpha \quad (\alpha \in (0, 1]).$$
For integers $n \ge 1$ ($\Delta t = 1/n$) and $M \ge 2$, let $\{B_j\}_{j=1}^M$ be the uniform $M$-bin partition of $[0, 1]$, and let $\mathcal{K}_{\mathrm{diff}}(n, M) := \{\mathrm{const}_{k/n} : 1 \le k \le n\} \cup \{\tau_{k/n, \{X_{k/n} \in B_j\}} : 0 \le k < n,\, 1 \le j \le M\}$ be the discrete one-step probe checklist on $\mathbb{T}_n$ (size $\le n(M + 1)$). Define the grid-diffusion discretization residual
$$\tilde{\delta}_{\mathrm{grid}}(n) := \frac{L_t}{\alpha + 1}(\Delta t)^\alpha + \frac{1}{2} L_x B_0 \Delta t + c_\sigma L_x \sqrt{\Delta t}, \qquad c_\sigma := \begin{cases} \frac{2}{3}\Sigma & \text{if } |\sigma_s| \le \Sigma \text{ a.s.}, \\ \sqrt{Q} & \text{in general.} \end{cases}$$
If $X$ is $(\mathcal{K}_{\mathrm{diff}}(n, M), \varepsilon_0)$-MPP, then:
1. **(Continuous-Time Total Predictable Drift)**
   $$D_{1, [0, 1]}(X) := \mathbb{E}\!\left[\int_0^1 |b(s, X_s)|\,ds\right] \le n M \varepsilon_0 + \frac{L_x}{2 M} + 2\tilde{\delta}_{\mathrm{grid}}(n).$$
2. **(Certification of All Continuous-Time Stopping Times $\mathcal{T}_{[0, 1]}$)**
   $$\Gamma_{[0, 1]}(X) = \sup_{\tau \in \mathcal{T}_{[0, 1]}} \big|\mathbb{E}[X_\tau] - \mathbb{E}[X_0]\big| \le \frac{n M + 1}{2}\,\varepsilon_0 + \frac{L_x}{2 M} + 2\tilde{\delta}_{\mathrm{grid}}(n) + B_0 \Delta t.$$
3. **(Polynomial-Size Continuous-Time Checklist)** When $\alpha = 1$ (Lipschitz in time), choosing $M = \max(2, \lceil 2 L_x / \varepsilon \rceil)$, $n = \left\lceil \max\!\left(1,\; \frac{64 c_\sigma^2 L_x^2}{\varepsilon^2},\; \frac{4(L_t + (L_x + 1) B_0)}{\varepsilon}\right) \right\rceil$, and $\varepsilon_0 = \frac{\varepsilon}{2(nM + 1)}$ yields an explicit finite checklist $\mathcal{K}_{\mathrm{diff}}(n, M)$ of size
   $$|\mathcal{K}_{\mathrm{diff}}(n, M)| \le n(M + 1) = O\!\left(\left(\frac{L_x}{\varepsilon} + 1\right)\!\left(\frac{c_\sigma^2 L_x^2}{\varepsilon^2} + \frac{L_t + (L_x + 1)B_0}{\varepsilon} + 1\right)\right)$$
   whose $(\mathcal{K}_{\mathrm{diff}}(n, M), \varepsilon_0)$-MPP passage certifies that $X$ is $(\mathcal{T}_{[0, 1]}, \varepsilon)$-MPP across all uncountably many continuous-time stopping times.

*Proof.* Consider the discrete grid process $Y_k := X_{t_k}$ ($0 \le k \le n$) in the grid filtration $(\mathcal{F}_{t_k})_{k=0}^n$, with conditional increment drift $\mu_k := \mathbb{E}[X_{t_{k+1}} - X_{t_k} \mid \mathcal{F}_{t_k}] = \mathbb{E}\!\left[\int_{t_k}^{t_{k+1}} b(s, X_s)\,ds \;\middle|\; \mathcal{F}_{t_k}\right]$ (since $M^c$ is a martingale). Define the frozen-drift approximation $\bar{g}_k(x) := \Delta t \cdot b(t_k, x)$, which is $(\Delta t \cdot L_x)$-Lipschitz in $x$.

First bound $\tilde{\Delta}_{\mathrm{grid}} := \sum_{k=0}^{n-1} \mathbb{E}\!\left[\int_{t_k}^{t_{k+1}} |b(s, X_s) - b(t_k, X_{t_k})|\,ds\right]$. For $s \in [t_k, t_{k+1}]$,
$$|b(s, X_s) - b(t_k, X_{t_k})| \le L_t (s - t_k)^\alpha + L_x |X_s - X_{t_k}|,$$
and by the triangle inequality, Cauchy–Schwarz, and Itô's isometry:
$$\mathbb{E}\big[|X_s - X_{t_k}|\big] \le \mathbb{E}\!\left[\int_{t_k}^s |b(r, X_r)|\,dr\right] + \sqrt{\mathbb{E}\!\left[\int_{t_k}^s \sigma_r^2\,dr\right]} \le B_0(s - t_k) + \sqrt{\mathbb{E}\!\left[\int_{t_k}^s \sigma_r^2\,dr\right]}.$$
- If $|\sigma_r| \le \Sigma$ a.s., then $\sqrt{\mathbb{E}[\int_{t_k}^s \sigma_r^2\,dr]} \le \Sigma\sqrt{s - t_k}$, whose integral over $s \in [t_k, t_{k+1}]$ is $\frac{2}{3}\Sigma(\Delta t)^{3/2}$; summing over $n$ intervals gives $\frac{2}{3}\Sigma\sqrt{\Delta t}$.
- In general, letting $q_k := \mathbb{E}[\int_{t_k}^{t_{k+1}} \sigma_r^2\,dr]$ (so $\sum_{k=0}^{n-1} q_k = Q$), the integral over $s \in [t_k, t_{k+1}]$ is at most $\Delta t \sqrt{q_k}$; summing over $k = 0, \dots, n-1$ and applying Cauchy–Schwarz gives $\Delta t \sum_{k=0}^{n-1} \sqrt{q_k} \le \Delta t \sqrt{n Q} = \sqrt{Q \Delta t}$.

Integrating the remaining two terms ($\int_0^{\Delta t} L_t u^\alpha\,du = \frac{L_t}{\alpha+1}(\Delta t)^{\alpha+1}$ and $\int_0^{\Delta t} L_x B_0 u\,du = \frac{1}{2} L_x B_0 (\Delta t)^2$) and summing over $n$ intervals ($n \Delta t = 1$) gives $\tilde{\Delta}_{\mathrm{grid}} \le \tilde{\delta}_{\mathrm{grid}}(n)$.

By Jensen's inequality for conditional expectation, the approx-Markov error of $(Y_k)$ satisfies
$$\delta_{\mathrm{M}} := \sum_{k=0}^{n-1} \mathbb{E}\big[|\mu_k - \bar{g}_k(X_{t_k})|\big] \le \tilde{\Delta}_{\mathrm{grid}} \le \tilde{\delta}_{\mathrm{grid}}(n).$$
Now apply Phase 1 Theorem 2.5 to $(Y_k)_{k=0}^n$ with Lipschitz constant $L = \Delta t \cdot L_x$ (so $\frac{n L}{2M} = \frac{L_x}{2M}$!):
- For part (1), from the proof of Phase 1 Theorem 2.5 we have $\sum_{k=0}^{n-1} \mathbb{E}[|\bar{g}_k(X_{t_k})|] \le n M \varepsilon_0 + \frac{L_x}{2M} + \delta_{\mathrm{M}}$; adding $\tilde{\Delta}_{\mathrm{grid}}$ yields
  $$D_{1, [0, 1]}(X) \le \sum_{k=0}^{n-1} \mathbb{E}\big[|\bar{g}_k(X_{t_k})|\big] + \tilde{\Delta}_{\mathrm{grid}} \le n M \varepsilon_0 + \frac{L_x}{2M} + 2\tilde{\delta}_{\mathrm{grid}}(n).$$
- For part (2), Phase 1 Theorem 2.5 directly gives $\Gamma_{\Delta t}(X) \le \frac{nM+1}{2}\varepsilon_0 + \frac{L_x}{2M} + 2\delta_{\mathrm{M}}$; adding Lemma P2.9(1) ($\Gamma_{[0, 1]}(X) \le \Gamma_{\Delta t}(X) + B_0 \Delta t$) proves part (2).
- Part (3) follows immediately: for $\alpha = 1$, part (2) gives $\Gamma_{[0, 1]}(X) \le \frac{nM+1}{2}\varepsilon_0 + \frac{L_x}{2M} + 2 c_\sigma L_x \sqrt{\Delta t} + (L_t + (L_x + 1) B_0)\Delta t$, and each of the four terms is at most $\varepsilon/4$ under the stated $(M, n, \varepsilon_0)$, yielding $\Gamma_{[0, 1]}(X) \le \varepsilon$. $\square$

### 3.3 Continuous-Time Snell-Midpoint Martingale Distance Identity & Dyadic Approximation

**Theorem P2.11 (Continuous-Time Snell-Midpoint Martingale Distance Identity & Dyadic Extension)** `[Python]`  
Let $X = (X_t)_{t \in [0, 1]}$ be a bounded continuous $(\mathcal{F}_t)$-adapted process ($X_t \in [a, b]$, $R = b - a$).
1. **(Exact Continuous-Time Identity)** Let $U_t := \operatorname*{ess\,sup}_{\tau \in \mathcal{T}_{t, 1}} \mathbb{E}[X_\tau \mid \mathcal{F}_t]$ and $L_t := \operatorname*{ess\,inf}_{\tau \in \mathcal{T}_{t, 1}} \mathbb{E}[X_\tau \mid \mathcal{F}_t]$ be its continuous-time upper and lower Snell envelopes (càdlàg Class (D) super-/sub-martingales in $[a, b]$), with Doob–Meyer decompositions $U_t = M_t^U - A_t^U$ and $L_t = M_t^L + A_t^L$ ($M^U, M^L \in \mathcal{M}_{[0, 1]}$, $A^U, A^L$ predictable nondecreasing càdlàg with $A_0^U = A_0^L = 0$). Then the **Snell-midpoint martingale** $M^* := \frac{1}{2}(M^U + M^L) \in \mathcal{M}_{[0, 1]}$ attains the exact infimum:
   $$d_{\mathrm{opt}, [0, 1]}(X, \mathcal{M}_{[0, 1]}) := \inf_{M \in \mathcal{M}_{[0, 1]}} \sup_{\tau \in \mathcal{T}_{[0, 1]}} \mathbb{E}\big[|X_\tau - M_\tau|\big] = \sup_{\tau \in \mathcal{T}_{[0, 1]}} \mathbb{E}\big[|X_\tau - M^*_\tau|\big] = \frac{1}{2}\,\mathrm{Osc}_{[0, 1]}(X).$$
2. **(Quantitative Dyadic Approximation via Discrete Snell-Midpoint Extension)** Let $(M_{t_k}^{*, (n)})_{k=0}^n$ be the discrete Snell-midpoint martingale of $(X_{t_k})_{k=0}^n$ on $\mathbb{T}_n$ ($\Delta t = 1/n$) from Phase 1 Theorem 3.4, and define its continuous-time martingale extension $\widetilde{M}_t^{(n)} := \mathbb{E}[M_1^{*, (n)} \mid \mathcal{F}_t] \in \mathcal{M}_{[0, 1]}$ (càdlàg version). Then:
   $$0 \le d_{\mathrm{opt}, [0, 1]}(X, \mathcal{M}_{[0, 1]}) - \frac{1}{2}\,\mathrm{Osc}_{\Delta t}(X) \le \delta_{\mathrm{round}}(\Delta t),$$
   and $\widetilde{M}^{(n)}$ is explicitly near-optimal across **all** continuous-time stopping times $\tau \in \mathcal{T}_{[0, 1]}$:
   $$\sup_{\tau \in \mathcal{T}_{[0, 1]}} \mathbb{E}\big[|X_\tau - \widetilde{M}_\tau^{(n)}|\big] \le \frac{1}{2}\,\mathrm{Osc}_{\Delta t}(X) + \sup_{\tau \in \mathcal{T}_{[0, 1]}} \mathbb{E}\big[|X_\tau - X_{\tau^{(n)}}|\big].$$
   In particular:
   - For any bounded continuous process $X$: $\sup_{\tau \in \mathcal{T}_{[0, 1]}} \mathbb{E}[|X_\tau - \widetilde{M}_\tau^{(n)}|] \le d_{\mathrm{opt}, [0, 1]}(X, \mathcal{M}_{[0, 1]}) + \omega_X(\Delta t)$;
   - For an Itô semimartingale $X_t = X_0 + \int_0^t b_s\,ds + \int_0^t \sigma_s\,dW_s$ with $|b_s| \le B_0$ and $|\sigma_s| \le \Sigma$ a.s.: $\sup_{\tau \in \mathcal{T}_{[0, 1]}} \mathbb{E}[|X_\tau - \widetilde{M}_\tau^{(n)}|] \le d_{\mathrm{opt}, [0, 1]}(X, \mathcal{M}_{[0, 1]}) + B_0 \Delta t + \Sigma\sqrt{\Delta t}$.

*Proof.*
1. Because $X$ is bounded and continuous, $U$ and $L$ are càdlàg bounded super-/sub-martingales of Class (D), so their Doob–Meyer decompositions exist with $\mathbb{E}[A_1^U] = \mathbb{E}[U_0 - X_1] \le R < \infty$ and $\mathbb{E}[A_1^L] = \mathbb{E}[X_1 - L_0] \le R < \infty$. Since $|M_t^U| = |U_t + A_t^U| \le \max(|a|, |b|) + A_1^U \in L^1(\mathbb{P})$ for all $t \in [0, 1]$, $M^U$ (and similarly $M^L$) is dominated by an integrable random variable, hence uniformly integrable ($M^U, M^L, M^* \in \mathcal{M}_{[0, 1]}$). By càdlàg regularity, $M_t^L \le L_t \le X_t \le U_t \le M_t^U$ holds for all $t \in [0, 1]$ simultaneously a.s. (indistinguishably). Therefore, for every $\tau \in \mathcal{T}_{[0, 1]}$, $|X_\tau - M^*_\tau| \le \frac{1}{2}(M_\tau^U - M_\tau^L)$ a.s., and the continuous-time Optional Stopping Theorem gives
   $$\mathbb{E}\big[|X_\tau - M^*_\tau|\big] \le \frac{1}{2}\mathbb{E}\big[M_\tau^U - M_\tau^L\big] = \frac{1}{2}\mathbb{E}\big[M_0^U - M_0^L\big] = \frac{1}{2}\mathbb{E}[U_0 - L_0] = \frac{1}{2}\,\mathrm{Osc}_{[0, 1]}(X).$$
   The reverse inequality $\frac{1}{2}\mathrm{Osc}_{[0, 1]}(X) \le d_{\mathrm{opt}, [0, 1]}(X, \mathcal{M}_{[0, 1]})$ follows identically to Phase 1 Theorem 3.4 using Optional Stopping for any $M \in \mathcal{M}_{[0, 1]}$ at any $\tau_1, \tau_2 \in \mathcal{T}_{[0, 1]}$.
2. Adding the $+$ and $-$ inequalities of Lemma P2.9 and dividing by $2$ gives $0 \le \frac{1}{2}\mathrm{Osc}_{[0, 1]}(X) - \frac{1}{2}\mathrm{Osc}_{\Delta t}(X) \le \delta_{\mathrm{round}}(\Delta t)$. Next, $M_1^{*, (n)}$ is bounded (since $|A_1^{U, (n)}|, |A_1^{L, (n)}| \le nR$), so $\widetilde{M}^{(n)} \in \mathcal{M}_{[0, 1]}$ is a bounded UI martingale satisfying $\widetilde{M}_{t_k}^{(n)} = M_{t_k}^{*, (n)}$ a.s. for every $t_k \in \mathbb{T}_n$, hence $\widetilde{M}_{\tau^{(n)}}^{(n)} = M_{\tau^{(n)}}^{*, (n)}$ a.s. For any $\tau \in \mathcal{T}_{[0, 1]}$, since $\tau \le \tau^{(n)}$ and $\widetilde{M}^{(n)} \in \mathcal{M}_{[0, 1]}$, Optional Stopping yields $\widetilde{M}_\tau^{(n)} = \mathbb{E}[\widetilde{M}_{\tau^{(n)}}^{(n)} \mid \mathcal{F}_\tau]$ a.s. Because $X_\tau$ is $\mathcal{F}_\tau$-measurable, Jensen's inequality eliminates the martingale increment $\widetilde{M}_{\tau^{(n)}}^{(n)} - \widetilde{M}_\tau^{(n)}$ completely:
   $$\begin{aligned}
   \mathbb{E}\big[|X_\tau - \widetilde{M}_\tau^{(n)}|\big] &= \mathbb{E}\Big[\big|\mathbb{E}[X_\tau - \widetilde{M}_{\tau^{(n)}}^{(n)} \mid \mathcal{F}_\tau]\big|\Big] \le \mathbb{E}\big[|X_\tau - \widetilde{M}_{\tau^{(n)}}^{(n)}|\big] \\
   &\le \mathbb{E}\big[|X_\tau - X_{\tau^{(n)}}|\big] + \mathbb{E}\big[|X_{\tau^{(n)}} - M_{\tau^{(n)}}^{*, (n)}|\big] \\
   &\le \mathbb{E}\big[|X_\tau - X_{\tau^{(n)}}|\big] + \frac{1}{2}\,\mathrm{Osc}_{\Delta t}(X),
   \end{aligned}$$
   using Phase 1 Theorem 3.4 on the grid stopping time $\tau^{(n)} \in \mathcal{T}_{\Delta t}$. Finally, for an Itô semimartingale with $|b_s| \le B_0$ and $|\sigma_s| \le \Sigma$, Itô's isometry at stopping times $\tau \le \tau^{(n)}$ gives $\mathbb{E}[|X_{\tau^{(n)}} - X_\tau|] \le B_0\Delta t + \sqrt{\mathbb{E}[\int_\tau^{\tau^{(n)}} \sigma_s^2\,ds]} \le B_0\Delta t + \Sigma\sqrt{\Delta t}$. $\square$

### 3.4 Fate of the $\Theta(\sqrt{n})$ Calibrated-Peacock Law in Continuous Time

In discrete time (Phase 1 Theorem 6.3), every $[-1, 1]$-bounded 1-step calibrated process satisfies the universal ceiling $D_1(X) \le \sqrt{n} = (\Delta t)^{-1/2}$, which is tight. In continuous time ($\Delta t \to 0$), this ceiling diverges completely:

**Proposition P2.12 (Unbounded Drift of Smooth Continuous-Time Calibrated Peacocks)** `[Python]`  
Let $\theta \sim \mathrm{Unif}[0, 2\pi)$ and for any frequency $\omega > 0$ define $X_t^{(\omega)} := \cos(\omega t + \theta) \in [-1, 1]$ ($t \in [0, 1]$), a $C^\infty$ semimartingale with drift $b_t := -\omega \sin(\omega t + \theta)$ and zero diffusion ($M^c \equiv 0$). Then:
1. For every $t \in [0, 1]$, $X_t^{(\omega)}$ has the exact same $\mathrm{Arcsine}(-1, 1)$ marginal distribution (hence $X^{(\omega)}$ is an exact peacock) and satisfies exact **instantaneous 1-step Markov calibration** $\mathbb{E}[b_t \mid X_t^{(\omega)}] = 0$ a.s.;
2. Yet its continuous-time total predictable drift is
   $$D_{1, [0, 1]}(X^{(\omega)}) = \mathbb{E}\!\left[\int_0^1 |b_t|\,dt\right] = \frac{2}{\pi}\,\omega \xrightarrow{\omega \to \infty} +\infty.$$

*Proof.* Since $\theta \sim \mathrm{Unif}[0, 2\pi)$, the shifted angle $\phi_t := (\omega t + \theta) \bmod 2\pi$ is $\mathrm{Unif}[0, 2\pi)$ for every $t \in [0, 1]$, so $X_t^{(\omega)} = \cos(\phi_t)$ has constant marginal law. Conditioned on $X_t^{(\omega)} = x \in (-1, 1)$, $\phi_t$ takes the two values $\arccos(x)$ and $2\pi - \arccos(x)$ with equal probability $1/2$, on which $\sin(\phi_t) = \pm\sqrt{1 - x^2}$ cancels identically; hence $\mathbb{E}[b_t \mid X_t^{(\omega)}] = 0$ a.s. Finally, $\mathbb{E}[|b_t|] = \frac{\omega}{2\pi}\int_0^{2\pi} |\sin\phi|\,d\phi = \frac{2}{\pi}\omega$ for every $t \in [0, 1]$, so integrating over $t \in [0, 1]$ gives $\frac{2}{\pi}\omega$. $\square$

---

## 4. Summary Map for Lean 4 Formalization and Python Verification

| Result | Exact Statement / Constant | Lean 4 Target | Python Lab Target |
| :--- | :--- | :---: | :---: |
| **Lemma P2.1** | Bounded supermartingale total conditional variance: $\sum_{t=0}^{n-1} \mathbb{E}[\mathrm{Var}(U_{t+1}\mid\mathcal{F}_t)] \le R^2$ (sharp!) | Yes (`Phase2.lean`) | Yes (exact check + geometric sharpness) |
| **Theorem P2.2** | Non-splitting Empirical-Model Snell DP: $N = O\!\left(\frac{n M R^2 \ln(nM/\delta)}{\varepsilon^2} + \frac{n^2 M^2 R \ln(nM/\delta)}{\varepsilon}\right)$ | — | Yes (empirical scaling vs Alg 1 across $n$) |
| **Lemma P2.4** | $\mathcal{M}_n(B) \cong \mathcal{B}_B$, $\langle w, M\rangle = \mathbb{E}[S(w)M_n]$, $\sup_{\mathcal{M}_n(B)}\langle w, M\rangle = B\|S(w)\|_{L^1}$ | Yes (`Phase2.lean`) | Yes (exact `Fraction`) |
| **Theorem P2.5 & Cor P2.6** | Constructive TTV Martingale Boosting ($K = \lceil B^2 L_2^2/\delta_0^2\rceil$) & Exact Minimax $\Delta_{\mathcal{W}}(X; B) = \sup_{\mathrm{conv}(\pm\mathcal{W})}(\langle u, X\rangle - B\|S(u)\|_{L^1})$ | Yes (`Phase2.lean` — zero Hahn–Banach!) | Yes (LP primal/dual + boosting demo) |
| **Example P2.7** | Exact $B$-blowup: $\Delta_{\mathcal{W}}(X; \infty) = 0$, $\Delta_{\mathcal{W}}(X; B) = \max(0, \frac{1-\eta-B\eta}{2})$ ($B \ge 1$) | Optional (`Phase2.lean`) | Yes (exact `Fraction` + LP) |
| **Theorem P2.8** | Distributional Dense-Martingale Indistinguishability = $\sup_{\mathrm{conv}(\pm\mathcal{D})}(\mathbb{E}_{\mathbb{P}}[f] - \pi_{\mathrm{sup}}(f))$ | — | Yes (LP superhedging verification) |
| **Lemma P2.9 & Thm P2.10** | Continuous-time right-rounding ($O(B_0\Delta t)$) & diffusive checklist $|\mathcal{K}_{\mathrm{diff}}| = O\big((\frac{L_x}{\varepsilon}+1)(\frac{c_\sigma^2 L_x^2}{\varepsilon^2} + \frac{L_t+(L_x+1)B_0}{\varepsilon} + 1)\big)$ | — | Yes (Euler–Maruyama Itô diffusion sim) |
| **Theorem P2.11** | Continuous-time Snell-midpoint identity $d_{\mathrm{opt}, [0,1]} = \frac{1}{2}\mathrm{Osc}_{[0,1]}$ & dyadic extension bound | Discrete core in Phase 1 | Yes (dyadic convergence simulation) |
| **Proposition P2.12** | Smooth calibrated peacock $X_t = \cos(\omega t + \theta)$: $\mathbb{E}[b_t \mid X_t] = 0$, $D_{1,[0,1]} = \frac{2}{\pi}\omega \to \infty$ | — | Yes (exact numerical verification) |
