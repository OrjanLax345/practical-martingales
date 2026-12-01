# Phase 2 Separation, Lower Bound, and Sharpness Theory (OP3, OP1, OP2)

This document resolves three open problems from Phase 1:
1. **OP3 (Exact Growth Rate of $\Phi(n) := \sup_X d_{\infty, 1}(X, \mathcal{M}_n) / \Gamma(X)$)**: We prove that **$\Phi(n) = \Theta(n)$** (linear in $n$, *not* $\Theta(\log n)$ or $\Theta(\sqrt{n})$), even for $[-1, 1]$-bounded processes with trivial $\mathcal{F}_0$. We establish a tight constant-factor sandwich $\frac{2n-1}{3} \le \Phi_{\mathrm{triv}}(n) \le \Phi_{\mathrm{gen}}(n) \le n$ (and $\frac{n}{3} \le \Phi_{\mathrm{Osc}}(n) \le \frac{n}{2}$) via an explicit $(n+1)$-leaf alternating geometric caterpillar lower bound and a Snell-midpoint predictability upper bound.
2. **OP1 (Information-Theoretic Sample Complexity Lower Bounds)**: We prove sharp minimax lower bounds of $N \ge \frac{(n-1)(M-3)R^2}{96\varepsilon^2} = \Omega\big(\frac{n M R^2}{\varepsilon^2}\big)$ trajectories for finding an $\varepsilon$-optimal stopping time on an $M$-state horizon-$n$ Markov process in $[-R, R]$, and $N \ge \frac{\sqrt{2(n-1)(M-3)} R^2}{4\varepsilon^2} = \Omega\big(\frac{\sqrt{n M} R^2}{\varepsilon^2}\big)$ for non-constructive martingale testing ($\Gamma(X) = 0$ vs. $\Gamma(X) \ge \varepsilon$).
3. **OP2 (Boundedness Blow-Up in Dense-Martingale Duality)**: We prove that matching a $[-1, 1]$-bounded $(\mathcal{S}, 0)$-MPP by a $[-B, B]$-bounded true martingale is impossible for *any* $B < \infty$ without peacock/convex-order assumptions, and that even for an **exact peacock and 1-step Markov martingale** in $[-1, 1]$, the required martingale bound $B$ must blow up arbitrarily ($B \ge \frac{2}{\eta} - 3 \to \infty$, attained with exact equality by an unbounded matching martingale $M^*$).

Throughout, $(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t=0}^n, \mathbb{P})$ is a finite filtered probability space, $\mathcal{M}_n$ is the set of all $(\mathcal{F}_t)$-martingales, $\mathcal{M}_n(X_0) := \{M \in \mathcal{M}_n : M_0 = X_0\}$, and
$$
\Gamma(X) := \sup_{\tau \in \mathcal{S}_{\mathrm{all}}} |\mathbb{E}[X_\tau] - \mathbb{E}[X_0]|, \qquad
\mathrm{Osc}(X) := \sup_{\tau \in \mathcal{S}_{\mathrm{all}}} \mathbb{E}[X_\tau] - \inf_{\tau \in \mathcal{S}_{\mathrm{all}}} \mathbb{E}[X_\tau],
$$
$$
d_{\infty, 1}(X, \mathcal{M}_n) := \inf_{M \in \mathcal{M}_n} \mathbb{E}\Big[\max_{0 \le t \le n} |X_t - M_t|\Big], \qquad
d_{\infty, 1}(X, \mathcal{M}_n(X_0)) := \inf_{M \in \mathcal{M}_n(X_0)} \mathbb{E}\Big[\max_{0 \le t \le n} |X_t - M_t|\Big].
$$

---

## 1. OP3: Exact Linear Growth Rate of $d_{\infty, 1}(X, \mathcal{M}_n) / \Gamma(X)$

Define the worst-case horizon-$n$ ratios (over all bounded processes $X$ on finite filtered spaces with nonzero denominator; by positive $1$-homogeneity of $d_{\infty, 1}$, $\Gamma$, and $\mathrm{Osc}$, restricting to $X_t \in [-1, 1]$ leaves every supremum below unchanged):
$$
\Phi_{\mathrm{triv}}(n) := \sup_{\substack{\mathcal{F}_0 \text{ trivial} \\ \Gamma(X) > 0}} \frac{d_{\infty, 1}(X, \mathcal{M}_n)}{\Gamma(X)}, \qquad
\Phi_{\mathrm{gen}}(n) := \sup_{\Gamma(X) > 0} \frac{d_{\infty, 1}(X, \mathcal{M}_n)}{\Gamma(X)}, \qquad
\Phi_{\mathrm{Osc}}(n) := \sup_{\mathrm{Osc}(X) > 0} \frac{d_{\infty, 1}(X, \mathcal{M}_n)}{\mathrm{Osc}(X)},
$$
and the pinned counterparts $\Phi_{\mathrm{pin, triv}}(n) := \sup_{\mathcal{F}_0 \text{ trivial},\, \Gamma(X) > 0} \frac{d_{\infty, 1}(X, \mathcal{M}_n(X_0))}{\Gamma(X)}$ and $\Phi_{\mathrm{pin, gen}}(n) := \sup_{\Gamma(X) > 0} \frac{d_{\infty, 1}(X, \mathcal{M}_n(X_0))}{\Gamma(X)}$.

### Theorem P2-1 (Sharp Linear Upper Bound via Snell-Midpoint Predictability)
For every horizon $n \ge 1$ and every bounded process $X = (X_0, \dots, X_n)$ on $(\Omega, (\mathcal{F}_t)_{t=0}^n, \mathbb{P})$:
1. **Unpinned Distance**:
   $$
   d_{\infty, 1}(X, \mathcal{M}_n) \;\le\; \frac{n}{2}\,\mathrm{Osc}(X) \;\le\; n\,\Gamma(X),
   $$
   and at $n = 1$ with trivial $\mathcal{F}_0$, $d_{\infty, 1}(X, \mathcal{M}_1) \le \frac{1}{2}\Gamma(X) = \frac{1}{2}\mathrm{Osc}(X)$.
2. **Pinned Distance**:
   $$
   d_{\infty, 1}(X, \mathcal{M}_n(X_0)) \;\le\;
   \begin{cases}
   \mathrm{Osc}(X) & (n = 1), \\
   \frac{n}{2}\,\mathrm{Osc}(X) \;\le\; n\,\Gamma(X) & (n \ge 2).
   \end{cases}
   $$
   *(In particular, $\Phi_{\mathrm{Osc}}(n) \le \frac{n}{2}$ for all $n \ge 1$, $\Phi_{\mathrm{triv}}(n) \le \Phi_{\mathrm{gen}}(n) \le n$ for all $n \ge 1$, $\Phi_{\mathrm{pin, triv}}(1) \le 1$, $\Phi_{\mathrm{pin, gen}}(1) \le 2$, and $\Phi_{\mathrm{pin, triv}}(n) \le \Phi_{\mathrm{pin, gen}}(n) \le n$ for all $n \ge 2$.)*

*Proof.*
Let $U_t := \operatorname*{ess\,sup}_{\tau \ge t} \mathbb{E}[X_\tau \mid \mathcal{F}_t]$ and $L_t := \operatorname*{ess\,inf}_{\tau \ge t} \mathbb{E}[X_\tau \mid \mathcal{F}_t]$ be the upper and lower Snell envelopes of $X$. By Doob's decomposition,
$$
U_t = M_t^U - A_t^U, \qquad L_t = M_t^L + A_t^L \qquad (0 \le t \le n),
$$
where $M^U, M^L \in \mathcal{M}_n$ are $(\mathcal{F}_t)$-martingales with $M_0^U = U_0$, $M_0^L = L_0$, and $A^U, A^L$ are **predictable** ($A_t^U, A_t^L \in \mathcal{F}_{t-1}$ for $t \ge 1$), nondecreasing processes with $A_0^U = A_0^L = 0$.

Define the **Snell-midpoint martingale** $M_t^* := \frac{1}{2}(M_t^U + M_t^L) \in \mathcal{M}_n$ and the **Snell-spread martingale**
$$
N_t := M_t^U - M_t^L = (U_t - L_t) + A_t^U + A_t^L \qquad (0 \le t \le n).
$$
Check four elementary properties of $N$:
1. $N \in \mathcal{M}_n$ is a **nonnegative martingale** (since $U_t \ge X_t \ge L_t$ and $A_t^U, A_t^L \ge 0$), with $\mathbb{E}[N_t] = \mathbb{E}[N_0] = \mathbb{E}[U_0 - L_0] = \mathrm{Osc}(X)$ for every $t \in \{0, \dots, n\}$.
2. **Pointwise envelope**: For every $t \in \{0, \dots, n\}$, since $M_t^L + A_t^L = L_t \le X_t \le U_t = M_t^U - A_t^U$, subtracting $M_t^*$ yields
   $$
   -\frac{1}{2} N_t \le -\frac{1}{2} N_t + A_t^L \le X_t - M_t^* \le \frac{1}{2} N_t - A_t^U \le \frac{1}{2} N_t,
   $$
   so $|X_t - M_t^*| \le \frac{1}{2} N_t$ everywhere.
3. **Predictability collapse at the terminal step**: At $t = n$, we have $U_n = L_n = X_n$, so $N_n = A_n^U + A_n^L$, which is **$\mathcal{F}_{n-1}$-measurable**! Because $N$ is a martingale,
   $$
   N_{n-1} = \mathbb{E}[N_n \mid \mathcal{F}_{n-1}] = N_n \qquad \text{a.s.}
   $$
4. **Max-to-sum bound**: Since $N_n = N_{n-1}$ a.s. and $N_t \ge 0$,
   $$
   \max_{0 \le t \le n} |X_t - M_t^*| \le \frac{1}{2} \max_{0 \le t \le n} N_t = \frac{1}{2} \max_{0 \le t \le n-1} N_t \le \frac{1}{2} \sum_{t=0}^{n-1} N_t.
   $$
   Taking expectations gives
   $$
   d_{\infty, 1}(X, \mathcal{M}_n) \le \mathbb{E}\Big[\max_{0 \le t \le n} |X_t - M_t^*|\Big] \le \frac{1}{2} \sum_{t=0}^{n-1} \mathbb{E}[N_t] = \frac{n}{2} \,\mathrm{Osc}(X) \le n\,\Gamma(X),
   $$
   where $\mathrm{Osc}(X) = (\sup_\tau \mathbb{E}[X_\tau - X_0]) - (\inf_\tau \mathbb{E}[X_\tau - X_0]) \le 2\Gamma(X)$. When $n = 1$ and $\mathcal{F}_0$ is trivial, $U_0 = \max(X_0, \mathbb{E}[X_1])$ and $L_0 = \min(X_0, \mathbb{E}[X_1])$, so $\mathrm{Osc}(X) = |\mathbb{E}[X_1] - X_0| = \Gamma(X)$, yielding $d_{\infty, 1}(X, \mathcal{M}_1) \le \frac{1}{2}\Gamma(X)$.

For (2), define the pinned martingale $M_t^{\mathrm{pin}} := M_t^* + (X_0 - M_0^*) \in \mathcal{M}_n(X_0)$ (valid since $X_0 - M_0^* \in \mathcal{F}_0$). Then $|X_0 - M_0^{\mathrm{pin}}| = 0$, and for every $t \in \{1, \dots, n\}$, since $|X_0 - M_0^*| \le \frac{1}{2} N_0$ and $|X_t - M_t^*| \le \frac{1}{2} N_t$,
$$
|X_t - M_t^{\mathrm{pin}}| \le |X_t - M_t^*| + |X_0 - M_0^*| \le \frac{1}{2} N_t + \frac{1}{2} N_0.
$$
- If $n = 1$: $N_1 = N_0$ a.s., so $|X_1 - M_1^{\mathrm{pin}}| \le N_0$, giving $d_{\infty, 1}(X, \mathcal{M}_1(X_0)) \le \mathbb{E}[N_0] = \mathrm{Osc}(X)$.
- If $n \ge 2$: since $N_n = N_{n-1}$ a.s., $\max_{1 \le t \le n} N_t = \max_{1 \le t \le n-1} N_t \le \sum_{t=1}^{n-1} N_t$, whence
  $$
  \max_{0 \le t \le n} |X_t - M_t^{\mathrm{pin}}| \le \frac{1}{2} N_0 + \frac{1}{2} \sum_{t=1}^{n-1} N_t = \frac{1}{2} \sum_{t=0}^{n-1} N_t.
  $$
  Taking expectations gives $d_{\infty, 1}(X, \mathcal{M}_n(X_0)) \le \frac{n}{2}\,\mathrm{Osc}(X) \le n\,\Gamma(X)$. $\square$

---

### Theorem P2-2 (Matching Linear Lower Bound via Alternating Geometric Caterpillar)
For every integer $n \ge 1$ and every rational parameter $\epsilon \in (0, 1)$, consider the $(n+1)$-leaf **geometric caterpillar filtration** on $\Omega = \{d_1, d_2, \dots, d_n, v_n\}$ with probabilities
$$
\mathbb{P}(d_{t+1}) := \epsilon^t (1 - \epsilon) \quad (0 \le t \le n-1), \qquad \mathbb{P}(v_n) := \epsilon^n,
$$
and filtration $\mathcal{F}_t$ generated by the surviving event $E_t := \{d_{t+1}, \dots, d_n, v_n\}$ (with $\mathbb{P}(E_t) = \epsilon^t$) and the already-exited leaves $d_1, \dots, d_t$ (so $\mathcal{F}_0 = \{\emptyset, \Omega\}$ is trivial, and at each step $t \to t+1$, the surviving atom $E_t$ splits into dead absorbing leaf $d_{t+1}$ with conditional probability $1 - \epsilon$ and surviving atom $E_{t+1}$ with conditional probability $\epsilon$).

Define three explicit $[-1, 1]$-bounded processes on this caterpillar:
- **(a) Trivial-$\mathcal{F}_0$, $\Gamma$-extremal caterpillar $X^{(n, \epsilon)}$** ($n \ge 2$):
  $$
  X_0 := 0, \qquad X_t(E_t) := (-1)^t \epsilon^{n-t} \;\; (1 \le t \le n), \qquad X_s(d_{t+1}) := 0 \;\; (s \ge t + 1).
  $$
- **(b) Trivial-$\mathcal{F}_0$, $\mathrm{Osc}$-extremal caterpillar $X_{\mathrm{start}}^{(n, \epsilon)}$** ($n \ge 1$):
  $$
  X_t(E_t) := (-1)^t \epsilon^{n-t} \;\; (0 \le t \le n), \qquad X_s(d_{t+1}) := 0 \;\; (s \ge t + 1).
  $$
- **(c) General-$\mathcal{F}_0$ caterpillar $X_{\mathrm{gen}}^{(n, \epsilon)}$** ($n \ge 1$): Let $Z \sim \mathrm{Unif}\{-1, +1\}$ be independent of the caterpillar and $\mathcal{F}_0$-measurable, and set $X_{\mathrm{gen}, t}^{(n, \epsilon)} := Z \cdot X_{\mathrm{start}, t}^{(n, \epsilon)}$.

Then for **every** $\epsilon \in (0, 1)$:
1. All three processes take values in $[-1, 1]$, with exact stopping gaps
   $$
   \Gamma(X^{(n,\epsilon)}) = \epsilon^n, \quad \mathrm{Osc}(X^{(n,\epsilon)}) = 2\epsilon^n \;\; (n \ge 2); \qquad
   \mathrm{Osc}(X_{\mathrm{start}}^{(n,\epsilon)}) = 2\epsilon^n \;\; (n \ge 1); \qquad
   \Gamma(X_{\mathrm{gen}}^{(n,\epsilon)}) = \epsilon^n, \quad \mathrm{Osc}(X_{\mathrm{gen}}^{(n,\epsilon)}) = 2\epsilon^n \;\; (n \ge 1).
   $$
2. **Exact Finite-$\epsilon$ Lower Bounds**:
   $$
   \frac{d_{\infty, 1}(X^{(n, \epsilon)}, \mathcal{M}_n)}{\Gamma(X^{(n, \epsilon)})} \ge \frac{1 - \epsilon}{3}(2n - 1) \;\; (n \ge 2), \qquad
   \frac{d_{\infty, 1}(X_{\mathrm{start}}^{(n, \epsilon)}, \mathcal{M}_n)}{\mathrm{Osc}(X_{\mathrm{start}}^{(n, \epsilon)})} \ge \frac{1 - \epsilon}{3}\, n \;\; (n \ge 1), \qquad
   \frac{d_{\infty, 1}(X_{\mathrm{gen}}^{(n, \epsilon)}, \mathcal{M}_n)}{\Gamma(X_{\mathrm{gen}}^{(n, \epsilon)})} \ge \frac{2(1 - \epsilon)}{3}\, n \;\; (n \ge 1).
   $$
3. **Resolution of OP3 ($\Phi(n) = \Theta(n)$)**: Letting $\epsilon \downarrow 0$ and combining with Theorem P2-1 yields, for every horizon $n \ge 2$ (and exact values at $n = 1$: $\Phi_{\mathrm{triv}}(1) = \Phi_{\mathrm{Osc}}(1) = \frac{1}{2}$, $\Phi_{\mathrm{gen}}(1) = \Phi_{\mathrm{pin, triv}}(1) = 1$, and $\Phi_{\mathrm{pin, gen}}(1) = 2$),
   $$
   \frac{2n - 1}{3} \;\le\; \Phi_{\mathrm{triv}}(n) \;\le\; n, \qquad
   \frac{2n}{3} \;\le\; \Phi_{\mathrm{gen}}(n) \;\le\; n, \qquad
   \frac{n}{3} \;\le\; \Phi_{\mathrm{Osc}}(n) \;\le\; \frac{n}{2}.
   $$

*Proof.*
Clearly $|X_t| \le \epsilon^0 = 1$ in all three constructions. Notice that for any process with $X_s(d_{t+1}) = 0$ for all $s \ge t + 1$, the Snell envelopes vanish on every dead leaf $d_{t+1}$, so on the surviving atoms $E_t$ the backward Snell recursion is simply
$$
U_t(E_t) = \max\big(X_t(E_t), \; \epsilon\, U_{t+1}(E_{t+1})\big), \qquad L_t(E_t) = \min\big(X_t(E_t), \; \epsilon\, L_{t+1}(E_{t+1})\big).
$$

**Step 1 (Exact Snell Envelopes)**:
For $X_{\mathrm{start}}^{(n, \epsilon)}$ ($n \ge 1$): at $t = n$, $U_n(E_n) = L_n(E_n) = (-1)^n$. By backward induction on $t = n-1, \dots, 0$:
- At $t = n - 1$: $X_{n-1}(E_{n-1}) = (-1)^{n-1}\epsilon$ and $\epsilon U_n(E_n) = \epsilon L_n(E_n) = (-1)^n \epsilon$ have opposite signs, so $U_{n-1}(E_{n-1}) = +\epsilon$ and $L_{n-1}(E_{n-1}) = -\epsilon$.
- For $0 \le t \le n - 2$: given $U_{t+1}(E_{t+1}) = +\epsilon^{n-t-1}$ and $L_{t+1}(E_{t+1}) = -\epsilon^{n-t-1}$, since $|X_t(E_t)| = \epsilon^{n-t}$, we obtain $U_t(E_t) = \max(\pm\epsilon^{n-t}, +\epsilon^{n-t}) = +\epsilon^{n-t}$ and $L_t(E_t) = -\epsilon^{n-t}$.

Hence $U_0 = +\epsilon^n$ and $L_0 = -\epsilon^n$, so $\mathrm{Osc}(X_{\mathrm{start}}^{(n, \epsilon)}) = 2\epsilon^n$.
- For $X^{(n, \epsilon)}$ ($n \ge 2$): $X_t$ agrees with $X_{\mathrm{start}}^{(n, \epsilon)}$ for all $t \ge 1$, so $U_1(E_1) = +\epsilon^{n-1}$ and $L_1(E_1) = -\epsilon^{n-1}$; at $t = 0$, $X_0 = 0$ gives $U_0 = \max(0, \epsilon^n) = +\epsilon^n$ and $L_0 = \min(0, -\epsilon^n) = -\epsilon^n$, whence $\Gamma(X^{(n,\epsilon)}) = \epsilon^n$ and $\mathrm{Osc}(X^{(n,\epsilon)}) = 2\epsilon^n$.
- For $X_{\mathrm{gen}}^{(n, \epsilon)}$ ($n \ge 1$): by symmetry of $Z \in \{-1, +1\}$, $\mathbb{E}[X_0] = 0$, $\mathbb{E}[U_0] = +\epsilon^n$, and $\mathbb{E}[L_0] = -\epsilon^n$, so $\Gamma(X_{\mathrm{gen}}^{(n, \epsilon)}) = \epsilon^n$ and $\mathrm{Osc}(X_{\mathrm{gen}}^{(n, \epsilon)}) = 2\epsilon^n$.

**Step 2 (Exact Finite-$\epsilon$ Lower Bound on $d_{\infty, 1}$)**:
Let $M \in \mathcal{M}_n$ be *any* martingale on the caterpillar filtration. Rescale its values along the surviving chain and dead leaves by setting
$$
a_t := \epsilon^{t - n} M_t(E_t) \;\; (0 \le t \le n), \qquad
b_{t+1} := \epsilon^{t - n} (1 - \epsilon) M_{t+1}(d_{t+1}) \;\; (0 \le t \le n-1).
$$
The martingale condition $M_t(E_t) = (1 - \epsilon) M_{t+1}(d_{t+1}) + \epsilon M_{t+1}(E_{t+1})$ multiplied by $\epsilon^{t - n}$ becomes the exact telescoping identity
$$
a_t = b_{t+1} + a_{t+1} \iff b_{t+1} = a_t - a_{t+1} \qquad (0 \le t \le n-1).
$$
Let $Z(\omega) := \max_{0 \le s \le n} |X_s(\omega) - M_s(\omega)|$, and write $x_t := \epsilon^{t - n} X_t(E_t)$.
- On each dead leaf $d_{t+1}$ ($0 \le t \le n-1$, probability $\epsilon^t(1 - \epsilon)$), the trajectory passes through $E_t$ at time $t$ and $d_{t+1}$ (where $X_{t+1} = 0$) at time $t + 1$, so
  $$
  \mathbb{P}(d_{t+1}) Z(d_{t+1}) \ge \epsilon^t(1 - \epsilon) \max\big(|X_t(E_t) - M_t(E_t)|, \; |M_{t+1}(d_{t+1})|\big)
  = \epsilon^n \max\big((1 - \epsilon)|x_t - a_t|, \; |a_t - a_{t+1}|\big).
  $$
- On the surviving leaf $v_n$ (probability $\epsilon^n$),
  $$
  \mathbb{P}(v_n) Z(v_n) \ge \epsilon^n |X_n(E_n) - M_n(E_n)| = \epsilon^n |x_n - a_n|.
  $$

Summing over all $n + 1$ leaves gives $\epsilon^{-n} \mathbb{E}[Z] \ge S(a_0, \dots, a_n)$, where
$$
S(a_0, \dots, a_n) := \sum_{t=0}^{n-1} \max\big((1 - \epsilon)|x_t - a_t|, \; |a_t - a_{t+1}|\big) + |x_n - a_n|.
$$

- **Case (b) $X_{\mathrm{start}}^{(n, \epsilon)}$ ($x_t = (-1)^t$ for $0 \le t \le n$)**: Using $\max(u, v) \ge \frac{2}{3} u + \frac{1}{3} v$ for every $t \in \{0, \dots, n-1\}$ and noting $1 > \frac{1-\epsilon}{3}$, $\frac{2}{3}(1-\epsilon) = 2\cdot\frac{1-\epsilon}{3}$, and $\frac{1}{3} > \frac{1-\epsilon}{3}$,
  $$
  S(a_0, \dots, a_n)
  \ge \frac{2(1-\epsilon)}{3} \sum_{t=0}^{n-1} |(-1)^t - a_t| + \frac{1}{3} \sum_{t=0}^{n-1} |a_t - a_{t+1}| + |(-1)^n - a_n|
  $$
  $$
  \ge \frac{1 - \epsilon}{3} \sum_{t=0}^{n-1} \Big(|(-1)^t - a_t| + |a_t - a_{t+1}| + |(-1)^{t+1} - a_{t+1}|\Big)
  \ge \frac{1 - \epsilon}{3} \sum_{t=0}^{n-1} |(-1)^t - (-1)^{t+1}| = \frac{2(1 - \epsilon)}{3}\, n.
  $$
  Taking $\inf_M$ gives $d_{\infty, 1}(X_{\mathrm{start}}^{(n,\epsilon)}, \mathcal{M}_n) \ge \frac{2(1-\epsilon)}{3} n \cdot \epsilon^n = \frac{1-\epsilon}{3} n \cdot \mathrm{Osc}(X_{\mathrm{start}}^{(n,\epsilon)})$.

- **Case (c) $X_{\mathrm{gen}}^{(n, \epsilon)}$**: Conditioning on $Z = +1$ and $Z = -1$ applies Case (b) to each branch, giving $d_{\infty, 1}(X_{\mathrm{gen}}^{(n,\epsilon)}, \mathcal{M}_n) \ge \frac{2(1-\epsilon)}{3} n \cdot \epsilon^n = \frac{2(1-\epsilon)}{3} n \cdot \Gamma(X_{\mathrm{gen}}^{(n,\epsilon)})$.

- **Case (a) $X^{(n, \epsilon)}$ ($n \ge 2$; $x_0 = 0$, $x_t = (-1)^t$ for $1 \le t \le n$)**:
  - For $t = 0$: $\max((1-\epsilon)|a_0|, |a_0 - a_1|) \ge (1-\epsilon)\max(|a_0|, |a_0 - a_1|) \ge \frac{1-\epsilon}{2}|a_1| \ge \frac{1-\epsilon}{3}|a_1|$.
  - For $1 \le t \le n-1$: $\max((1-\epsilon)|(-1)^t - a_t|, |a_t - a_{t+1}|) \ge \frac{2(1-\epsilon)}{3}|(-1)^t - a_t| + \frac{1}{3}|a_t - a_{t+1}|$.
  - Split the $t = 1$ term $\frac{2(1-\epsilon)}{3}|-1 - a_1| = \frac{1-\epsilon}{3}|-1 - a_1| + \frac{1-\epsilon}{3}|-1 - a_1|$. Pairing one copy with $\frac{1-\epsilon}{3}|a_1|$ gives $\frac{1-\epsilon}{3}(|a_1| + |-1 - a_1|) \ge \frac{1-\epsilon}{3}$, and the remaining terms for $t = 1, \dots, n-1$ plus $|(-1)^n - a_n|$ give $n - 1$ full triples $\ge \frac{2(1-\epsilon)}{3}(n - 1)$ exactly as in Case (b). Summing yields
    $$
    S(a_0, \dots, a_n) \ge \frac{1 - \epsilon}{3} + \frac{2(1 - \epsilon)}{3}(n - 1) = \frac{1 - \epsilon}{3}(2n - 1).
    $$
  Taking $\inf_M$ gives $d_{\infty, 1}(X^{(n,\epsilon)}, \mathcal{M}_n) \ge \frac{1-\epsilon}{3}(2n - 1) \Gamma(X^{(n,\epsilon)})$.

Finally, at $n = 1$: the deterministic process $(0, 1)$ has $\Gamma = \mathrm{Osc} = 1$, $d_{\infty, 1} = \frac{1}{2}$ (via $M \equiv \frac{1}{2}$), and $d_{\infty, 1}(X, \mathcal{M}_1(X_0)) = 1$ (since $M_0 = M_1 = 0$ is forced); the random-$X_0$ process $X_0 \sim \mathrm{Unif}\{\pm 1\}, X_1 = -X_0$ (with $\mathcal{F}_1 = \mathcal{F}_0$) has $\Gamma = 1, \mathrm{Osc} = 2$, $d_{\infty, 1} = 1$ (via $M \equiv 0$), and $d_{\infty, 1}(X, \mathcal{M}_1(X_0)) = 2$ (since $M_1 = M_0 = X_0$ is forced, giving $|X_1 - M_1| = 2$ everywhere). Together with Theorem P2-1 (which gives $\Phi_{\mathrm{pin, triv}}(1) \le 1$ since $\mathrm{Osc} = \Gamma$ when $\mathcal{F}_0$ is trivial, and $\Phi_{\mathrm{pin, gen}}(1) \le 2$ since $\mathrm{Osc} \le 2\Gamma$), this proves $\Phi_{\mathrm{triv}}(1) = \Phi_{\mathrm{Osc}}(1) = \frac{1}{2}$, $\Phi_{\mathrm{gen}}(1) = \Phi_{\mathrm{pin, triv}}(1) = 1$, and $\Phi_{\mathrm{pin, gen}}(1) = 2$. $\square$

### Proposition P2-3 (Dual Mechanism: Adapted vs. Non-Adapted Pathwise Total Variation)
Why does $d_{\infty, 1}(X, \mathcal{M}_n) / \Gamma(X)$ grow linearly in $n$ rather than staying $O(1)$? By LP/Hahn–Banach duality on $L^1(\Omega; \ell_\infty(\{0, \dots, n\}))$,
$$
d_{\infty, 1}(X, \mathcal{M}_n(X_0)) = \sup\Big\{\sum_{s=0}^{n-1} \mathbb{E}[C_s \Delta_s] \;\Big|\; W_1, \dots, W_n \in L^\infty(\mathcal{F}_n),\;\; \sum_{t=1}^n |W_t| \le 1 \text{ a.s.},\;\; \mathbb{E}[C_s \mid \mathcal{F}_{s+1}] = \mathbb{E}[C_s \mid \mathcal{F}_s]\Big\},
$$
where $C_s := \sum_{t=s+1}^n W_t$ ($C_n := 0$). Crucially, orthogonality to $\Delta M_s \in \mathcal{F}_{s+1}$ requires only $\mathbb{E}[C_s \mid \mathcal{F}_{s+1}] = \mathbb{E}[C_s \mid \mathcal{F}_s]$—allowing $W_t$ to be **non-adapted**! By contrast, if one restricts $C_s$ to be **adapted** ($C_s \in \mathcal{F}_s$ for all $s$) with pathwise total variation $\sum_{t=1}^n |C_{t-1} - C_t| \le 1$ a.s., then the supremum collapses to **$\le \mathrm{Osc}(X) \le 2\Gamma(X)$ (independent of $n$!)**:

*Proof of Adapted Collapse.* Define the adapted forward variations $U_t := \sum_{s=1}^t (C_s - C_{s-1})_+ \in \mathcal{F}_t$ and $V_t := \sum_{s=1}^t (C_s - C_{s-1})_- \in \mathcal{F}_t$ ($U_0 = V_0 = 0$). Then $C_t = C_0 + U_t - V_t$, and $C_n = 0$ implies $C_0 = V_n - U_n$. Setting $P_t := (C_0)_+ + U_t$ and $Q_t := (C_0)_- + V_t$, we have $0 \le P_t \le \max(U_n, V_n) \le 1$ and $0 \le Q_t \le \max(U_n, V_n) \le 1$ a.s. (if $C_0 \ge 0$, $P_t = V_n - U_n + U_t \le V_n$ and $Q_t = V_t \le V_n$; symmetrically if $C_0 \le 0$). Thus $\hat{A}_t := 1 - P_t$ and $\hat{B}_t := 1 - Q_t$ are adapted, nonincreasing, $[0, 1]$-valued continuation probabilities of randomized stopping times $\tau_{\hat{A}}, \tau_{\hat{B}} \in \mathcal{S}_{\mathrm{all}}^{\mathrm{rand}}$ satisfying $\hat{B}_t - \hat{A}_t = C_t$, hence $\sum_{t=0}^{n-1} \mathbb{E}[C_t \Delta_t] = \mathbb{E}[X_{\tau_{\hat{B}}} - X_{\tau_{\hat{A}}}] \le \mathrm{Osc}(X)$. $\square$

### Remark P2-4 (Exact $\epsilon \to 0$ Caterpillar Limits)
As confirmed independently by exact LP computation in `python/op3_discovery.py` (up to $n = 40$), the exact $\epsilon \to 0$ limits of the caterpillar LPs satisfy the closed forms
$$
\lim_{\epsilon \downarrow 0} \frac{d_{\infty, 1}(X^{(n,\epsilon)}, \mathcal{M}_n)}{\Gamma(X^{(n,\epsilon)})} = \frac{2n}{3} - \frac{5}{18} + \frac{(-1)^{n-1}}{9 \cdot 2^{n-1}} \;\; (n \ge 2), \qquad
\lim_{\epsilon \downarrow 0} \frac{d_{\infty, 1}(X_{\mathrm{start}}^{(n,\epsilon)}, \mathcal{M}_n)}{\mathrm{Osc}(X_{\mathrm{start}}^{(n,\epsilon)})} = \frac{n}{3} + \frac{1}{9} + \frac{(-1)^{n-1}}{9 \cdot 2^n} \;\; (n \ge 1),
$$
giving $\frac{1}{2}, 1, \frac{7}{4}, \frac{19}{8}, \frac{49}{16}, \frac{119}{32}$ for $\Phi_{\mathrm{triv}}$ ($n = 1, \dots, 6$) and $\frac{1}{2}, \frac{3}{4}, \frac{9}{8}, \frac{23}{16}, \frac{57}{32}, \frac{135}{64}$ for $\Phi_{\mathrm{Osc}}$ ($n = 1, \dots, 6$). Even for the uniform fair-coin caterpillar ($\epsilon = 1/2$), Theorem P2-2 already gives $\Phi_{\mathrm{triv}}(n) \ge \frac{2n - 1}{6}$ (and exact LP values $1, \frac{13}{9}, \frac{49}{27}, \frac{181}{81}, \frac{637}{243}$ for $n = 2, \dots, 6$). Determining whether the sharp asymptotic constant $\lim_{n \to \infty} \Phi_{\mathrm{Osc}}(n)/n$ is $\frac{1}{3}$ or lies strictly in $(\frac{1}{3}, \frac{1}{2}]$ remains an intriguing fine-constant question.

---

## 2. OP1: Information-Theoretic Sample Complexity Lower Bounds

Consider black-box i.i.d. trajectory access to an unknown **time-inhomogeneous $M$-state Markov process** $(S_t, X_t)_{t=0}^n$ with $S_t \in [M] := \{0, 1, \dots, M-1\}$ and $X_t = f_t(S_t) \in [-R, R]$ (half-width $R$, diameter $2R$; note that `notes/phase2_positive.md` parameterizes processes in $[a, b]$ with diameter $R_{\mathrm{diam}} := b - a = 2R$, which differs only by a constant factor $4$ in $R^2$). An algorithm observes $N$ i.i.d. full trajectories $D = ((S_0^{(i)}, X_0^{(i)}, \dots, S_n^{(i)}, X_n^{(i)}))_{i=1}^N \sim \mathbb{P}^{\otimes N}$.

### Hard Parametric Family $\mathcal{P}(n, M, R, \Delta)$
Let $n \ge 2$, $M \ge 4$, $R > 0$, and $\Delta \in (0, 1/2]$. Set $M' := M - 3 \ge 1$ and $K := (n - 1) M'$. Partition $[M]$ into:
- state $0$ (`wait`, value $f_t(0) = 0$),
- states $1, \dots, M'$ (`test` states, value $f_t(s) = 0$),
- state $M' + 1$ (`+R` absorbing, value $+R$),
- state $M' + 2$ (`-R` absorbing, value $-R$).

For any parameter vector $\theta = (\theta_{t, s})_{t \in [n-1], s \in [M']} \in \{-1, 0, +1\}^K$, define the Markov law $\mathbb{P}_\theta$:
1. $S_0 = 0$ deterministically ($X_0 = 0$).
2. From `wait` ($S_{t-1} = 0$) at step $t - 1$ ($t \in \{1, \dots, n-1\}$): jump to $S_t = s \in \{1, \dots, M'\}$ with probability $\frac{1}{(n - t) M'}$ each, and stay in `wait` ($S_t = 0$) with probability $1 - \frac{1}{n - t}$. (At $t = n - 1$, $1 - \frac{1}{1} = 0$, so every trajectory enters the test layer at some unique time $J \in \{1, \dots, n-1\}$ and state $S_J \in \{1, \dots, M'\}$.)
3. From test state $S_t = s$ ($t \in \{1, \dots, n-1\}, s \in \{1, \dots, M'\}$): transition to absorbing state $+R$ with probability $\frac{1 + \theta_{t, s}\Delta}{2}$ and to absorbing state $-R$ with probability $\frac{1 - \theta_{t, s}\Delta}{2}$.
4. Absorbing states $\pm R$ remain constant for all remaining times $u \ge t + 1$.

**Exact cell occupancy**: By telescoping, the probability of remaining in `wait` through time $t - 1$ is $\prod_{r=1}^{t-1} \frac{n - r - 1}{n - r} = \frac{n - t}{n - 1}$, so every test cell $(t, s)$ is visited with **exact uniform probability**
$$
\mathbb{P}_\theta(S_t = s) = \frac{n - t}{n - 1} \cdot \frac{1}{(n - t) M'} = \frac{1}{(n - 1) M'} = \frac{1}{K} \qquad \forall t \in \{1, \dots, n-1\},\; \forall s \in \{1, \dots, M'\}.
$$

### Theorem P2-5 (Minimax Sample Complexity Lower Bound for Finding an $\varepsilon$-Optimal Stopping Time)
Let $n \ge 2$, $M \ge 4$, $R > 0$, and $\varepsilon \in (0, R/8]$. For **any** algorithm mapping $N$ i.i.d. trajectories $D \sim \mathbb{P}^{\otimes N}$ to a (possibly history-dependent and randomized) stopping time $\widehat{T}_D \in \mathcal{S}_{\mathrm{all}}^{\mathrm{rand}}$: if
$$
\sup_{\mathbb{P}} \mathbb{E}_{D \sim \mathbb{P}^{\otimes N}}\Big[\sup_{T \in \mathcal{S}_{\mathrm{all}}} \mathbb{E}_{\mathbb{P}}[X_T] - \mathbb{E}_{\mathbb{P}}[X_{\widehat{T}_D} \mid D]\Big] \le \varepsilon,
$$
where the supremum is over all time-inhomogeneous $M$-state Markov processes bounded in $[-R, R]$, then necessarily
$$
N \;\ge\; \frac{(n - 1)(M - 3) R^2}{96 \, \varepsilon^2} \;=\; \Omega\left(\frac{n M R^2}{\varepsilon^2}\right).
$$
*(For time-homogeneous $M$-state Markov processes, setting $n = 2$ gives $N \ge \frac{(M - 3) R^2}{96\,\varepsilon^2} = \Omega\big(\frac{M R^2}{\varepsilon^2}\big)$.)*

*Proof.* Set $\Delta := \frac{4\varepsilon}{R} \in (0, 1/2]$ and restrict to the hypercube $\{\mathbb{P}_\theta : \theta \in \{-1, +1\}^K\} \subseteq \mathcal{P}(n, M, R, \Delta)$.

1. **Exact Suboptimality Identity**: On $\mathbb{P}_\theta$, every absorbing state has zero future drift, every test cell $(t, s)$ has value $0$ and continuation expectation $R \theta_{t, s} \Delta$, and `wait` has value $0$ and nonnegative continuation value. Thus the optimal Snell value is
   $$
   V_0^*(\theta) := \sup_{T \in \mathcal{S}_{\mathrm{all}}} \mathbb{E}_\theta[X_T] = \frac{R \Delta}{K} \sum_{j=1}^K \mathbf{1}_{\{\theta_j = +1\}}.
   $$
   For any (possibly randomized, history-dependent) stopping time $\widehat{T}_D$, let $\widehat{p}_j(D) := \mathbb{P}_\theta(\widehat{T}_D > t \mid S_t = s, D) \in [0, 1]$ for $j = (t, s)$ (note that the event $\{S_t = s\}$ uniquely specifies the history $(0, \dots, 0, s)$, so $\widehat{p}_j(D)$ depends only on $D$ and the policy $\widehat{T}_D$, not on $\theta$). Since $X = 0$ on `wait` and on test states and $X$ is constant after $t + 1$,
   $$
   \mathbb{E}_\theta[X_{\widehat{T}_D} \mid D] = \frac{R \Delta}{K} \sum_{j=1}^K \widehat{p}_j(D) \theta_j.
   $$
   Inspecting $\theta_j = +1$ (gives $1 - \widehat{p}_j$) and $\theta_j = -1$ (gives $\widehat{p}_j$) yields the **exact identity**
   $$
   V_0^*(\theta) - \mathbb{E}_\theta[X_{\widehat{T}_D} \mid D] = \frac{R \Delta}{K} \sum_{j=1}^K \big|\widehat{p}_j(D) - \mathbf{1}_{\{\theta_j = +1\}}\big|.
   $$

2. **Assouad's Lemma + Pinsker**: For each $j \in [K]$ and $\theta \in \{-1, +1\}^K$, let $\theta^{\oplus j}$ agree with $\theta$ except at coordinate $j$ (where $\theta_j^{\oplus j} = -\theta_j$). For any pair with $\theta_j = +1, \theta_j^{\oplus j} = -1$, since $\widehat{p}_j(D) \in [0, 1]$,
   $$
   \mathbb{E}_{\theta}[1 - \widehat{p}_j(D)] + \mathbb{E}_{\theta^{\oplus j}}[\widehat{p}_j(D)] = 1 - \big(\mathbb{E}_{\theta}[\widehat{p}_j(D)] - \mathbb{E}_{\theta^{\oplus j}}[\widehat{p}_j(D)]\big) \ge 1 - \mathrm{TV}\big(\mathbb{P}_\theta^{\otimes N}, \mathbb{P}_{\theta^{\oplus j}}^{\otimes N}\big).
   $$
   By Pinsker's inequality, tensorization of KL divergence, and the fact that $\mathbb{P}_\theta$ and $\mathbb{P}_{\theta^{\oplus j}}$ are identical unless the single trajectory visits cell $j$ (probability $1/K$),
   $$
   \mathrm{KL}\big(\mathbb{P}_\theta^{\otimes N} \,\big\|\, \mathbb{P}_{\theta^{\oplus j}}^{\otimes N}\big)
   = \frac{N}{K} \, \mathrm{KL}\Big(\mathrm{Bern}\Big(\frac{1+\Delta}{2}\Big) \,\Big\|\, \mathrm{Bern}\Big(\frac{1-\Delta}{2}\Big)\Big)
   = \frac{N}{K} \, \Delta \ln\frac{1 + \Delta}{1 - \Delta}.
   $$
   For $\Delta \in (0, 1/2]$, Taylor expansion yields $\ln\frac{1+\Delta}{1-\Delta} = 2\sum_{r=0}^\infty \frac{\Delta^{2r+1}}{2r+1} \le 2\Delta\big(1 + \frac{1}{3}\sum_{r=1}^\infty 4^{-r}\big) = \frac{20}{9}\Delta < 3\Delta$, hence $\mathrm{KL}(\mathbb{P}_\theta^{\otimes N} \| \mathbb{P}_{\theta^{\oplus j}}^{\otimes N}) \le \frac{3 N \Delta^2}{K}$ and $\mathrm{TV}(\mathbb{P}_\theta^{\otimes N}, \mathbb{P}_{\theta^{\oplus j}}^{\otimes N}) \le \sqrt{\frac{3 N \Delta^2}{2 K}}$.

   Averaging the exact suboptimality identity over $\theta \leftarrow \mathrm{Unif}\{-1, +1\}^K$ and pairing $(\theta, \theta^{\oplus j})$ for each $j \in [K]$ yields
   $$
   \sup_{\theta \in \{-1,+1\}^K} \mathbb{E}_\theta\Big[V_0^*(\theta) - \mathbb{E}_\theta[X_{\widehat{T}_D} \mid D]\Big]
   \ge \frac{R \Delta}{2} \left(1 - \sqrt{\frac{3 N \Delta^2}{2 K}}\right).
   $$
   If $N < \frac{K}{6 \Delta^2} = \frac{(n-1)(M-3) R^2}{96\,\varepsilon^2}$, then $\sqrt{\frac{3 N \Delta^2}{2 K}} < \frac{1}{2}$, so the worst-case expected suboptimality exceeds $\frac{R\Delta}{4} = \varepsilon$. $\square$

### Theorem P2-6 (Minimax Sample Complexity Lower Bound for Non-Constructive Martingale Testing)
Let $n \ge 2$, $M \ge 4$, $R > 0$, and $\varepsilon \in (0, R/4]$. Any hypothesis test $\psi : D \mapsto \{0, 1\}$ distinguishing exact martingales ($H_0: \Gamma(X) = 0$) from $\varepsilon$-non-martingales ($H_1: \Gamma(X) \ge \varepsilon$) over time-inhomogeneous $M$-state Markov processes in $[-R, R]$ with sum of Type I and Type II errors at most $1/3$ must use
$$
N \;\ge\; \frac{\sqrt{2(n - 1)(M - 3)}\, R^2}{4 \, \varepsilon^2} \;=\; \Omega\left(\frac{\sqrt{n M}\, R^2}{\varepsilon^2}\right)
$$
trajectories.

*Proof.* Set $\Delta := \frac{2\varepsilon}{R} \in (0, 1/2]$ and consider the family $\mathcal{P}(n, M, R, \Delta)$ with $K = (n-1)(M-3)$:
- Under $H_0$: $\mathbb{P}_0$ ($\theta = 0$), which is an **exact martingale** ($\Gamma(X) = 0$).
- Under $H_1$: the uniform mixture $\mathbb{P}_{\mathrm{mix}} := 2^{-K}\sum_{\theta \in \{-1, +1\}^K} \mathbb{P}_\theta^{\otimes N}$. For *every* $\theta \in \{-1, +1\}^K$, letting $K_+ := |\{j : \theta_j = +1\}|$ and $K_- := K - K_+$, we have $\sup_T \mathbb{E}_\theta[X_T] = \frac{K_+}{K} R\Delta$ and $\inf_T \mathbb{E}_\theta[X_T] = -\frac{K_-}{K} R\Delta$, so
  $$
  \Gamma(X_\theta) = \max\Big(\frac{K_+}{K}, \frac{K_-}{K}\Big) R\Delta \ge \frac{1}{2} R\Delta = \varepsilon.
  $$

Each trajectory $x^{(i)}$ is summarized by the visited cell $J_i \in [K]$ and terminal sign $Y_i \in \{-1, +1\}$ (under $\mathbb{P}_0$, $(J_i, Y_i)$ are i.i.d. uniform on $[K] \times \{-1, +1\}$). The likelihood ratio is $\frac{d\mathbb{P}_\theta^{\otimes N}}{d\mathbb{P}_0^{\otimes N}}(D) = \prod_{i=1}^N (1 + \theta_{J_i} Y_i \Delta)$. By Ingster's second-moment identity with independent $\theta, \theta' \leftarrow \mathrm{Unif}\{-1, +1\}^K$ and $\sigma_j := \theta_j \theta'_j \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Unif}\{-1, +1\}$,
$$
1 + \chi^2(\mathbb{P}_{\mathrm{mix}} \| \mathbb{P}_0^{\otimes N})
= \mathbb{E}_{\theta, \theta'}\Big[\Big(\mathbb{E}_{(J, Y) \sim \mathbb{P}_0}\big[(1 + \theta_J Y \Delta)(1 + \theta'_J Y \Delta)\big]\Big)^N\Big]
= \mathbb{E}_{\sigma}\left[\left(1 + \frac{\Delta^2}{K}\sum_{j=1}^K \sigma_j\right)^N\right].
$$
Because $\Delta \le \frac{1}{2}$ and $|\frac{1}{K}\sum_{j=1}^K \sigma_j| \le 1$, we have $1 + \frac{\Delta^2}{K}\sum_{j=1}^K \sigma_j \ge 1 - \Delta^2 \ge \frac{3}{4} > 0$, so raising the inequality $1 + u \le e^u$ ($u \in \mathbb{R}$) to the $N$-th power is valid and yields, together with $\mathbb{E}[e^{t \sigma_j}] = \cosh(t) \le e^{t^2 / 2}$,
$$
1 + \chi^2(\mathbb{P}_{\mathrm{mix}} \| \mathbb{P}_0^{\otimes N})
\le \mathbb{E}_{\sigma}\Big[\exp\Big(\frac{N \Delta^2}{K} \sum_{j=1}^K \sigma_j\Big)\Big]
= \Big(\cosh\Big(\frac{N \Delta^2}{K}\Big)\Big)^K
\le \exp\left(\frac{N^2 \Delta^4}{2 K}\right).
$$
By Le Cam's inequality and $\mathrm{TV} \le \frac{1}{2}\sqrt{\chi^2}$,
$$
\mathbb{P}_0^{\otimes N}(\psi = 1) + \sup_{\theta \in \{-1,+1\}^K} \mathbb{P}_\theta^{\otimes N}(\psi = 0)
\ge 1 - \mathrm{TV}(\mathbb{P}_{\mathrm{mix}}, \mathbb{P}_0^{\otimes N})
\ge 1 - \frac{1}{2}\sqrt{\exp\left(\frac{N^2 \Delta^4}{2 K}\right) - 1}.
$$
For this error sum to be $\le 1/3$, we require $\frac{1}{2}\sqrt{\exp(N^2 \Delta^4 / (2K)) - 1} \ge \frac{2}{3}$, i.e., $\frac{N^2 \Delta^4}{2 K} \ge \ln\frac{25}{9} > 1$, which gives $N \ge \frac{\sqrt{2K}}{\Delta^2} = \frac{\sqrt{2(n-1)(M-3)}\, R^2}{4\,\varepsilon^2}$. $\square$

> **Remark (Why $\Omega(n M R^2 / \varepsilon^2)$ Is the True Minimax Rate)**: Unlike general episodic MDPs with per-step rewards in $[-R, R]$ (total return in $[-nR, nR]$, where minimax sample complexity scales as $\Omega(n^3 M R^2 / \varepsilon^2)$), optimal stopping collects a *single* terminal reward $X_T \in [-R, R]$ independent of $n$. By the Law of Total Variance for bounded-return MDPs, $\sum_{t=0}^{n-1} \mathbb{E}[\mathbf{1}_{\{T > t\}} \mathrm{Var}(V_{t+1}^*(S_{t+1}) \mid S_t)] \le \mathrm{Var}(V_T^*(S_T)) \le R^2$, so variance-aware model-based DP matches $\tilde{\Theta}(n M R^2 / \varepsilon^2)$ up to logarithmic factors (and $\Omega(n^2 M R^2 / \varepsilon^2)$ cannot hold information-theoretically). Theorem P2-5 and Theorem P2-6 also expose an exact $\sqrt{nM}$ statistical separation between *testing* MPP ($\Omega(\sqrt{nM}R^2/\varepsilon^2)$) and *finding* an exploiting stopping time ($\Omega(nMR^2/\varepsilon^2)$).

---

## 3. OP2: Boundedness Blow-Up Counterexamples for Dense-Martingale Duality

In finite-horizon Dense-Martingale Duality (OP2), one asks when a $[-1, 1]$-bounded $(\mathcal{S}, \varepsilon)$-MPP $X$ admits a $[-B, B]$-bounded true martingale $M \in \mathcal{M}_n$ that is $\varepsilon$-indistinguishable from $X$ on a class of bounded linear or pathwise tests. We prove two sharp obstructions showing why the bound $B$ cannot in general remain $O(1)$ (let alone $B = 1$).

### Theorem P2-7 (Non-Peacock Obstruction: Impossibility for Every $B < \infty$)
Consider the horizon-$3$, $[-1, 1]$-bounded 2-path process $X^{(\delta)}$ from Theorem S1c ($\delta \in (0, 1)$, canonical $\delta = 1/2$):
$$
(X_0, X_1, X_2, X_3) =
\begin{cases}
(0,\; +1,\; +\delta,\; +1) & \text{w.p. } 1/2, \\
(0,\; -1,\; -\delta,\; -1) & \text{w.p. } 1/2.
\end{cases}
$$
Although $X^{(\delta)}$ is bounded in $[-1, 1]$ and is an **exact $(\mathcal{S}_{\mathrm{det}} \cup \mathcal{S}_{\mathrm{int}}, 0)$-MPP**, there does **not** exist *any* true martingale $M = (M_0, M_1, M_2, M_3)$—on *any* probability space and with *any* bound $B < \infty$ (even unbounded $L^1$ martingales!)—that matches $X^{(\delta)}$ to within $\varepsilon < \frac{1 - \delta}{2}$ on the two $1$-Lipschitz tests $h_1(x) := |x_1|$ and $h_2(x) := |x_2|$ (which take values in $[0, 1]$ on $[-1, 1]^4$).

*Proof.* For any true martingale $M$, convexity of $|\cdot|$ and Jensen's inequality imply $\mathbb{E}[|M_2|] \ge \mathbb{E}[|M_1|]$. Meanwhile, $\mathbb{E}[|X_1^{(\delta)}|] = 1$ and $\mathbb{E}[|X_2^{(\delta)}|] = \delta$. Hence for any true martingale $M$,
$$
\max\Big(\big|\mathbb{E}[|M_1|] - \mathbb{E}[|X_1^{(\delta)}|]\big|,\; \big|\mathbb{E}[|M_2|] - \mathbb{E}[|X_2^{(\delta)}|]\big|\Big)
\ge \frac{1}{2}\big((1 - \mathbb{E}[|M_1|]) + (\mathbb{E}[|M_2|] - \delta)\big)
\ge \frac{1 - \delta}{2}. \qquad \square
$$

### Theorem P2-8 (Arbitrary Blow-Up $B \ge \frac{2}{\eta} - 3 \to \infty$ Even for an Exact Peacock & 1-Step Markov Martingale)
For any rational parameter $\eta \in (0, 1/4]$ (canonical exact instance: $\eta = 1/10$), consider the 6-path $[-1, 1]$-bounded process $Y^{(\eta)} = (Y_0, Y_1, Y_2, Y_3)$ at horizon $n = 3$:
$$
\begin{aligned}
\omega_{1a} &: (0,\; +\eta,\; +\tfrac{1}{2},\; +1) \quad \text{w.p. } \tfrac{3}{4}\eta, \qquad &
\omega_{4a} &: (0,\; -\eta,\; -\tfrac{1}{2},\; -1) \quad \text{w.p. } \tfrac{3}{4}\eta, \\
\omega_{1b} &: (0,\; +\eta,\; +\tfrac{1}{2},\; -1) \quad \text{w.p. } \tfrac{1}{4}\eta, \qquad &
\omega_{4b} &: (0,\; -\eta,\; -\tfrac{1}{2},\; +1) \quad \text{w.p. } \tfrac{1}{4}\eta, \\
\omega_2 &: (0,\; +\eta,\; 0,\; +1) \quad \text{w.p. } \tfrac{1 - 2\eta}{2}, \qquad &
\omega_3 &: (0,\; -\eta,\; 0,\; -1) \quad \text{w.p. } \tfrac{1 - 2\eta}{2}.
\end{aligned}
$$
Then:
1. $Y^{(\eta)}$ is bounded in $[-1, 1]$, is an **exact $(\mathcal{S}_{1\text{-probe}}, 0)$-MPP** ($\mathbb{E}[Y_{t+1} \mid Y_t] = Y_t$ for all $t \in \{0, 1, 2\}$), and is an **exact peacock** (its 1D marginals are realized by a $[-1, 1]$-bounded Markov martingale).
2. **Exact Unbounded Matching Martingale**: On the same 6-path filtered space $(\Omega, (\mathcal{F}_t^Y), \mathbb{P})$, there **exists** a true $(\mathcal{F}_t^Y)$-martingale $M^* \in \mathcal{M}_3$ with $\|M^*\|_\infty = \frac{2}{\eta} - 3$ that matches $Y^{(\eta)}$ **identically ($\varepsilon = 0$)** on *both* the same-space linear tests in Part (3) *and* the distribution-level path tests in Part (4):
   $$
   \begin{aligned}
   M_0^* &= 0, \qquad M_1^*(\omega_{1a,1b,2}) = +\eta, \qquad M_1^*(\omega_{3,4a,4b}) = -\eta, \\
   M_2^*(\omega_{1a,1b}) &= \tfrac{3}{2} - \tfrac{1}{2\eta}, \qquad M_2^*(\omega_2) = +1, \qquad M_2^*(\omega_3) = -1, \qquad M_2^*(\omega_{4a,4b}) = \tfrac{1}{2\eta} - \tfrac{3}{2}, \\
   M_3^*(\omega_{1a}) &= M_3^*(\omega_2) = +1, \qquad M_3^*(\omega_{1b}) = 3 - \tfrac{2}{\eta}, \qquad M_3^*(\omega_{4a}) = M_3^*(\omega_3) = -1, \qquad M_3^*(\omega_{4b}) = \tfrac{2}{\eta} - 3.
   \end{aligned}
   $$
3. **Same-Space Linear-Test Blow-Up**: Define the two $\{0, 1\}$-bounded linear tests $W^{(1)} := (0, \mathbf{1}_{\{\omega_{1a}, \omega_{1b}, \omega_2\}}, 0, 0)$ and $W^{(2)} := (0, 0, 0, \mathbf{1}_{\{\omega_{1a}, \omega_2\}})$. For any $\varepsilon \ge 0$, **every** true $(\mathcal{F}_t^Y)$-martingale $M \in \mathcal{M}_3$ on the same filtered space satisfying $|\mathbb{E}[\sum_t W_t^{(j)}(M_t - Y_t^{(\eta)})]| \le \varepsilon$ ($j = 1, 2$) must satisfy
   $$
   \|M\|_\infty \;\ge\; |M_3(\omega_{1b})| \;\ge\; \frac{2 - 3\eta - 8\varepsilon}{\eta} \xrightarrow{\eta \downarrow 0} +\infty \qquad (\text{for any fixed } \varepsilon < \tfrac{1}{4}).
   $$
   At $\varepsilon = 0$, this matches $\|M^*\|_\infty = \frac{2}{\eta} - 3$ with **exact equality**.
4. **Arbitrary-Space (Distribution-Level) Path-Test Blow-Up**: Define the two $\{0, 1\}$-valued bounded path tests (bounded in $[0, 1]$ on all of $\mathbb{R}^4$!)
   $$
   h_1(y) := \mathbf{1}_{\{y_1 = +\eta\}}, \qquad h_2(y) := \mathbf{1}_{\{y_1 = +\eta,\, y_3 = +1\}}.
   $$
   For any $\varepsilon \ge 0$ with $3\eta + 4(1+\eta)\varepsilon < 2$, **every** true martingale $M = (M_0, M_1, M_2, M_3)$—on *any* probability space—satisfying $|\mathbb{E}[h_j(M)] - \mathbb{E}[h_j(Y^{(\eta)})]| \le \varepsilon$ for $j = 1, 2$ must satisfy
   $$
   \|M_3\|_\infty \;\ge\; \frac{2 - 3\eta - 4(1 + \eta)\varepsilon}{\eta + 8\varepsilon}.
   $$
   In particular, for exact matching ($\varepsilon = 0$), $\|M_3\|_\infty \ge \frac{2}{\eta} - 3 \to \infty$ as $\eta \downarrow 0$ (attained with **exact equality** by $M^*$; e.g., at $\eta = 1/10$, $B \ge 17 = \|M^*\|_\infty$); and for approximate matching with $\eta \le \varepsilon$, $\|M_3\|_\infty = \Omega(1/\varepsilon)$.

*Proof.*
(1) Check total probability: $\frac{3}{4}\eta + \frac{1}{4}\eta + \frac{1-2\eta}{2} = \frac{1}{2}$ on each side (sum $= 1$). Check $\mathbb{E}[Y_{t+1} \mid Y_t = x] = x$:
- $t = 0, x = 0$: $\frac{1}{2}(\eta) + \frac{1}{2}(-\eta) = 0$.
- $t = 1, x = +\eta$: $2\eta(\frac{1}{2}) + (1 - 2\eta)(0) = +\eta$ (symmetrically at $-\eta$).
- $t = 2, x = +\frac{1}{2}$: $\frac{3}{4}(+1) + \frac{1}{4}(-1) = +\frac{1}{2}$ (symmetrically at $-\frac{1}{2}$); $x = 0$: $\frac{1}{2}(+1) + \frac{1}{2}(-1) = 0$.
By Lemma 0.2 of `separation_theory.md`, $Y^{(\eta)}$ is an exact peacock.

(2) Check the martingale property of $M^*$ in $(\mathcal{F}_t^Y)$:
- At $t = 0$: $\frac{1}{2}(\eta) + \frac{1}{2}(-\eta) = 0 = M_0^*$.
- At $t = 1$ on $\{\omega_{1a}, \omega_{1b}, \omega_2\}$: $2\eta\big(\frac{3}{2} - \frac{1}{2\eta}\big) + (1 - 2\eta)(+1) = (3\eta - 1) + (1 - 2\eta) = \eta = M_1^*$ (symmetrically on the negative branch).
- At $t = 2$ on $\{\omega_{1a}, \omega_{1b}\}$: $\frac{3}{4}(+1) + \frac{1}{4}\big(3 - \frac{2}{\eta}\big) = \frac{3}{2} - \frac{1}{2\eta} = M_2^*$ (symmetrically on $\{\omega_{4a}, \omega_{4b}\}$); on $\omega_2, \omega_3$, $M_3^* = M_2^*$.
Since $\eta \le \frac{1}{4}$, $\frac{2}{\eta} - 3 \ge 5 > \frac{1}{2\eta} - \frac{3}{2} > 1 > \eta$, so $\|M^*\|_\infty = \frac{2}{\eta} - 3$. Moreover, $M_1^* = Y_1^{(\eta)}$ everywhere, and $M_3^*(\omega_{1b}) = 3 - \frac{2}{\eta} \le -5 \ne +1$, so $\{M_1^* = +\eta\} = \{\omega_{1a}, \omega_{1b}, \omega_2\}$ and $\{M_1^* = +\eta, M_3^* = +1\} = \{\omega_{1a}, \omega_2\}$, matching both $W^{(1)}, W^{(2)}$ and $h_1, h_2$ identically!

(3) Note $\mathbb{E}[\mathbf{1}_{\{\omega_{1a}, \omega_{1b}, \omega_2\}} Y_1^{(\eta)}] = \frac{\eta}{2}$ and $\mathbb{E}[\mathbf{1}_{\{\omega_{1a}, \omega_2\}} Y_3^{(\eta)}] = \frac{3}{4}\eta + \frac{1 - 2\eta}{2} = \frac{1}{2} - \frac{\eta}{4}$. For any $M \in \mathcal{M}_3$, the martingale property on $\{\omega_{1a}, \omega_{1b}, \omega_2\} \in \mathcal{F}_1^Y$ gives
$$
\frac{\eta}{4} M_3(\omega_{1b})
= \mathbb{E}[\mathbf{1}_{\{\omega_{1b}\}} M_3]
= \mathbb{E}[\mathbf{1}_{\{\omega_{1a}, \omega_{1b}, \omega_2\}} M_1] - \mathbb{E}[\mathbf{1}_{\{\omega_{1a}, \omega_2\}} M_3]
\le \Big(\frac{\eta}{2} + \varepsilon\Big) - \Big(\frac{1}{2} - \frac{\eta}{4} - \varepsilon\Big)
= -\frac{2 - 3\eta - 8\varepsilon}{4}.
$$
Dividing by $\eta / 4$ gives $M_3(\omega_{1b}) \le -\frac{2 - 3\eta - 8\varepsilon}{\eta}$, hence $\|M\|_\infty \ge |M_3(\omega_{1b})| \ge \frac{2 - 3\eta - 8\varepsilon}{\eta}$.

(4) For $Y^{(\eta)}$, $\mathbb{E}[h_1(Y^{(\eta)})] = \frac{1}{2}$ and $\mathbb{E}[h_2(Y^{(\eta)})] = \frac{1}{2} - \frac{\eta}{4}$. Let $M$ be any true martingale on any probability space matching $h_1, h_2$ within $\varepsilon$. Since $\{M_1 = +\eta\} \in \mathcal{F}_1^M$,
$$
\mathbb{E}\big[M_3 \mathbf{1}_{\{M_1 = +\eta\}}\big] = \mathbb{E}\big[M_1 \mathbf{1}_{\{M_1 = +\eta\}}\big] = \eta \, \mathbb{P}(M_1 = +\eta) \le \eta\Big(\frac{1}{2} + \varepsilon\Big).
$$
Partition $\{M_1 = +\eta\}$ into $A := \{M_1 = +\eta,\, M_3 = +1\}$ and $E := \{M_1 = +\eta,\, M_3 \ne +1\}$. Since $M_3 = +1$ on $A$, we have $\mathbb{E}[M_3 \mathbf{1}_A] = \mathbb{P}(A) = \mathbb{E}[h_2(M)] \ge \frac{1}{2} - \frac{\eta}{4} - \varepsilon$, and therefore:
- $\mathbb{E}[M_3 \mathbf{1}_E] = \mathbb{E}[M_3 \mathbf{1}_{\{M_1 = +\eta\}}] - \mathbb{P}(A) \le \eta(\frac{1}{2} + \varepsilon) - (\frac{1}{2} - \frac{\eta}{4} - \varepsilon) = -\frac{2 - 3\eta - 4(1+\eta)\varepsilon}{4} < 0$;
- $\mathbb{P}(E) = \mathbb{E}[h_1(M)] - \mathbb{E}[h_2(M)] \le (\frac{1}{2} + \varepsilon) - (\frac{1}{2} - \frac{\eta}{4} - \varepsilon) = \frac{\eta + 8\varepsilon}{4}$.

Since $\mathbb{E}[M_3 \mathbf{1}_E] < 0$, necessarily $\mathbb{P}(E) > 0$, whence
$$
\|M_3\|_\infty \ge \frac{|\mathbb{E}[M_3 \mathbf{1}_E]|}{\mathbb{P}(E)} \ge \frac{(2 - 3\eta - 4(1+\eta)\varepsilon)/4}{(\eta + 8\varepsilon)/4} = \frac{2 - 3\eta - 4(1+\eta)\varepsilon}{\eta + 8\varepsilon}. \qquad \square
$$

> **Takeaway for OP2**: Dense-Martingale Duality **genuinely requires** either (i) a boundedness overhead $B \gg 1$ (scaling inversely with event probabilities / tolerance $\varepsilon$), or (ii) restricting the test class $\mathcal{W}$ to martingale-compatible / convex-order-preserving functionals whose dual norm on $\mathcal{M}_n(1)$ stays bounded away from $0$.

---

## 4. Exact Rational Verification Catalog (For Python & Lean 4)

| ID | Theorem | Parameters | Exact Specification | Target Verified Property |
| :--- | :--- | :--- | :--- | :--- |
| **P2-OP3a** | Thm. P2-2(a) | $n \ge 2$, $\epsilon \in (0, 1) \cap \mathbb{Q}$ (e.g. $\epsilon = \frac{1}{2}, \frac{1}{4}, \frac{1}{10}$) | $(n+1)$-leaf caterpillar: $X_0 = 0$, $X_t(E_t) = (-1)^t \epsilon^{n-t}$ ($1 \le t \le n$), $X(d_{t+1}) = 0$ | $\Gamma = \epsilon^n$, $\mathrm{Osc} = 2\epsilon^n$, $\frac{d_{\infty, 1}}{\Gamma} \in \big[\frac{1-\epsilon}{3}(2n-1),\, n\big]$ |
| **P2-OP3b** | Thm. P2-2(b) | $n \ge 1$, $\epsilon \in (0, 1) \cap \mathbb{Q}$ | $X_t(E_t) = (-1)^t \epsilon^{n-t}$ ($0 \le t \le n$), $X(d_{t+1}) = 0$ | $\mathrm{Osc} = 2\epsilon^n$, $\frac{d_{\infty, 1}}{\mathrm{Osc}} \in \big[\frac{1-\epsilon}{3}n,\, \frac{n}{2}\big]$ |
| **P2-OP1** | Thms. P2-5/6 | $n \ge 2, M \ge 4, R > 0$ | $K = (n-1)(M-3)$-cell `wait`/test/$\pm R$ Markov chain, exact occupancy $\frac{1}{K}$ per cell | Exact finding LB $\frac{K R^2}{96\varepsilon^2}$; testing LB $\frac{\sqrt{2K} R^2}{4\varepsilon^2}$ |
| **P2-OP2a** | Thm. P2-7 | $n = 3$, $\delta = \frac{1}{2}$ | $\frac{1}{2}:(0, 1, \frac{1}{2}, 1)$, $\frac{1}{2}:(0, -1, -\frac{1}{2}, -1)$ | Exact $(\mathcal{S}_{\mathrm{det}} \cup \mathcal{S}_{\mathrm{int}}, 0)$-MPP; no martingale (any $B$) within $<\frac{1}{4}$ on $\{|X_1|, |X_2|\}$ |
| **P2-OP2b** | Thm. P2-8 | $n = 3$, $\eta = \frac{1}{10}$ | 6 paths: $\frac{3}{40}:(0, \frac{1}{10}, \frac{1}{2}, 1)$, $\frac{1}{40}:(0, \frac{1}{10}, \frac{1}{2}, -1)$, $\frac{2}{5}:(0, \frac{1}{10}, 0, 1)$, plus symmetric negative side | Exact 1-step Markov & Peacock; exact matching $M^*$ has $\|M^*\|_\infty = 17$; every matching $M$ (same or any space) has $\|M\|_\infty \ge 17$ |
