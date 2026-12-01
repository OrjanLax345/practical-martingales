# Separation, Lower Bound, and Impossibility Theory for Martingales for Practical Purposes (MPP)

This document establishes sharp separation, lower bound, distance-to-martingale, drift-ratio, and computational hardness theorems delineating the mathematical boundaries of David Aldous's *"Martingale, for practical purposes"* (MPP) problem. Every finite counterexample is specified with exact rational probabilities and values in $[-1, 1]$ so that it can be independently checked in exact rational arithmetic (Python `fractions.Fraction`) and formalized in Lean 4.

---

## 0. Setup, Stopping-Time Classes, and Preliminary Lemmas

Let $n \ge 1$ be a finite horizon and let $X = (X_0, X_1, \dots, X_n)$ be a bounded discrete-time process taking values in $[-1, 1]$ on a finite probability space $(\Omega, \mathcal{F}, \mathbb{P})$ equipped with a filtration $(\mathcal{F}_t)_{t=0}^n$. Unless explicitly stated otherwise, $(\mathcal{F}_t)_{t=0}^n$ is the **natural filtration** $\mathcal{F}_t := \sigma(X_0, \dots, X_t)$. Let $\Delta_t := X_{t+1} - X_t$ and $d_t := \mathbb{E}[\Delta_t \mid \mathcal{F}_t]$ for $t \in \{0, \dots, n-1\}$.

- A **(deterministic) stopping time** is a random variable $\tau : \Omega \to \{0, 1, \dots, n\}$ with $\{\tau \le t\} \in \mathcal{F}_t$ for all $t \in \{0, \dots, n\}$ (equivalently $\{\tau > t\} \in \mathcal{F}_t$). Denote the set of all $(\mathcal{F}_t)$-stopping times by $\mathcal{S}_{\mathrm{all}}$.
- A **randomized stopping time** adapted to $(\mathcal{F}_t)$ is a stopping time on an enlarged filtration $(\mathcal{F}_t \vee \mathcal{R}_t)$ where the external randomization $(\mathcal{R}_t)$ is independent of $X$ (equivalently, specified by $\mathcal{F}_t$-measurable continuation probabilities $p_t := \mathbb{P}(\tau > t \mid \mathcal{F}_t) \in [0, 1]$ satisfying $1 \ge p_0 \ge p_1 \ge \dots \ge p_{n-1} \ge 0$). Denote this class by $\mathcal{S}_{\mathrm{all}}^{\mathrm{rand}}$.
- For a class $\mathcal{S}$ of stopping times and $\varepsilon \ge 0$, $X$ is an **$({\mathcal{S}}, \varepsilon)$-Practical Martingale** ($(\mathcal{S}, \varepsilon)$-MPP) if
  $$
  \sup_{\tau \in \mathcal{S}} \big|\mathbb{E}[X_\tau] - \mathbb{E}[X_0]\big| \le \varepsilon.
  $$
  Define the **two-sided** and **one-sided** optional stopping gaps and the **oscillation**:
  $$
  G_{\mathrm{two}}(X) := \sup_{\tau \in \mathcal{S}_{\mathrm{all}}} \big|\mathbb{E}[X_\tau] - \mathbb{E}[X_0]\big|, \qquad
  G_{\mathrm{one}}(X) := \sup_{\tau \in \mathcal{S}_{\mathrm{all}}} \big(\mathbb{E}[X_\tau] - \mathbb{E}[X_0]\big), \qquad
  \mathrm{Osc}(X) := \sup_{\tau \in \mathcal{S}_{\mathrm{all}}} \mathbb{E}[X_\tau] - \inf_{\tau \in \mathcal{S}_{\mathrm{all}}} \mathbb{E}[X_\tau].
  $$

### Stopping-Time Classes Considered

We distinguish carefully between the following natural subclasses of $\mathcal{S}_{\mathrm{all}}$ (with convention $\inf \emptyset = +\infty$, so $\inf\{\cdots\} \wedge n \in \{0, \dots, n\}$):

1. **Deterministic times**: $\mathcal{S}_{\mathrm{det}} := \{\tau \equiv t : t \in \{0, \dots, n\}\}$.
2. **One-sided threshold hitting times** (both closed and open):
   $$
   \mathcal{S}_{\mathrm{thresh}} := \big\{\tau_a^{\ge}, \tau_a^{>}, \tau_b^{\le}, \tau_b^{<} : a, b \in \mathbb{R}\big\},
   $$
   where $\tau_a^{\ge} := \inf\{t : X_t \ge a\} \wedge n$, $\tau_a^{>} := \inf\{t : X_t > a\} \wedge n$, $\tau_b^{\le} := \inf\{t : X_t \le b\} \wedge n$, $\tau_b^{<} := \inf\{t : X_t < b\} \wedge n$.
3. **All interval exit times**:
   $$
   \mathcal{S}_{\mathrm{int}} := \big\{\tau_I := \inf\{t : X_t \notin I\} \wedge n : I \subseteq \mathbb{R} \text{ is an interval}\big\},
   $$
   where "interval" includes **every** convex subset of $\mathbb{R}$: open $(a, b)$, closed $[a, b]$, half-open $(a, b]$ and $[a, b)$, unbounded rays $(-\infty, a)$, $(-\infty, a]$, $(b, \infty)$, $[b, \infty)$, singletons $\{a\}$, $\emptyset$, and $\mathbb{R}$. Clearly $\mathcal{S}_{\mathrm{thresh}} \subsetneq \mathcal{S}_{\mathrm{int}}$.
4. **Time-homogeneous spatial hitting times**:
   $$
   \mathcal{S}_{\mathrm{hom}} := \big\{\tau_B := \inf\{t : X_t \in B\} \wedge n : B \subseteq \mathbb{R} \text{ Borel}\big\}.
   $$
   Clearly $\mathcal{S}_{\mathrm{int}} \subseteq \mathcal{S}_{\mathrm{hom}}$ (take $B = \mathbb{R} \setminus I$).
5. **One-step Markov probes** (equivalently, 1-step state calibration):
   $$
   \mathcal{S}_{1\text{-probe}} := \mathcal{S}_{\mathrm{det}} \cup \Big\{\tau_{t, A} := t + \mathbf{1}_{\{X_t \in A\}} : t \in \{0, \dots, n-1\},\; A \subseteq \mathbb{R} \text{ Borel}\Big\}.
   $$
   Note $\tau_{t,A} \in \{t, t+1\}$ is a valid stopping time since $\{\tau_{t,A} \le s\} = \emptyset$ for $s < t$, $\{X_t \notin A\} \in \mathcal{F}_t$ for $s = t$, and $\Omega$ for $s > t$.
6. **Time-inhomogeneous space-time hitting times ("Markov stopping times")**:
   $$
   \mathcal{S}_{\mathrm{Mark}} := \big\{\tau_A := \inf\{t : (t, X_t) \in A\} \wedge n : A \subseteq \{0, \dots, n\} \times \mathbb{R} \text{ measurable}\big\}.
   $$
   Equivalently, $\tau = \inf\{t : X_t \in A_t\} \wedge n$ for Borel sets $A_0, \dots, A_n \subseteq \mathbb{R}$, so $\{\tau > t\} = \bigcap_{s=0}^t \{X_s \notin A_s\}$.
7. **$k$-step memory probes** ($k \ge 1$):
   $$
   \mathcal{S}_{k\text{-probe}} := \mathcal{S}_{\mathrm{det}} \cup \Big\{\tau_{t, A} := t + \mathbf{1}_{\{(X_{(t-k+1)_+}, \dots, X_t) \in A\}} : t \in \{0, \dots, n-1\},\; A \subseteq \mathbb{R}^{\min(k, t+1)} \text{ Borel}\Big\}.
   $$
8. **$k$-step memory hitting times** ($k \ge 1$):
   $$
   \mathcal{S}_{k\text{-mem}} := \big\{\tau = \inf\{t : (X_{(t-k+1)_+}, \dots, X_t) \in A_t\} \wedge n : A_t \subseteq \mathbb{R}^{\min(k, t+1)} \text{ Borel}\big\}.
   $$
   Note $\mathcal{S}_{1\text{-mem}} = \mathcal{S}_{\mathrm{Mark}}$.

### Metrics of Distance to True Martingales and Peacocks

Let $\mathcal{M}_n$ denote the set of all true $(\mathcal{F}_t)$-martingales $M = (M_0, \dots, M_n)$ on $(\Omega, (\mathcal{F}_t), \mathbb{P})$. Define:
- **Total predictable $L^1$ drift**: $D_1(X) := \sum_{t=0}^{n-1} \mathbb{E}[|d_t|] = \sum_{t=0}^{n-1} \mathbb{E}[|\mathbb{E}[X_{t+1} - X_t \mid \mathcal{F}_t]|]$.
- **Pathwise $L^1$–$\ell_\infty$ martingale distance**: $d_{\infty, 1}(X, \mathcal{M}_n) := \inf_{M \in \mathcal{M}_n} \mathbb{E}\big[\max_{0 \le t \le n} |X_t - M_t|\big]$.
- **Bicausal / adapted Wasserstein distance to martingales**: Let $\mathrm{Law}(\mathcal{M}_n)$ be the set of laws of martingales on $\mathbb{R}^{n+1}$ (in their own natural filtration). A coupling $\pi$ of $(X, M)$ is *bicausal* if for every $t$, $M_{t+1} \perp\!\!\!\perp X_{0:t} \mid M_{0:t}$ and $X_{t+1} \perp\!\!\!\perp M_{0:t} \mid X_{0:t}$ (in particular, $M$ remains a martingale in the joint filtration $\mathcal{G}_t = \sigma(X_{0:t}, M_{0:t})$ and $\mathbb{E}_\pi[X_{t+1} - X_t \mid \mathcal{G}_t] = \mathbb{E}[X_{t+1} - X_t \mid X_{0:t}]$). Define
  $$
  \mathcal{AW}_1^{\sup}(X, \mathcal{M}_n) := \inf_{\substack{\nu \in \mathrm{Law}(\mathcal{M}_n) \\ \pi \in \mathrm{Cpl}_{\mathrm{bc}}(\mathrm{Law}(X), \nu)}} \mathbb{E}_\pi\Big[\max_{0 \le t \le n} |X_t - M_t|\Big], \qquad
  \mathcal{AW}_1^{\ell_1}(X, \mathcal{M}_n) := \inf_{\substack{\nu \in \mathrm{Law}(\mathcal{M}_n) \\ \pi \in \mathrm{Cpl}_{\mathrm{bc}}(\mathrm{Law}(X), \nu)}} \mathbb{E}_\pi\Big[\sum_{t=0}^n |X_t - M_t|\Big].
  $$
  Clearly $\mathcal{AW}_1^{\sup}(X, \mathcal{M}_n) \le d_{\infty, 1}(X, \mathcal{M}_n)$.
- **Peacock (PCOC)**: $X$ is a *peacock* if its 1D marginals increase in convex order, i.e., $\mathbb{E}[\varphi(X_t)] \le \mathbb{E}[\varphi(X_{t+1})]$ for every convex $\varphi : \mathbb{R} \to \mathbb{R}$ and all $t \in \{0, \dots, n-1\}$ (by Kellerer's theorem, equivalently $X$ has the exact same 1D marginals as a true martingale).

### Preliminary Lemmas

**Lemma 0.1 (Discrete Telescoping Identity).** For every randomized stopping time $\tau \in \mathcal{S}_{\mathrm{all}}^{\mathrm{rand}}$ with continuation probabilities $p_t = \mathbb{P}(\tau > t \mid \mathcal{F}_t)$ (for deterministic $\tau$, $p_t = \mathbf{1}_{\{\tau > t\}}$),
$$
\mathbb{E}[X_\tau - X_0] = \sum_{t=0}^{n-1} \mathbb{E}\big[p_t (X_{t+1} - X_t)\big] = \sum_{t=0}^{n-1} \mathbb{E}[p_t d_t].
$$
*Proof.* Write $X_\tau - X_0 = \sum_{t=0}^{n-1} \mathbf{1}_{\{\tau > t\}} (X_{t+1} - X_t)$, take expectation, and apply the tower property conditioning on $\mathcal{F}_t$ using that $\tau$'s randomization up to $t$ is independent of $X_{t+1}$ given $\mathcal{F}_t$. $\square$

**Lemma 0.2 (1-Step Markov Calibration Implies Peacock).** If $\mathbb{E}[X_{t+1} \mid X_t] = X_t$ a.s. for all $t \in \{0, \dots, n-1\}$, then $X$ is a peacock.
*Proof.* For any convex $\varphi : \mathbb{R} \to \mathbb{R}$, conditional Jensen's inequality yields $\mathbb{E}[\varphi(X_{t+1})] = \mathbb{E}[\mathbb{E}[\varphi(X_{t+1}) \mid X_t]] \ge \mathbb{E}[\varphi(\mathbb{E}[X_{t+1} \mid X_t])] = \mathbb{E}[\varphi(X_t)]$. Moreover, the Markov chain initialized at $\mathrm{Law}(X_0)$ with 1-step transition kernels $\kappa_t(x, \cdot) := \mathrm{Law}(X_{t+1} \mid X_t = x)$ is an explicit true martingale having identical 1D marginals to $X$. $\square$

**Lemma 0.3 (Martingale-Distance Lower Bounds).** For any bounded process $X$,
1. $G_{\mathrm{two}}(X) \le 2 \, \mathcal{AW}_1^{\sup}(X, \mathcal{M}_n) \le 2 \, d_{\infty, 1}(X, \mathcal{M}_n)$.
2. $\max_{0 \le t \le n-1} \mathbb{E}[|d_t|] \le 2 \, \mathcal{AW}_1^{\sup}(X, \mathcal{M}_n) \le 2 \, d_{\infty, 1}(X, \mathcal{M}_n)$.
3. $D_1(X) \le 2 \, \mathcal{AW}_1^{\ell_1}(X, \mathcal{M}_n)$.

*Proof.* Let $\pi \in \mathrm{Cpl}_{\mathrm{bc}}(\mathrm{Law}(X), \mathrm{Law}(M))$ be any bicausal coupling with a true martingale $M$, and let $\mathcal{G}_t = \sigma(X_{0:t}, M_{0:t})$. By bicausality, $M$ is a $(\mathcal{G}_t)$-martingale and any $(\mathcal{F}_t)$-stopping time $\tau$ is a $(\mathcal{G}_t)$-stopping time, so $\mathbb{E}_\pi[M_\tau - M_0] = 0$.
1. $|\mathbb{E}[X_\tau - X_0]| = |\mathbb{E}_\pi[(X_\tau - M_\tau) - (X_0 - M_0)]| \le \mathbb{E}_\pi[|X_\tau - M_\tau| + |X_0 - M_0|] \le 2\,\mathbb{E}_\pi[\max_t |X_t - M_t|]$.
2. By bicausality, $d_t = \mathbb{E}_\pi[X_{t+1} - X_t \mid \mathcal{G}_t] = \mathbb{E}_\pi[(X_{t+1} - M_{t+1}) - (X_t - M_t) \mid \mathcal{G}_t]$. By conditional Jensen's inequality,
   $$
   \mathbb{E}[|d_t|] \le \mathbb{E}_\pi[|X_{t+1} - M_{t+1}|] + \mathbb{E}_\pi[|X_t - M_t|].
   $$
   Taking the maximum over $t$ gives (2); summing over $t = 0, \dots, n-1$ gives $D_1(X) \le 2\sum_{t=0}^n \mathbb{E}_\pi[|X_t - M_t|]$, which gives (3). Taking the infimum over $\pi, M$ completes the proof. $\square$

---

## 1. Strict Hierarchy of Natural Stopping-Time Classes

### Theorem S1 (Interval Exit Times $<$ Markov Stopping Times; Minimality of $n = 3$)

We establish both the exact boundary at $n = 2$ (where the inclusion of deterministic time $\tau \equiv 1$ completely changes the answer) and a minimal 2-path time-homogeneous Markov chain at $n = 3$ that fools all deterministic times and all interval exit times simultaneously.

#### Proposition S1a (Horizon $n = 2$ without $\mathcal{S}_{\mathrm{det}}$: Sharp Gap $1/2$)
At horizon $n = 2$, consider the 2-path $[-1, 1]$-bounded process with deterministic $X_0 = 0$:
$$
(X_0, X_1, X_2) =
\begin{cases}
(0,\; 0,\; +1) & \text{with probability } 1/2, \\
(0,\; -1,\; -1) & \text{with probability } 1/2.
\end{cases}
$$
1. For **every** time-homogeneous spatial hitting time $\tau_B \in \mathcal{S}_{\mathrm{hom}}$ (in particular, every $\tau_I \in \mathcal{S}_{\mathrm{int}}$ and every $\tau \in \mathcal{S}_{\mathrm{thresh}}$), $\mathbb{E}[X_{\tau_B}] = \mathbb{E}[X_0] = 0$.
2. Yet the deterministic time $T \equiv 1 \in \mathcal{S}_{\mathrm{Mark}}$ achieves $|\mathbb{E}[X_T] - \mathbb{E}[X_0]| = 1/2$ (and negating $X \mapsto -X$ achieves $\mathbb{E}[X_T] - \mathbb{E}[X_0] = +1/2$).
3. **Exact Sharpness**: For *any* $[-1, 1]$-bounded horizon-$2$ process with $X_0 = 0$ satisfying $\mathbb{E}[X_{\tau_B}] = 0$ for all $\tau_B \in \mathcal{S}_{\mathrm{hom}}$, we have $\sup_{\tau \in \mathcal{S}_{\mathrm{all}}} |\mathbb{E}[X_\tau] - \mathbb{E}[X_0]| \le 1/2$.

*Proof.*
(1) Let $B \subseteq \mathbb{R}$ be any Borel set. If $0 \in B$, then $X_0 = 0 \in B$ so $\tau_B \equiv 0$ and $\mathbb{E}[X_{\tau_B}] = 0$. If $0 \notin B$, then $\tau_B \ge 1$; on the first path $X_1 = 0 \notin B$, so $\tau_B = 2$ and $X_{\tau_B} = +1$; on the second path $X_1 = X_2 = -1$, so whether $-1 \in B$ or $-1 \notin B$, $X_{\tau_B} = -1$. Hence $\mathbb{E}[X_{\tau_B}] = \frac{1}{2}(+1) + \frac{1}{2}(-1) = 0$.

(2) $\mathbb{E}[X_1] = \frac{1}{2}(0) + \frac{1}{2}(-1) = -1/2$.

(3) Let $X = (0, X_1, X_2)$ take values in $[-1, 1]$ and satisfy $\mathbb{E}[X_{\tau_B}] = 0$ for all Borel $B \subseteq \mathbb{R}$. For any Borel $C \subseteq \mathbb{R} \setminus \{0\}$, taking $B = \mathbb{R} \setminus (\{0\} \cup C)$ (so $0 \notin B$) gives $\tau_B \ge 1$ and $\{\tau_B > 1\} = \{X_1 \in \{0\} \cup C\}$. Thus by Lemma 0.1,
$$
0 = \mathbb{E}[X_1] + \mathbb{E}[\mathbf{1}_{\{X_1 = 0\}}(X_2 - X_1)] + \mathbb{E}[\mathbf{1}_{\{X_1 \in C\}}(X_2 - X_1)].
$$
Taking $C = \emptyset$ yields $\mathbb{E}[X_1] + \mathbb{E}[\mathbf{1}_{\{X_1 = 0\}} X_2] = 0$; then varying $C \subseteq \mathbb{R} \setminus \{0\}$ yields $\mathbb{E}[X_2 - X_1 \mid X_1] = 0$ a.s. on $\{X_1 \ne 0\}$. Let $p := \mathbb{P}(X_1 = 0)$ and $\mu := \mathbb{E}[X_1] = -\mathbb{E}[\mathbf{1}_{\{X_1 = 0\}} X_2]$. Since $|X_1| \le 1$ and $|X_2| \le 1$, we have $|\mu| = |\mathbb{E}[\mathbf{1}_{\{X_1 \ne 0\}} X_1]| \le 1 - p$ and $|\mu| = |\mathbb{E}[\mathbf{1}_{\{X_1 = 0\}} X_2]| \le p$, hence $|\mu| \le \min(p, 1-p) \le 1/2$. If $p = 0$, then $|\mu| \le p = 0$ gives $\mu = 0$ and $d_1 = 0$ a.s. on $\{X_1 \ne 0\}$ (which has probability $1$), so $X$ is an exact martingale and $\mathbb{E}[X_\tau] = 0 \le 1/2$ for all $\tau \in \mathcal{S}_{\mathrm{all}}$. If $p > 0$, then for any stopping time $\tau \in \mathcal{S}_{\mathrm{all}}$, since $d_1 = 0$ a.s. on $\{X_1 \ne 0\}$ and $\mathbb{P}(\tau = 2, X_1 = 0) = p\,\mathbb{P}(\tau = 2 \mid X_1 = 0)$, Lemma 0.1 gives
$$
\mathbb{E}[X_\tau] = \mathbf{1}_{\{\tau > 0\}} \mu + \mathbb{P}(\tau = 2, X_1 = 0) \mathbb{E}[X_2 \mid X_1 = 0] = \mu \big(\mathbf{1}_{\{\tau > 0\}} - \mathbb{P}(\tau = 2 \mid X_1 = 0)\big),
$$
where the factor in parentheses lies in $[-1, 1]$. Thus $|\mathbb{E}[X_\tau]| \le |\mu| \le 1/2$. $\square$

#### Proposition S1b (Minimality of $n = 3$ when $\mathcal{S}_{\mathrm{det}}$ is Included)
Let $n = 2$ and let $X = (X_0, X_1, X_2)$ be any bounded process with deterministic $X_0 = c$. If $X$ is an $(\mathcal{S}_{\mathrm{thresh}} \cup \{\tau \equiv 1\}, 0)$-MPP (i.e., $\mathbb{E}[X_1] = c$ and $\mathbb{E}[X_\tau] = c$ for all one-sided threshold hitting times $\tau_a^{\ge}, \tau_b^{\le}$), then $X$ is an **exact true martingale**.

*Proof.* Without loss of generality $c = 0$. Since $\mathbb{E}[X_1 - X_0] = 0$, Lemma 0.1 gives $\mathbb{E}[X_\tau] = \mathbb{E}[\mathbf{1}_{\{\tau > 1\}} (X_2 - X_1)]$ for every $\tau$ with $\tau \ge 1$.
- For any $a > 0$: $X_0 = 0 < a$, so $\tau_a^{\ge} \ge 1$ and $\{\tau_a^{\ge} > 1\} = \{X_1 < a\}$. Hence $F(a) := \mathbb{E}[\mathbf{1}_{\{X_1 < a\}}(X_2 - X_1)] = 0$ for all $a > 0$. Subtracting for any $0 < a_1 < a_2$ gives $\mathbb{E}[\mathbf{1}_{\{a_1 \le X_1 < a_2\}}(X_2 - X_1)] = 0$. Since half-open intervals $[a_1, a_2)$ generate $\mathcal{B}((0, \infty))$, $\mathbb{E}[X_2 - X_1 \mid X_1] = 0$ a.s. on $\{X_1 > 0\}$.
- For any $b < 0$: $X_0 = 0 > b$, so $\tau_b^{\le} \ge 1$ and $\{\tau_b^{\le} > 1\} = \{X_1 > b\}$. Hence $\mathbb{E}[\mathbf{1}_{\{X_1 > b\}}(X_2 - X_1)] = 0$ for all $b < 0$. Subtracting for $b_1 < b_2 < 0$ yields $\mathbb{E}[X_2 - X_1 \mid X_1] = 0$ a.s. on $\{X_1 < 0\}$.
- Finally, by dominated convergence as $a \downarrow 0$ in $F(a) = 0$, $\mathbb{E}[\mathbf{1}_{\{X_1 \le 0\}}(X_2 - X_1)] = 0$. Subtracting $\mathbb{E}[\mathbf{1}_{\{X_1 < 0\}}(X_2 - X_1)] = 0$ gives $\mathbb{E}[\mathbf{1}_{\{X_1 = 0\}}(X_2 - X_1)] = 0$.

Thus $\mathbb{E}[X_2 - X_1 \mid X_1] = 0$ a.s., and since $X_0$ is deterministic, $\mathcal{F}_1 = \sigma(X_1)$, so $X$ is an exact martingale. $\square$

#### Theorem S1c (Horizon $n = 3$ Separation: All Interval Exit Times & Deterministic Times $<$ Time-Homogeneous Markov Stopping Times)
For any parameter $\delta \in (0, 1)$ (canonical exact rational choice: $\delta = 1/2$), consider the 2-path $[-1, 1]$-bounded process $X^{(\delta)} = (X_0, X_1, X_2, X_3)$ at minimal horizon $n = 3$:
$$
(X_0, X_1, X_2, X_3) =
\begin{cases}
(0,\; +1,\; +\delta,\; +1) & \text{with probability } 1/2 \quad (\text{Path }+), \\
(0,\; -1,\; -\delta,\; -1) & \text{with probability } 1/2 \quad (\text{Path }-).
\end{cases}
$$
Then:
1. $X^{(\delta)}$ is a **time-homogeneous Markov chain** on $\{-1, -\delta, 0, +\delta, +1\}$.
2. $\mathbb{E}[X_t] = 0 = \mathbb{E}[X_0]$ for every deterministic time $t \in \{0, 1, 2, 3\}$.
3. For **every** interval $I \subseteq \mathbb{R}$ (open, closed, half-open, ray, singleton, $\emptyset$, or $\mathbb{R}$, including all boundary ties and endpoints equal to $0, \pm \delta, \pm 1$), the interval exit time $\tau_I = \inf\{t : X_t \notin I\} \wedge 3 \in \mathcal{S}_{\mathrm{int}}$ satisfies **exact zero violation**:
   $$
   \mathbb{E}[X_{\tau_I}] = 0 = \mathbb{E}[X_0].
   $$
   In fact, $X_{\tau_I} \equiv 0$ if $0 \notin I$, and $X_{\tau_I} = X_1$ pointwise if $0 \in I$.
4. Yet the **single-point time-homogeneous Markov hitting time** $\tau_{\{-\delta\}} = \inf\{t : X_t = -\delta\} \wedge 3 \in \mathcal{S}_{\mathrm{hom}} \subseteq \mathcal{S}_{\mathrm{Mark}}$ achieves
   $$
   \mathbb{E}[X_{\tau_{\{-\delta\}}}] - \mathbb{E}[X_0] = \frac{1 - \delta}{2}
   $$
   ($= \frac{1}{4}$ for the canonical choice $\delta = \frac{1}{2}$, and $\to \frac{1}{2}$ as $\delta \downarrow 0$).

*Proof.*
(1) The five states $0, \pm 1, \pm \delta$ are pairwise distinct for $\delta \in (0, 1)$, and the transition kernel is time-homogeneous: $0 \mapsto \pm 1$ (prob $1/2$ each), $+1 \mapsto +\delta$, $-1 \mapsto -\delta$, $+\delta \mapsto +1$, $-\delta \mapsto -1$.

(2) By symmetry $X_t \stackrel{d}{=} -X_t$, so $\mathbb{E}[X_t] = 0$ for every $t \in \{0, 1, 2, 3\}$.

(3) Let $I \subseteq \mathbb{R}$ be *any* interval (convex subset of $\mathbb{R}$).
- **Case 1 ($0 \notin I$)**: Since $X_0 = 0 \notin I$, $\tau_I = 0$ on both paths, so $X_{\tau_I} = 0$ pointwise and $\mathbb{E}[X_{\tau_I}] = 0$.
- **Case 2 ($0 \in I$)**: Then $\tau_I \ge 1$ on both paths.
  - On Path $+$ $(0, +1, +\delta, +1)$: if $+1 \notin I$, then $\tau_I = 1$ and $X_{\tau_I} = +1 = X_1$. If $+1 \in I$, then since $0 \in I$, $+1 \in I$, and $I$ is an interval, convexity implies $[0, 1] \subseteq I$; because $\delta \in (0, 1) \subset [0, 1] \subseteq I$, we have $X_2 = +\delta \in I$, so $\tau_I = 3$ and $X_{\tau_I} = X_3 = +1 = X_1$.
  - On Path $-$ $(0, -1, -\delta, -1)$: if $-1 \notin I$, then $\tau_I = 1$ and $X_{\tau_I} = -1 = X_1$. If $-1 \in I$, then convexity of $I$ implies $[-1, 0] \subseteq I$, so $X_2 = -\delta \in I$, giving $\tau_I = 3$ and $X_{\tau_I} = X_3 = -1 = X_1$.

  Hence $X_{\tau_I} = X_1$ pointwise on both paths, so $\mathbb{E}[X_{\tau_I}] = \mathbb{E}[X_1] = 0$.

(4) For $B = \{-\delta\}$: on Path $+$, $X_t \in \{0, +\delta, +1\}$ never hits $-\delta$, so $\tau_B = 3$ and $X_{\tau_B} = +1$. On Path $-$, $X_0 = 0 \ne -\delta$, $X_1 = -1 \ne -\delta$, and $X_2 = -\delta \in B$, so $\tau_B = 2$ and $X_{\tau_B} = -\delta$. Thus $\mathbb{E}[X_{\tau_B}] = \frac{1}{2}(+1) + \frac{1}{2}(-\delta) = \frac{1 - \delta}{2}$. $\square$

---

### Theorem S2 (The Four-Way Anatomy of "Markov" Stopping Times)

A central conceptual subtlety in Aldous's problem is that four distinct notions are often conflated under "Markov":
1. **1-step Markov calibration / probes** $\mathcal{S}_{1\text{-probe}}$ ($\mathbb{E}[X_{t+1} \mid X_t] = X_t$),
2. **Time-homogeneous spatial hitting times** $\mathcal{S}_{\mathrm{hom}}$ ($\inf\{t : X_t \in B\} \wedge n$),
3. **Time-inhomogeneous space-time hitting times** $\mathcal{S}_{\mathrm{Mark}}$ ($\inf\{t : (t, X_t) \in A\} \wedge n$),
4. **2-step memory stopping times** $\mathcal{S}_{2\text{-mem}}$.

We prove that these behave **dramatically differently**, uncovering both the *Markov-hitting-time trap* (continuation events $\{\tau > t\} = \bigcap_{s \le t}\{X_s \notin A_s\}$ leak past path history!) and a sharp **exact-vs-quantitative dichotomy** for $\mathcal{S}_{\mathrm{Mark}}$.

#### Theorem S2a (The Markov-Hitting-Time Trap: 1-Step Markov Calibration $\not\implies$ Threshold Unpredictability)
1. For any bounded process $X$, $X$ is an $(\mathcal{S}_{1\text{-probe}}, 0)$-MPP if and only if $\mathbb{E}[X_{t+1} \mid X_t] = X_t$ a.s. for all $t \in \{0, \dots, n-1\}$ (which by Lemma 0.2 implies $X$ is a **peacock**).
2. Consider the explicit 4-path $[-1, 1]$-bounded process at horizon $n = 3$ (each path has probability $1/4$):
   $$
   \begin{aligned}
   \omega_1 &: (0,\; +\tfrac{1}{2},\; +1,\; +1), \qquad & \omega_2 &: (0,\; +\tfrac{1}{2},\; 0,\; +1), \\
   \omega_3 &: (0,\; -\tfrac{1}{2},\; 0,\; -1), \qquad & \omega_4 &: (0,\; -\tfrac{1}{2},\; -1,\; -1).
   \end{aligned}
   $$
   This process satisfies $\mathbb{E}[X_{t+1} \mid X_t] = X_t$ a.s. for **every** $t \in \{0, 1, 2\}$ (hence is an exact $(\mathcal{S}_{1\text{-probe}}, 0)$-MPP and an exact peacock), **yet** the single one-sided lower threshold hitting time $\tau_{-1/2}^{\le} = \inf\{t : X_t \le -1/2\} \wedge 3 \in \mathcal{S}_{\mathrm{thresh}} \subseteq \mathcal{S}_{\mathrm{hom}} \subseteq \mathcal{S}_{\mathrm{Mark}}$ achieves
   $$
   \mathbb{E}[X_{\tau_{-1/2}^{\le}}] - \mathbb{E}[X_0] = +\frac{1}{4}.
   $$

*Proof.*
(1) By Lemma 0.1, $\mathbb{E}[X_{\tau_{t, A}} - X_t] = \mathbb{E}[\mathbf{1}_{\{X_t \in A\}}(X_{t+1} - X_t)]$. Vanishing of $\mathbb{E}[X_t - X_0]$ (from $\mathcal{S}_{\mathrm{det}}$) and $\mathbb{E}[X_{\tau_{t, A}} - X_0]$ for all Borel $A \subseteq \mathbb{R}$ is equivalent to $\mathbb{E}[\mathbf{1}_{\{X_t \in A\}}(X_{t+1} - X_t)] = 0$ for all Borel $A$, i.e., $\mathbb{E}[X_{t+1} - X_t \mid X_t] = 0$ a.s.

(2) Check $\mathbb{E}[X_{t+1} \mid X_t = x] = x$ at every reachable $(t, x)$:
- $t = 0, x = 0$: $\frac{1}{2}(\frac{1}{2}) + \frac{1}{2}(-\frac{1}{2}) = 0$.
- $t = 1, x = +\frac{1}{2}$: $\frac{1}{2}(1) + \frac{1}{2}(0) = +\frac{1}{2}$; $x = -\frac{1}{2}$: $\frac{1}{2}(0) + \frac{1}{2}(-1) = -\frac{1}{2}$.
- $t = 2, x = +1$: $+1$; $x = -1$: $-1$; $x = 0$ (paths $\omega_2, \omega_3$, equal conditional probability $1/2$): $\frac{1}{2}(+1) + \frac{1}{2}(-1) = 0$.

Now evaluate $\tau = \tau_{-1/2}^{\le}$: on $\omega_3, \omega_4$, $X_1 = -1/2 \le -1/2$ so $\tau = 1$ and $X_\tau = -1/2$; on $\omega_1, \omega_2$, $X_t \ge 0 > -1/2$ for all $t$, so $\tau = 3$ and $X_\tau = +1$. Thus $\mathbb{E}[X_\tau] = \frac{1}{4}(1) + \frac{1}{4}(1) + \frac{1}{4}(-\frac{1}{2}) + \frac{1}{4}(-\frac{1}{2}) = +\frac{1}{4}$. (Stopping at $X_1 = -1/2$ filters out $\omega_3$ before $t = 2$, breaking the cancellation with $\omega_2$ at $X_2 = 0$.) $\square$

#### Theorem S2b (Exact Separation: All Time-Homogeneous Spatial Hitting Times $\mathcal{S}_{\mathrm{hom}}$ + 1-Step Markov Calibration + Peacock $<$ Time-Inhomogeneous $\mathcal{S}_{\mathrm{Mark}}$ & $\mathcal{S}_{2\text{-mem}}$)
Define the 3-point mean-zero grid $G = \{g_1, g_2, g_3\} := \{-\frac{1}{2}, +\frac{1}{6}, +\frac{1}{3}\} \subset [-1/2, 1/2] \setminus \{0\}$ and the $3 \times 3$ skew-symmetric zero-row/column-sum circulant matrix
$$
D_3 := \begin{pmatrix} 0 & +1 & -1 \\ -1 & 0 & +1 \\ +1 & -1 & 0 \end{pmatrix}.
$$
Define the explicit 14-path $[-1, 1]$-bounded process $X = (X_0, X_1, X_2, X_3)$ at horizon $n = 3$:
- $X_0 = 0$; $X_1 \sim \mathrm{Unif}(G)$ (each $g_i$ with probability $1/3$).
- Given $X_1 = g_i \in G$, transition to $X_2$:
  - Each $g_j \in G$ with probability $1/6$ (total probability $1/2$ of staying in $G$);
  - Absorbing state $+1$ with probability $\frac{1 + 2 g_i}{4}$ ($0$ for $g_1 = -1/2$; $\frac{1}{3}$ for $g_2 = 1/6$; $\frac{5}{12}$ for $g_3 = 1/3$);
  - Absorbing state $-1$ with probability $\frac{1 - 2 g_i}{4}$ ($\frac{1}{2}$ for $g_1 = -1/2$; $\frac{1}{6}$ for $g_2 = 1/6$; $\frac{1}{12}$ for $g_3 = 1/3$).
- At $t = 3$: if $X_2 = \pm 1$, set $X_3 = X_2$; if $(X_1, X_2) = (g_i, g_j) \in G^2$ (each of the 9 pairs has probability $\frac{1}{18}$), set
  $$
  X_3 := g_j + \frac{1}{2} D_3(i, j) \in [-1, +1].
  $$

Then:
1. $X$ is an exact martingale up to $t = 2$, an exact $(\mathcal{S}_{1\text{-probe}}, 0)$-MPP ($\mathbb{E}[X_{t+1} \mid X_t] = X_t$ for all $t \in \{0, 1, 2\}$), and an **exact peacock**.
2. For **every** time-homogeneous spatial hitting time $\tau_B \in \mathcal{S}_{\mathrm{hom}}$ ($B \subseteq \mathbb{R}$ arbitrary Borel), $\mathbb{E}[X_{\tau_B}] = 0 = \mathbb{E}[X_0]$.
3. Yet the time-inhomogeneous space-time hitting time $\tau_A \in \mathcal{S}_{\mathrm{Mark}}$ with $A_0 = \emptyset$, $A_1 = \{+\frac{1}{6}, +\frac{1}{3}\}$, $A_2 = \{-\frac{1}{2}, +\frac{1}{3}\}$ achieves $\mathbb{E}[X_{\tau_A}] - \mathbb{E}[X_0] = +\frac{1}{36}$, and the 2-step memory stopping time continuing at $t = 2$ iff $D_3(i, j) = +1$ achieves $\mathbb{E}[X_T] - \mathbb{E}[X_0] = +\frac{1}{12}$.

*Proof.*
(1) First, $|g_j| \le 1/2$ and $|D_3(i, j)| \le 1$ imply $X_3 \in [-1, 1]$. Next, $\mathbb{E}[X_1] = \frac{1}{3}(-\frac{1}{2} + \frac{1}{6} + \frac{1}{3}) = 0$. Given $X_1 = g_i$, $\mathbb{E}[X_2 \mid X_1 = g_i] = \frac{1}{2}(0) + \frac{1+2g_i}{4}(+1) + \frac{1-2g_i}{4}(-1) = g_i$. Thus $(X_0, X_1, X_2)$ is an exact martingale. At $t = 2$, on $X_2 = \pm 1$ the drift is $0$; on $X_2 = g_j \in G$, $(X_1, X_2)$ puts uniform probability $\frac{1}{18}$ on $(g_1, g_j), (g_2, g_j), (g_3, g_j)$, so $\mathbb{E}[X_3 - X_2 \mid X_2 = g_j] = \frac{1}{6}\sum_{i=1}^3 D_3(i, j) = 0$ because every column of $D_3$ sums to $0$. By Lemma 0.2, $X$ is a peacock.

(2) Let $B \subseteq \mathbb{R}$ be any Borel set. If $0 \in B$, then $\tau_B \equiv 0$ and $\mathbb{E}[X_{\tau_B}] = 0$. If $0 \notin B$, set $C := \{i \in \{1, 2, 3\} : g_i \notin B\}$. Since $(X_0, X_1, X_2)$ is a martingale, Lemma 0.1 gives
$$
\mathbb{E}[X_{\tau_B}] = \mathbb{E}[\mathbf{1}_{\{\tau_B > 2\}}(X_3 - X_2)] = \frac{1}{18} \cdot \frac{1}{2} \sum_{i \in C} \sum_{j \in C} D_3(i, j) = 0,
$$
because $D_3(j, i) = -D_3(i, j)$ for all $i, j$ (skew-symmetry forces every principal submatrix sum to vanish).

(3) For $\tau_A \in \mathcal{S}_{\mathrm{Mark}}$ with $A_0 = \emptyset, A_1 = \{g_2, g_3\}, A_2 = \{g_1, g_3\}$, we have $\{\tau_A > 2\} \cap \{X_1, X_2 \in G\} = \{(X_1, X_2) = (g_1, g_2)\}$, where $D_3(1, 2) = +1$, yielding $\mathbb{E}[X_{\tau_A}] = \frac{1}{18} \cdot \frac{1}{2} = \frac{1}{36}$. The 2-step stopping time continuing on $\{(g_1, g_2), (g_2, g_3), (g_3, g_1)\}$ collects all three $+1$ entries of $D_3$, yielding $3 \cdot \frac{1}{36} = \frac{1}{12}$. $\square$

#### Theorem S2c (Exact Zero-Error Collapse of Time-Inhomogeneous Space-Time Hitting Times $\mathcal{S}_{\mathrm{Mark}}$)
For **every** horizon $n \ge 1$ and **every** bounded process $X = (X_0, \dots, X_n)$ adapted to its natural filtration $\mathcal{F}_t = \sigma(X_0, \dots, X_t)$ (even with random $X_0$),
$$
X \text{ is an } (\mathcal{S}_{\mathrm{Mark}}, 0)\text{-MPP} \iff X \text{ is an exact } (\mathcal{F}_t)\text{-martingale}.
$$
*Proof.* The ($\Leftarrow$) direction is Doob's optional stopping theorem. For ($\Rightarrow$), assume $\mathbb{E}[X_{\tau_A} - X_0] = 0$ for all $\tau_A \in \mathcal{S}_{\mathrm{Mark}}$. We prove $\mathbb{E}[X_{t+1} - X_t \mid \mathcal{F}_t] = 0$ a.s. by induction on $t = 0, 1, \dots, n-1$.

Fix $t \in \{0, \dots, n-1\}$ and assume $\mathbb{E}[X_{s+1} - X_s \mid \mathcal{F}_s] = 0$ a.s. for all $0 \le s < t$ (vacuous at $t = 0$). Let $B_0, B_1, \dots, B_t \subseteq \mathbb{R}$ be arbitrary Borel sets, and define the space-time stopping regions
$$
A_r := \begin{cases} \mathbb{R} \setminus B_r & \text{if } 0 \le r \le t, \\ \mathbb{R} & \text{if } t < r \le n. \end{cases}
$$
Then $\tau_A = \inf\{r : X_r \in A_r\} \wedge n \in \mathcal{S}_{\mathrm{Mark}}$ satisfies $\{\tau_A > r\} = \bigcap_{j=0}^r \{X_j \in B_j\}$ for $0 \le r \le t$ and $\{\tau_A > r\} = \emptyset$ for $r > t$. By Lemma 0.1 and the induction hypothesis (which kills every term $0 \le s < t$ since $\{\tau_A > s\} \in \mathcal{F}_s$),
$$
0 = \mathbb{E}[X_{\tau_A} - X_0] = \sum_{s=0}^{t-1} \underbrace{\mathbb{E}[\mathbf{1}_{\{\tau_A > s\}}(X_{s+1} - X_s)]}_{= 0} + \mathbb{E}\Big[\mathbf{1}_{\{X_0 \in B_0, \dots, X_t \in B_t\}}(X_{t+1} - X_t)\Big].
$$
The cylinder rectangles $\mathcal{P}_t := \{\{X_0 \in B_0, \dots, X_t \in B_t\} : B_0, \dots, B_t \in \mathcal{B}(\mathbb{R})\}$ form a $\pi$-system generating $\mathcal{F}_t = \sigma(X_0, \dots, X_t)$, and the collection $\mathcal{L}_t := \{E \in \mathcal{F}_t : \mathbb{E}[\mathbf{1}_E(X_{t+1} - X_t)] = 0\}$ is a $\lambda$-system (Dynkin system) containing $\Omega$ (take $B_r = \mathbb{R}$). By Dynkin's $\pi$-$\lambda$ theorem, $\mathcal{L}_t = \mathcal{F}_t$, hence $\mathbb{E}[X_{t+1} - X_t \mid \mathcal{F}_t] = 0$ a.s. $\square$

> **Significance**: Theorem S2c shows that *no* exact ($\varepsilon = 0$) counterexample can separate $\mathcal{S}_{\mathrm{Mark}}$ from $\mathcal{S}_{2\text{-mem}}$ (or $\mathcal{S}_{\mathrm{all}}$) in the natural filtration! The separation between $\mathcal{S}_{\mathrm{Mark}}$ and $\mathcal{S}_{2\text{-mem}}$ is **inherently quantitative** ($\varepsilon > 0$)—and as Theorem S2d proves, the quantitative ratio is **unbounded** already at horizon $n = 3$!

#### Theorem S2d (Quantitative Unbounded Separation: $\mathcal{S}_{\mathrm{Mark}}$ vs. $\mathcal{S}_{2\text{-mem}}$ at $n = 3$)
Let $m = 2^r$ ($r \ge 0$), $M := 2m = 2^{r+1}$, and let $H_m \in \{-1, +1\}^{m \times m}$ be the Walsh–Hadamard matrix ($H_m^T H_m = m I_m$). Define the $M \times M$ **zero-balanced Hadamard block matrix**
$$
A_M := \begin{pmatrix} H_m & -H_m \\ -H_m & H_m \end{pmatrix} \in \{-1, +1\}^{M \times M}.
$$
Fix any $\eta \in (0, 1/2]$ (e.g. $\eta = 1/2$) and any symmetric mean-zero grid $G = \{g_1, \dots, g_M\} \subset [-\eta, +\eta]$ of $M$ distinct nonzero values (e.g. $g_j = \eta \frac{2j - M - 1}{M - 1}$ for $M \ge 2$). Define the $[-1, 1]$-bounded process $X^{(M)}$ at horizon $n = 3$:
- $X_0 = 0$; $X_1 \sim \mathrm{Unif}(G)$.
- Given $X_1 = g_i \in G$: transition to $X_2 \sim \mathrm{Unif}(G)$ with probability $1 - \eta$ (each $g_j$ gets prob $\frac{1-\eta}{M}$), to absorbing $+1$ with probability $\frac{\eta + g_i}{2}$, and to absorbing $-1$ with probability $\frac{\eta - g_i}{2}$.
- At $t = 3$: if $X_2 = \pm 1$, $X_3 = X_2$; if $(X_1, X_2) = (g_i, g_j) \in G^2$, set
  $$
  X_3 := g_j + (1 - \eta) A_M(i, j) \in [-1, +1].
  $$

Then:
1. $X^{(M)}$ is an exact martingale up to $t = 2$, an exact $(\mathcal{S}_{1\text{-probe}}, 0)$-MPP ($\mathbb{E}[X_{t+1} \mid X_t] = X_t$ for all $t$), and an exact peacock.
2. Every time-inhomogeneous space-time hitting time $\tau_A \in \mathcal{S}_{\mathrm{Mark}}$ (and even every randomized space-time hitting time) satisfies
   $$
   \big|\mathbb{E}[X_{\tau_A}^{(M)}] - \mathbb{E}[X_0^{(M)}]\big| \le (1 - \eta)^2 \frac{\sqrt{2}}{4\sqrt{M}}.
   $$
3. Yet the 2-step memory stopping time continuing at $t = 2$ iff $A_M(i, j) = +1$ achieves
   $$
   \mathbb{E}[X_{T^*}^{(M)}] - \mathbb{E}[X_0^{(M)}] = \frac{(1 - \eta)^2}{2}.
   $$
   Hence the separation ratio is at least
   $$
   \frac{\sup_{\tau \in \mathcal{S}_{2\text{-mem}}} |\mathbb{E}[X_\tau^{(M)}] - \mathbb{E}[X_0^{(M)}]|}{\sup_{\tau \in \mathcal{S}_{\mathrm{Mark}}} |\mathbb{E}[X_\tau^{(M)}] - \mathbb{E}[X_0^{(M)}]|} \ge \sqrt{2M} \xrightarrow{M \to \infty} +\infty.
   $$
   *(At $M = 2, \eta = 1/2$: exact ratio $= 2 = \sqrt{4}$, with $\sup_{\mathcal{S}_{\mathrm{Mark}}} = \frac{1}{16}$ vs $\sup_{\mathcal{S}_{2\text{-mem}}} = \frac{1}{8}$. At $M = 4, \eta = 1/2$: exact $\sup_{\mathcal{S}_{\mathrm{Mark}}} = \frac{1}{32}$ vs $\sup_{\mathcal{S}_{2\text{-mem}}} = \frac{1}{8}$, exact ratio $= 4$. At $M = 8, \eta = 1/2$: exact ratio $= 4 = \sqrt{16}$, tight to the bound!)*

*Proof.*
(1) Since $|g_j| \le \eta$, $|X_3| \le \eta + (1 - \eta) = 1$, and $\frac{\eta \pm g_i}{2} \ge 0$. $\mathbb{E}[X_1] = 0$, and $\mathbb{E}[X_2 \mid X_1 = g_i] = (1-\eta)\cdot 0 + \frac{\eta+g_i}{2}(1) + \frac{\eta-g_i}{2}(-1) = g_i$, so $(X_0, X_1, X_2)$ is an exact martingale. Every row and column of $A_M$ sums to $0$ (since $A_M = \begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix} \otimes H_m$ has $\mathbf{1}^T A_M = 0$ and $A_M \mathbf{1} = 0$), and conditional on $X_2 = g_j \in G$, $X_1$ is uniform on $G$; hence $\mathbb{E}[X_3 - X_2 \mid X_2 = g_j] = 0$.

(2) Let $\tau \in \mathcal{S}_{\mathrm{Mark}}$ (or randomized Markov stopping time with continuation probabilities $u_i \in [0, 1]$ at $(1, g_i)$ and $v_j \in [0, 1]$ at $(2, g_j)$, and $p_0 \in [0, 1]$ at $(0, 0)$). Since $(X_0, X_1, X_2)$ is a martingale, Lemma 0.1 gives
$$
\mathbb{E}[X_\tau^{(M)} - X_0^{(M)}] = p_0 \frac{(1 - \eta)^2}{M^2} u^T A_M v.
$$
Now compute the spectral norm of $A_M = \begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix} \otimes H_m$: the singular values of $\begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}$ are $2$ and $0$, and all singular values of $H_m$ equal $\sqrt{m}$, so $\|A_M\|_2 = 2\sqrt{m} = \sqrt{2M}$. Let $\bar{u} := \frac{1}{M}\sum_{i=1}^M u_i \in [0, 1]$ and $\tilde{u} := u - \bar{u}\mathbf{1}$, and similarly $\tilde{v} := v - \bar{v}\mathbf{1}$. Since $A_M \mathbf{1} = 0$ and $\mathbf{1}^T A_M = 0$, we have $u^T A_M v = \tilde{u}^T A_M \tilde{v}$. Because $u_i \in [0, 1]$, we have $u_i^2 \le u_i$, so
$$
\|\tilde{u}\|_2^2 = \sum_{i=1}^M u_i^2 - M \bar{u}^2 \le M \bar{u} (1 - \bar{u}) \le \frac{M}{4},
$$
and similarly $\|\tilde{v}\|_2 \le \frac{\sqrt{M}}{2}$. By Cauchy–Schwarz (sharpened Lindsey's lemma),
$$
|u^T A_M v| = |\tilde{u}^T A_M \tilde{v}| \le \|A_M\|_2 \|\tilde{u}\|_2 \|\tilde{v}\|_2 \le \sqrt{2M} \cdot \frac{\sqrt{M}}{2} \cdot \frac{\sqrt{M}}{2} = \frac{\sqrt{2}}{4} M^{3/2}.
$$
Multiplying by $p_0 (1-\eta)^2 / M^2 \le (1-\eta)^2 / M^2$ gives the claimed bound.

(3) Exactly half ($M^2/2$) of the entries of $A_M$ equal $+1$ (since every row sums to $0$), so continuing iff $A_M(i, j) = +1$ gives $\frac{M^2/2}{M^2} (1 - \eta)^2 = \frac{(1-\eta)^2}{2}$. Dividing gives $\frac{1/2}{\sqrt{2}/(4\sqrt{M})} = \sqrt{2M}$. $\square$

---

### Theorem S3 ($k$-Step Memory Hierarchy & Exact Peacock Separation)

We extend Theorem S2 to **every** $k \ge 1$ in two ways: an exact ($\varepsilon = 0$) $k$-probe separation via $(k+1)$-bit XOR parity, and a quantitative unbounded separation for *all* $k$-memory hitting times $\mathcal{S}_{k\text{-mem}}$ vs. $\mathcal{S}_{(k+1)\text{-mem}}$.

#### Theorem S3a (Exact $k$-Step Probe Hierarchy via $(k+1)$-Bit XOR Parity)
Fix any integer $k \ge 1$, set horizon $n = k + 2$, and let $\eta := \frac{1}{2(k+1)} \in (0, 1/4]$ (or any $\eta \in (0, 1/2]$). Define the $[-1, 1]$-bounded process $X^{(k,\mathrm{XOR})}$ on $G = \{-\eta, +\eta\}$:
- $X_0 = 0$; $X_1 \sim \mathrm{Unif}\{-\eta, +\eta\}$.
- For each $t = 1, \dots, k$:
  - If $X_t \in \{-1, +1\}$, stay absorbed: $X_{t+1} = X_t$.
  - If $X_t = g \in \{-\eta, +\eta\}$, transition to $-\eta$ w.p. $\frac{1-\eta}{2}$, to $+\eta$ w.p. $\frac{1-\eta}{2}$, and to absorbing $\mathrm{sgn}(g) \cdot 1$ w.p. $\eta$.
- At $t = k + 2$:
  - If $X_{k+1} \in \{-1, +1\}$, set $X_{k+2} = X_{k+1}$.
  - If $X_1, \dots, X_{k+1} \in G$ (event $\mathcal{E}_G$, probability $(1 - \eta)^k$), set
    $$
    X_{k+2} := X_{k+1} + (1 - \eta) \prod_{t=1}^{k+1} \mathrm{sgn}(X_t) \in [-1, +1].
    $$

Then:
1. $(X_0, \dots, X_{k+1})$ is an exact martingale, and at $t = k+1$, for **every** proper subset $J \subsetneq \{1, \dots, k+1\}$ (in particular, the last $k$ values $(X_2, \dots, X_{k+1})$),
   $$
   \mathbb{E}\big[X_{k+2} - X_{k+1} \;\big|\; (X_t)_{t \in J}\big] = 0 \quad \text{a.s.}
   $$
   Consequently, $X^{(k,\mathrm{XOR})}$ is an **exact $(\mathcal{S}_{k\text{-probe}}, 0)$-MPP** and an **exact peacock**.
2. Yet the $(k+1)$-step memory probe $T^* \in \mathcal{S}_{(k+1)\text{-probe}}$ that continues at $t = k+1$ iff $X_1, \dots, X_{k+1} \in G$ and $\prod_{t=1}^{k+1} \mathrm{sgn}(X_t) = +1$ achieves a **constant** gap independent of $k$:
   $$
   \mathbb{E}[X_{T^*}^{(k,\mathrm{XOR})}] - \mathbb{E}[X_0^{(k,\mathrm{XOR})}] = \frac{1}{2}(1 - \eta)^{k+1} = \frac{1}{2}\left(1 - \frac{1}{2(k+1)}\right)^{k+1} \ge \frac{9}{32} > 0.2812.
   $$

*Proof.*
(1) For $g \in \{-\eta, +\eta\}$, $\mathbb{E}[X_{t+1} \mid X_t = g] = \frac{1-\eta}{2}(-\eta) + \frac{1-\eta}{2}(+\eta) + \eta \, \mathrm{sgn}(g) = \eta \, \mathrm{sgn}(g) = g$, so $(X_0, \dots, X_{k+1})$ is an exact martingale. On $\mathcal{E}_G = \{X_1, \dots, X_{k+1} \in G\}$, each trajectory $(g_1, \dots, g_{k+1}) \in G^{k+1}$ has identical probability $\frac{1}{2} \left(\frac{1-\eta}{2}\right)^k = \frac{(1-\eta)^k}{2^{k+1}}$, so conditioned on $\mathcal{E}_G$, $(\mathrm{sgn}(X_1), \dots, \mathrm{sgn}(X_{k+1}))$ are i.i.d. Rademacher. For any proper subset $J \subsetneq \{1, \dots, k+1\}$, pick $r \in \{1, \dots, k+1\} \setminus J$. If $X_t = \pm 1$ for some $t \in J$, then $\mathbf{1}_{\mathcal{E}_G} = 0$ automatically. On the complementary event $\{X_t \in G \text{ for all } t \in J\}$, the transition law within $G$ is symmetric under $\mathrm{sgn}(X_r) \mapsto -\mathrm{sgn}(X_r)$ (leaving the survival probability to $k+1$ and the distribution of $(X_t)_{t \in J}$ invariant), so $\mathbb{P}(\mathcal{E}_G \cap \{\mathrm{sgn}(X_r) = +1\} \mid (X_t)_{t \in J}) = \mathbb{P}(\mathcal{E}_G \cap \{\mathrm{sgn}(X_r) = -1\} \mid (X_t)_{t \in J})$. Hence $\mathbb{E}[\mathbf{1}_{\mathcal{E}_G} \prod_{t=1}^{k+1}\mathrm{sgn}(X_t) \mid (X_t)_{t \in J}] = 0$ a.s. Since $1 \le k$, $X$ is 1-step Markov calibrated and hence a peacock by Lemma 0.2.

(2) Half of the $2^{k+1}$ trajectories in $\mathcal{E}_G$ have parity $+1$, each with drift $+(1 - \eta)$, giving $\frac{1}{2}(1-\eta)^k(1-\eta) = \frac{1}{2}(1-\eta)^{k+1}$. Set $m = k + 1 \ge 2$. Since $m \ln(1 - \frac{1}{2m}) = -\sum_{j=1}^\infty \frac{1}{j 2^j m^{j-1}}$ is strictly increasing in $m \ge 2$, the minimum is attained at $k = 1$ ($m = 2$), giving $\frac{1}{2}(3/4)^2 = \frac{9}{32}$. $\square$

#### Theorem S3b (Quantitative Unbounded Separation: $\mathcal{S}_{k\text{-mem}}$ vs. $\mathcal{S}_{(k+1)\text{-mem}}$ for Every $k \ge 1$)
Fix any $k \ge 1$ and $M = 2m = 2^{r+1} \ge 2$, set $n = k + 2$, $\eta = \frac{1}{2(k+1)}$, and let $G = \{g_1, \dots, g_M\} \subset [-\eta, +\eta]$ be a symmetric mean-zero grid of $M$ distinct nonzero points. Define $X^{(k, M)}$ by:
- $X_0 = 0$; $X_1 \sim \mathrm{Unif}(G)$.
- For $t = 1, \dots, k$: $\pm 1$ are absorbing; from $X_t = g \in G$, transition to $\mathrm{Unif}(G)$ w.p. $1 - \eta$, to $+1$ w.p. $\frac{\eta + g}{2}$, and to $-1$ w.p. $\frac{\eta - g}{2}$.
- At $t = k + 2$: on $\mathcal{E}_G = \{X_1, \dots, X_{k+1} \in G\}$, set $X_{k+2} := X_{k+1} + (1 - \eta) A_M(X_1, X_{k+1})$; otherwise $X_{k+2} = X_{k+1}$.

Then $X^{(k, M)}$ is an exact $(\mathcal{S}_{k\text{-probe}}, 0)$-MPP and peacock, **every** $k$-step memory hitting time $\tau \in \mathcal{S}_{k\text{-mem}}$ satisfies
$$
\big|\mathbb{E}[X_\tau^{(k, M)}] - \mathbb{E}[X_0^{(k, M)}]\big| \le (1 - \eta)^{k+1} \frac{\sqrt{2}}{4\sqrt{M}},
$$
yet the $(k+1)$-step stopping time continuing on $\{A_M(X_1, X_{k+1}) = +1\}$ achieves $\frac{1}{2}(1-\eta)^{k+1} \ge \frac{9}{32}$, giving separation ratio $\ge \sqrt{2M} \to \infty$.

*Proof.* As in Theorem S2d, $(X_0, \dots, X_{k+1})$ is an exact martingale, and on $\mathcal{E}_G$ the tuple $(X_1, \dots, X_{k+1})$ is uniform on $G^{k+1}$ with total probability $(1 - \eta)^k$. For any $\tau \in \mathcal{S}_{k\text{-mem}}$, the continuation indicator on $\mathcal{E}_G$ has the form
$$
\mathbf{1}_{\{\tau > k+1\}}(x_1, \dots, x_{k+1}) = \prod_{t=0}^{k+1} h_t\big(x_{(t-k+1)_+}, \dots, x_t\big), \qquad h_t \in \{0, 1\}.
$$
Crucially, **no factor** $h_t$ depends on both $x_1$ and $x_{k+1}$: all factors with $t \le k$ depend only on $(x_1, \dots, x_k)$, and $h_{k+1}$ depends only on $(x_2, \dots, x_{k+1})$. Thus we may factor
$$
\mathbf{1}_{\{\tau > k+1\}}(x_1, \dots, x_{k+1}) = u(x_1, \dots, x_k) \cdot v(x_2, \dots, x_{k+1}), \qquad u, v \in \{0, 1\}.
$$
Conditioning on any fixed middle tuple $z = (x_2, \dots, x_k) \in G^{k-1}$, the sharpened Lindsey bound from Theorem S2d gives $|\sum_{x_1, x_{k+1} \in G} u(x_1, z) A_M(x_1, x_{k+1}) v(z, x_{k+1})| \le \frac{\sqrt{2}}{4} M^{3/2}$. Averaging uniformly over all $M^{k-1}$ choices of $z \in G^{k-1}$ yields
$$
\big|\mathbb{E}[X_\tau^{(k, M)} - X_0^{(k, M)}]\big| \le \frac{(1 - \eta)^{k+1}}{M^{k+1}} \cdot M^{k-1} \cdot \frac{\sqrt{2}}{4} M^{3/2} = (1 - \eta)^{k+1} \frac{\sqrt{2}}{4\sqrt{M}}.
$$
Meanwhile, continuing iff $A_M(X_1, X_{k+1}) = +1$ gives $\frac{1}{2}(1-\eta)^{k+1} \ge \frac{9}{32}$. $\square$

---

## 2. No-Universal-Polynomial-Checklist Theorem (Unconditional Impossibility)

Can *any* fixed polynomial-size (or sub-exponential) checklist $\mathcal{F}$ of stopping times universally certify that a bounded process is close to a martingale? We prove unconditionally that the answer is **NO**—both in exact zero-violation form (via polytope extreme points) and in quantitative $\varepsilon$-approximate form with a **linear-time, $O(1)$-space** exploiting stopping time (via Walsh–Fourier / Parseval analysis).

### Canonical Binary-Tree Setting

Fix a horizon $n \ge 1$ and $\delta \in (0, 1)$ (canonical choice: $\delta = 1/2$). Let $\Omega := \{-1, +1\}^{n-1}$ with uniform probability $\mathbb{P}(\omega) = 2^{-(n-1)}$, and write $N := 2^{n-1}$. Define the scaled symmetric random walk
$$
M_0 := 0, \qquad M_t(\omega) := \frac{\delta}{n} \sum_{i=1}^t \omega_i \in [-\delta, +\delta] \quad (1 \le t \le n-1).
$$
For any drift function $d : \{-1, +1\}^{n-1} \to [-(1-\delta), +(1-\delta)]$, define the $[-1, 1]$-bounded process $X^{(d)}$ by
$$
X_t^{(d)}(\omega) := M_t(\omega) \quad (0 \le t \le n-1), \qquad X_n^{(d)}(\omega) := M_{n-1}(\omega) + d(\omega).
$$
Notice two essential properties:
1. **Natural filtration equals the bit filtration**: Because $\omega_i = \frac{n}{\delta}(M_i - M_{i-1})$ for $1 \le i \le n-1$, the natural filtration $\mathcal{F}_t = \sigma(X_0^{(d)}, \dots, X_t^{(d)})$ equals $\sigma(\omega_1, \dots, \omega_t)$ for all $t \le n-1$, **independent of $d$**!
2. **Exact linear functional representation**: Because $(X_0^{(d)}, \dots, X_{n-1}^{(d)})$ is an exact martingale, Lemma 0.1 gives, for **every** deterministic or randomized stopping time $\tau \in \mathcal{S}_{\mathrm{all}}^{\mathrm{rand}}$,
   $$
   \mathbb{E}[X_\tau^{(d)} - X_0^{(d)}] = \mathbb{E}\big[v_\tau(\omega) \, d(\omega)\big] = \frac{1}{N} \langle v_\tau, d \rangle,
   $$
   where $v_\tau(\omega) := \mathbb{P}(\tau = n \mid \omega) = \mathbb{P}(\tau > n-1 \mid \omega) \in [0, 1]$.

### Theorem 2A (Exact Zero-Violation Impossibility: Polytope Extreme-Point Bound)
Let $n \ge 1$, $\delta \in (0, 1)$, and let $\mathcal{F} \subseteq \mathcal{S}_{\mathrm{all}}^{\mathrm{rand}}$ be **any** finite family of (deterministic or randomized) stopping times on the canonical binary tree of size $m := |\mathcal{F}| < 2^{n-1}$. Then there exists a drift $d^* : \{-1, +1\}^{n-1} \to [-(1-\delta), +(1-\delta)]$ such that the $[-1, 1]$-bounded process $X = X^{(d^*)}$ satisfies:
1. **Exact zero violation on the entire checklist**: $\mathbb{E}[X_\tau] = \mathbb{E}[X_0] = 0$ for **every** $\tau \in \mathcal{F}$.
2. **Large optimal stopping gap**: There exists a deterministic stopping time $T^* \in \mathcal{S}_{\mathrm{all}}$ with
   $$
   \mathbb{E}[X_{T^*}] - \mathbb{E}[X_0] \ge \frac{1 - \delta}{2} \left(1 - \frac{|\mathcal{F}|}{2^{n-1}}\right),
   $$
   and total predictable $L^1$ drift $D_1(X) = \mathbb{E}[|d^*|] \ge (1 - \delta)\left(1 - \frac{|\mathcal{F}|}{2^{n-1}}\right)$.

*(For $\delta = 1/2$, the gap is at least $\frac{1}{4}(1 - |\mathcal{F}|/2^{n-1})$; as $\delta \downarrow 0$, it approaches $\frac{1}{2}(1 - |\mathcal{F}|/2^{n-1})$, which is sharp when $\tau \equiv n \in \mathcal{F}$ since any zero-mean $[-1, 1]$-valued random variable $Z$ has $\mathbb{E}[Z_+] = \frac{1}{2}\mathbb{E}[|Z|] \le \frac{1}{2}$.)*

*Proof.* Set $N := 2^{n-1}$ and $R := 1 - \delta > 0$. Define the linear map $L : \mathbb{R}^N \to \mathbb{R}^m$ by $(L d)_\tau := \langle v_\tau, d \rangle$ for $\tau \in \mathcal{F}$, and consider the compact convex polytope
$$
P := \big\{d \in [-R, R]^N : L d = 0\big\}.
$$
Because $m < N$, the subspace $\ker L$ has dimension $\ge N - m \ge 1$, so there exists a nonzero vector $w \in \ker L$. Since $\alpha w \in P$ for sufficiently small $\alpha > 0$, we have $\max_{d \in P} \langle w, d \rangle \ge \alpha \|w\|_2^2 > 0$. Because $P$ is a nonempty compact polytope, the linear functional $d \mapsto \langle w, d \rangle$ attains its maximum at an **extreme point (vertex)** $d^* \in P$.

At any vertex $d^*$ of $P = \{d \in \mathbb{R}^N : Ld = 0,\; -R \le d_\omega \le R \;\forall \omega\}$, there must exist $N$ linearly independent active constraints. At most $m$ of these can come from the equality constraints $Ld = 0$. Therefore, at least $N - m$ of the box constraints $|d_\omega^*| \le R$ must be active (tight), meaning
$$
\big|\{\omega \in \{-1, +1\}^{n-1} : |d^*(\omega)| = R\}\big| \ge N - m.
$$
Consequently,
$$
D_1(X^{(d^*)}) = \mathbb{E}[|d^*|] = \frac{1}{N} \sum_{\omega} |d^*(\omega)| \ge \frac{N - m}{N} R = (1 - \delta)\left(1 - \frac{|\mathcal{F}|}{2^{n-1}}\right).
$$
Since $d^* \in P \iff -d^* \in P$, replacing $d^*$ by $-d^*$ if necessary ensures $\mathbb{E}[d_+^*] \ge \mathbb{E}[d_-^*]$, whence
$$
\mathbb{E}[d_+^*] \ge \frac{1}{2}\big(\mathbb{E}[d_+^*] + \mathbb{E}[d_-^*]\big) = \frac{1}{2} \mathbb{E}[|d^*|] \ge \frac{1 - \delta}{2}\left(1 - \frac{|\mathcal{F}|}{2^{n-1}}\right).
$$
Defining $T^* := n - 1 + \mathbf{1}_{\{d^*(\omega) > 0\}} \in \mathcal{S}_{\mathrm{all}}$ achieves $\mathbb{E}[X_{T^*}^{(d^*)} - X_0^{(d^*)}] = \mathbb{E}[d_+^*]$, while $L d^* = 0$ ensures $\mathbb{E}[X_\tau^{(d^*)} - X_0^{(d^*)}] = 0$ for all $\tau \in \mathcal{F}$. $\square$

### Theorem 2B (Quantitative $\varepsilon$-Approximate Impossibility with Linear-Time Exploiting Stopping Time)
Let $n \ge 2$, $\delta \in (0, 1)$, and $\varepsilon > 0$. For **any** fixed checklist $\mathcal{F} \subseteq \mathcal{S}_{\mathrm{all}}^{\mathrm{rand}}$ of (deterministic or randomized) stopping times on the canonical binary tree satisfying
$$
|\mathcal{F}| < \frac{4 \varepsilon^2}{(1 - \delta)^2} (2^{n-1} - 1),
$$
there exists a nonempty subset $S^* \subseteq \{1, \dots, n-1\}$ such that the parity process $X^{(S^*)} := X^{(d_{S^*})}$ with $d_{S^*}(\omega) := (1 - \delta) \prod_{i \in S^*} \omega_i$ satisfies:
1. $X^{(S^*)}$ is an **$({\mathcal{F}}, \varepsilon)$-MPP**: $\sup_{\tau \in \mathcal{F}} |\mathbb{E}[X_\tau^{(S^*)}] - \mathbb{E}[X_0^{(S^*)}]| \le \varepsilon$ (and in fact, averaging yields $\sup_{\tau \in \mathcal{F}} |\mathbb{E}[X_\tau^{(S^*)}] - \mathbb{E}[X_0^{(S^*)}]| \le \frac{1-\delta}{2}\sqrt{\frac{|\mathcal{F}|}{2^{n-1}-1}}$).
2. Yet the **linear-time ($O(n)$), constant-space ($O(1)$)** deterministic parity stopping time
   $$
   T^* := n - 1 + \mathbf{1}_{\{\prod_{i \in S^*} \mathrm{sgn}(X_i - X_{i-1}) = +1\}} \in \mathcal{S}_{\mathrm{all}}
   $$
   achieves
   $$
   \mathbb{E}[X_{T^*}^{(S^*)}] - \mathbb{E}[X_0^{(S^*)}] = \frac{1 - \delta}{2}
   $$
   ($= \frac{1}{4}$ for $\delta = \frac{1}{2}$, and $\to \frac{1}{2}$ as $\delta \downarrow 0$).

In particular, for **any** polynomial-size checklist $|\mathcal{F}| = \mathrm{poly}(n)$, there exists a parity process $X^{(S^*)}$ that fools the entire checklist up to exponentially small error $O(\mathrm{poly}(n) \cdot 2^{-n/2})$ yet is defeated with constant gain $\frac{1-\delta}{2}$ by a 1-bit-memory linear-time stopping time.

*Proof.* The Walsh–Fourier characters $\chi_S(\omega) := \prod_{i \in S} \omega_i$ ($S \subseteq \{1, \dots, n-1\}$) form an orthonormal basis of $L^2(\{-1, +1\}^{n-1}, \mathrm{Unif})$. For any $\tau \in \mathcal{F}$ with $v_\tau \in [0, 1]^N$ and $p := \mathbb{E}[v_\tau] = \widehat{v_\tau}(\emptyset) \in [0, 1]$, Parseval's identity and $v_\tau^2 \le v_\tau$ give
$$
\sum_{\emptyset \ne S \subseteq [n-1]} \widehat{v_\tau}(S)^2 = \mathbb{E}[v_\tau^2] - (\mathbb{E}[v_\tau])^2 = \mathrm{Var}(v_\tau) \le p(1 - p) \le \frac{1}{4}.
$$
Notice that $\mathbb{E}[X_\tau^{(S)} - X_0^{(S)}] = (1 - \delta) \widehat{v_\tau}(S)$.
- **Counting / Markov bound**: For each fixed $\tau \in \mathcal{F}$, let $B_\tau := \{S \ne \emptyset : (1 - \delta)|\widehat{v_\tau}(S)| > \varepsilon\}$. By Parseval, $|B_\tau| \varepsilon^2 \le \sum_{S \in B_\tau} (1 - \delta)^2 \widehat{v_\tau}(S)^2 \le \frac{(1 - \delta)^2}{4}$, so $|B_\tau| \le \frac{(1 - \delta)^2}{4 \varepsilon^2}$. Therefore
  $$
  \Big|\bigcup_{\tau \in \mathcal{F}} B_\tau\Big| \le \sum_{\tau \in \mathcal{F}} |B_\tau| \le |\mathcal{F}| \cdot \frac{(1 - \delta)^2}{4 \varepsilon^2} < 2^{n-1} - 1.
  $$
  Hence there exists a nonempty $S^* \notin \bigcup_{\tau \in \mathcal{F}} B_\tau$, which satisfies $|\mathbb{E}[X_\tau^{(S^*)} - X_0^{(S^*)}]| \le \varepsilon$ for **every** $\tau \in \mathcal{F}$.
- **Averaging bound**: Summing Parseval over $\tau \in \mathcal{F}$ gives $\sum_{S \ne \emptyset} \sum_{\tau \in \mathcal{F}} \widehat{v_\tau}(S)^2 \le |\mathcal{F}|/4$, so by pigeonhole some $S^* \ne \emptyset$ has $\max_{\tau \in \mathcal{F}} \widehat{v_\tau}(S^*)^2 \le \sum_{\tau \in \mathcal{F}} \widehat{v_\tau}(S^*)^2 \le \frac{|\mathcal{F}|}{4(2^{n-1}-1)}$, yielding $|\mathbb{E}[X_\tau^{(S^*)}]| \le \frac{1-\delta}{2}\sqrt{\frac{|\mathcal{F}|}{2^{n-1}-1}}$.
- **Linear-time exploitation**: Since $S^* \ne \emptyset$, $\chi_{S^*}(\omega)$ takes $+1$ and $-1$ with equal probability $1/2$. As $T^*$ observes $X_1, \dots, X_{n-1}$, it maintains a single sign bit $b_t \in \{-1, +1\}$ (multiplying by $\mathrm{sgn}(X_i - X_{i-1}) = \omega_i$ whenever $i \in S^*$) and continues at $t = n-1$ iff $b_{n-1} = +1$. Thus $\mathbb{E}[X_{T^*}^{(S^*)} - X_0^{(S^*)}] = (1 - \delta)\mathbb{E}[\mathbf{1}_{\{\chi_{S^*} = +1\}} \chi_{S^*}] = \frac{1-\delta}{2}$. $\square$

---

## 3. Distance-to-True-Martingale Separation (MPP $\not\implies$ Close to a Martingale)

A central question in Aldous's problem is whether being an $(\mathcal{S}, \varepsilon)$-MPP for a natural or computationally bounded class $\mathcal{S}$ implies that $X$ is close (in $d_{\infty, 1}$, $\mathcal{AW}_1$, or $D_1$) to a true martingale. We prove sharp **unconditional** and **cryptographic** separations.

### Theorem 3A (Unconditional Distance-to-Martingale Separation & Sharp $\Theta(\sqrt{n})$ Drift under $k$-Step Calibration)

1. **Checklist-to-Martingale-Distance Separation**: For any fixed checklist $\mathcal{F} \subseteq \mathcal{S}_{\mathrm{all}}^{\mathrm{rand}}$ of size $|\mathcal{F}| < 2^{n-1}$ and any $\delta \in (0, 1)$, the process $X = X^{(d^*)}$ of Theorem 2A is an **exact $(\mathcal{F}, 0)$-MPP**, yet by Lemma 0.3(2),
   $$
   d_{\infty, 1}(X, \mathcal{M}_n) \ge \mathcal{AW}_1^{\sup}(X, \mathcal{M}_n) \ge \frac{1}{2} D_1(X) \ge \frac{1 - \delta}{2}\left(1 - \frac{|\mathcal{F}|}{2^{n-1}}\right) = \Omega(1).
   $$
2. **Universal $\sqrt{n}$ Ceiling under 1-Step Markov Calibration**: Every $[-1, 1]$-bounded process $X_0, \dots, X_n$ satisfying $\mathbb{E}[X_{t+1} \mid X_t] = X_t$ a.s. for all $t \in \{0, \dots, n-1\}$ necessarily satisfies
   $$
   D_1(X) \le \sqrt{n}.
   $$
   *(Thus $D_1(X) = \Omega(n)$ is impossible for any 1-step Markov calibrated bounded process!)*
3. **Matching Sharp $\Theta(\sqrt{n})$ Lower Bound for Exact $k$-Step Calibrated Processes**: For every integer $m \ge 1$ and $k \ge 1$, set horizon $n := 2m + k$ and $L := \lceil \sqrt{m} \rceil$. There exists an explicit finite-support $[-1, 1]$-bounded process $X^{(m, k)}$ with deterministic $X_0 = 0$ such that:
   - $X^{(m, k)}$ is an **exact $(\mathcal{S}_{k\text{-probe}}, 0)$-MPP** ($\mathbb{E}[X_{t+1} - X_t \mid X_{(t-k+1)_+}, \dots, X_t] = 0$ a.s. for all $t \in \{0, \dots, n-1\}$) and an **exact peacock**;
   - Yet its total predictable $L^1$ drift and adapted Wasserstein distance grow as $\Theta(\sqrt{n})$ (for any $k = O(m)$, e.g. $k \le n/4$):
     $$
     D_1(X^{(m, k)}) \ge \frac{m + 1}{4 \lceil \sqrt{m} \rceil} > \frac{\sqrt{m}}{6}, \qquad
     \mathcal{AW}_1^{\ell_1}(X^{(m, k)}, \mathcal{M}_n) \ge \frac{1}{2} D_1(X^{(m, k)}) \ge \frac{m + 1}{8 \lceil \sqrt{m} \rceil} > \frac{\sqrt{m}}{12},
     $$
     and $d_{\infty, 1}(X^{(m, k)}, \mathcal{M}_n) \ge \mathcal{AW}_1^{\sup}(X^{(m, k)}, \mathcal{M}_n) \ge \frac{m + 1}{16 \lceil \sqrt{m} \rceil^2} > \frac{1}{36}$.

*Proof.*
(1) Immediate from Theorem 2A and Lemma 0.3(2) since $D_1(X^{(d^*)}) = \mathbb{E}[|d_{n-1}|] \ge (1 - \delta)(1 - |\mathcal{F}|/2^{n-1})$.

(2) Since $\mathbb{E}[X_{t+1} - X_t \mid X_t] = 0$, the increments are orthogonal to $X_t$:
$$
\mathbb{E}[X_{t+1}^2] - \mathbb{E}[X_t^2] = \mathbb{E}[(X_{t+1} - X_t)^2] + 2\,\mathbb{E}\big[X_t \underbrace{\mathbb{E}[X_{t+1} - X_t \mid X_t]}_{= 0}\big] = \mathbb{E}[(X_{t+1} - X_t)^2].
$$
By conditional Jensen's inequality, $\mathbb{E}[d_t^2] = \mathbb{E}[(\mathbb{E}[X_{t+1} - X_t \mid \mathcal{F}_t])^2] \le \mathbb{E}[(X_{t+1} - X_t)^2]$. Summing from $t = 0$ to $n-1$ and using $X_t \in [-1, 1]$ gives
$$
\sum_{t=0}^{n-1} \mathbb{E}[d_t^2] \le \sum_{t=0}^{n-1} \big(\mathbb{E}[X_{t+1}^2] - \mathbb{E}[X_t^2]\big) = \mathbb{E}[X_n^2] - \mathbb{E}[X_0^2] \le 1.
$$
By Cauchy–Schwarz, $D_1(X) = \sum_{t=0}^{n-1} \mathbb{E}[|d_t|] \le \sqrt{n} \sqrt{\sum_{t=0}^{n-1} \mathbb{E}[d_t^2]} \le \sqrt{n}$.

(3) **Explicit Construction of $X^{(m, k)}$**: Let $\xi_1, \dots, \xi_m$ be i.i.d. Rademacher random variables ($\mathbb{P}(\xi_i = \pm 1) = 1/2$), and let $S_r := \sum_{j=1}^r \xi_j$ ($S_0 = 0$).
- **Phase 1 ($t = 0, \dots, m$, bit revelation)**: $X_0 := 0$, $X_t := \frac{1}{2m} S_t \in [-1/2, +1/2]$ for $1 \le t \le m$. Note that $\xi_1, \dots, \xi_m \in \mathcal{F}_m = \sigma(X_0, \dots, X_m)$.
- **Phase 2 ($t = m + 1$, amnesia bridge)**: Given $X_m \in [-1/2, +1/2]$, transition independently of the past (given $X_m$) to:
  - $X_{m+1} = 0$ with probability $1/2$;
  - $X_{m+1} = +1$ (absorbing) with probability $\frac{1 + 2X_m}{4} \in [0, 1/2]$;
  - $X_{m+1} = -1$ (absorbing) with probability $\frac{1 - 2X_m}{4} \in [0, 1/2]$.
- **Phase 3 ($t = m + 2, \dots, m + k$, $k$-step padding)**: $X_t := X_{m+1}$ (if $k = 1$, this phase is empty).
- **Phase 4 ($t = m + k + 1, \dots, 2m + k$, replaying revealed bits at scale $1/L$)**:
  - On $\{X_{m+1} = \pm 1\}$: stay absorbed ($X_t = X_{m+1}$ for all $t$).
  - On $\{X_{m+1} = 0\}$: let $\sigma := \inf\{r \ge 0 : |S_r| = L\} \wedge m$. For $r = 1, \dots, m$, set
    $$
    X_{m+k+r} := \frac{1}{L} S_{r \wedge \sigma} \in [-1, +1].
    $$
    (Because $S_r$ changes by $\pm 1$, $S_{r \wedge \sigma} \in \{-L, \dots, +L\}$, so $X_t \in [-1, +1]$ always.)

**Verification of Exact $k$-Step Calibration**:
- For $t < m$: $\mathbb{E}[\Delta_t \mid \mathcal{F}_t] = \frac{1}{2m}\mathbb{E}[\xi_{t+1}] = 0$.
- For $t = m$: $\mathbb{E}[X_{m+1} \mid \mathcal{F}_m] = \frac{1}{2}(0) + \frac{1+2X_m}{4}(+1) + \frac{1-2X_m}{4}(-1) = X_m$.
- For $m < t < m + k$: $\Delta_t = 0$ identically.
- For $t = m + k + r - 1$ ($1 \le r \le m$): The $k$-window is $W_t := (X_{t-k+1}, \dots, X_t) = (X_{m+r}, \dots, X_{m+k+r-1})$. Crucially, $m + r \ge m + 1$, so $W_t$ lies entirely inside $\{X_{m+1}, \dots, X_{m+k+r-1}\}$. Note that $\Delta_t = 0$ on $\{X_{m+1} \ne 0\} \cup \{\sigma < r\}$, while on $\{X_{m+1} = 0\}$ we have $W_t = f_r(\xi_1, \dots, \xi_{r-1})$ for a deterministic function $f_r$ (each coordinate of $W_t$ is either $0$ or $\frac{1}{L} S_{j \wedge \sigma}$ for some $j \le r - 1$). By Phase 2, $\mathbb{P}(X_{m+1} = 0 \mid \xi_1, \dots, \xi_m) = \frac{1}{2}$ identically, so the indicator $\mathbf{1}_{\{X_{m+1} = 0\}}$ is independent of $(\xi_1, \dots, \xi_m)$; hence $\xi_r$ is independent of $(\xi_1, \dots, \xi_{r-1}, \mathbf{1}_{\{X_{m+1} = 0\}})$. Since $\{\sigma \ge r\} = \{\max_{1 \le j \le r-1} |S_j| < L\}$ depends only on $(\xi_1, \dots, \xi_{r-1})$, for every Borel set $B \subseteq \mathbb{R}^k$ we have
  $$
  \mathbb{E}\big[\mathbf{1}_{\{W_t \in B\}} \Delta_t\big]
  = \frac{1}{L} \mathbb{E}\big[\mathbf{1}_{\{f_r(\xi_1, \dots, \xi_{r-1}) \in B\}} \mathbf{1}_{\{\sigma \ge r\}} \mathbf{1}_{\{X_{m+1} = 0\}} \xi_r\big]
  = \frac{1}{L} \mathbb{E}\big[\mathbf{1}_{\{f_r(\xi_1, \dots, \xi_{r-1}) \in B\}} \mathbf{1}_{\{\sigma \ge r\}} \mathbf{1}_{\{X_{m+1} = 0\}}\big] \cdot \underbrace{\mathbb{E}[\xi_r]}_{= 0} = 0.
  $$
  Hence $\mathbb{E}[\Delta_t \mid W_t] = 0$ a.s.
Thus $X^{(m, k)}$ is an exact $(\mathcal{S}_{k\text{-probe}}, 0)$-MPP and a peacock.

**Exact Lower Bound on $D_1$ and $\mathcal{AW}_1$**:
On $\{X_{m+1} = 0\}$, since $\xi_1, \dots, \xi_m \in \mathcal{F}_m$, at step $t = m + k + r - 1$ the increment $\Delta_t = \frac{1}{L}\mathbf{1}_{\{X_{m+1}=0, \, \sigma \ge r\}} \xi_r$ is **$\mathcal{F}_t$-measurable**, so $|d_t| = \frac{1}{L} \mathbf{1}_{\{X_{m+1} = 0, \, \sigma \ge r\}}$. Therefore
$$
D_1(X^{(m, k)}) = \sum_{r=1}^m \frac{1}{2L} \mathbb{P}(\sigma \ge r).
$$
For each $r \in \{1, \dots, m\}$, Kolmogorov's maximal inequality applied to the zero-mean random walk $S_1, \dots, S_{r-1}$ gives
$$
\mathbb{P}(\sigma < r) = \mathbb{P}\Big(\max_{1 \le j \le r-1} |S_j| \ge L\Big) \le \frac{\mathbb{E}[S_{r-1}^2]}{L^2} = \frac{r - 1}{L^2} \le \frac{r - 1}{m}
$$
(using $L = \lceil \sqrt{m} \rceil \ge \sqrt{m}$). Hence $\mathbb{P}(\sigma \ge r) \ge 1 - \frac{r-1}{m}$. Note also that $L = \lceil \sqrt{m} \rceil \le \frac{3}{2}\sqrt{m}$ for every integer $m \ge 1$ (checked directly for $m \in \{1, 2, 3\}$ since $1 \le 1.5$, $2 \le \frac{3}{\sqrt{2}} \approx 2.121$, $2 \le \frac{3\sqrt{3}}{2} \approx 2.598$; and for $m \ge 4$, $\lceil \sqrt{m} \rceil < \sqrt{m} + 1 \le \frac{3}{2}\sqrt{m}$). Summing over $r = 1, \dots, m$ yields
$$
D_1(X^{(m, k)}) \ge \frac{1}{2L} \sum_{r=1}^m \left(1 - \frac{r - 1}{m}\right) = \frac{m + 1}{4L} = \frac{m + 1}{4\lceil \sqrt{m} \rceil} > \frac{m}{4 \cdot \frac{3}{2}\sqrt{m}} = \frac{\sqrt{m}}{6}.
$$
By Lemma 0.3(3), $\mathcal{AW}_1^{\ell_1}(X^{(m,k)}, \mathcal{M}_n) \ge \frac{1}{2} D_1(X^{(m,k)}) \ge \frac{m+1}{8\lceil\sqrt{m}\rceil} > \frac{\sqrt{m}}{12}$. Finally, consider the stopping time $T^* \in \mathcal{S}_{\mathrm{all}}$ that stops at $t = m + k$ on $\{X_{m+1} = \pm 1\} \cup \{X_{m+1} = 0,\, S_{m \wedge \sigma} \le 0\}$ and continues to $t = 2m + k$ on $\{X_{m+1} = 0,\, S_{m \wedge \sigma} > 0\}$ (valid because $\xi_1, \dots, \xi_m \in \mathcal{F}_m \subseteq \mathcal{F}_{m+k}$). Since $\mathbb{E}[X_{m+1} \mathbf{1}_{\{X_{m+1} = \pm 1\}}] = \mathbb{E}[X_{m+1}] = 0$ and $S_{m \wedge \sigma}$ is symmetric with $|S_{m \wedge \sigma}| \le L$, optional stopping on the martingale $S_r^2 - r$ gives $\mathbb{E}[S_{m \wedge \sigma}^2] = \mathbb{E}[m \wedge \sigma] = \sum_{r=1}^m \mathbb{P}(\sigma \ge r) \ge \frac{m+1}{2}$, hence $\mathbb{E}[|S_{m \wedge \sigma}|] \ge \frac{1}{L}\mathbb{E}[S_{m \wedge \sigma}^2] \ge \frac{m+1}{2L}$. Using $L^2 \le \frac{9}{4} m$, we obtain
$$
\mathbb{E}[X_{T^*}] = \frac{1}{2L}\mathbb{E}\big[(S_{m \wedge \sigma})_+\big] = \frac{1}{4L}\mathbb{E}[|S_{m \wedge \sigma}|] \ge \frac{m + 1}{8 L^2} = \frac{m + 1}{8 \lceil \sqrt{m} \rceil^2} > \frac{1}{18}.
$$
By Lemma 0.3(1), $d_{\infty, 1}(X^{(m,k)}, \mathcal{M}_n) \ge \mathcal{AW}_1^{\sup}(X^{(m,k)}, \mathcal{M}_n) \ge \frac{1}{2} \mathbb{E}[X_{T^*}] \ge \frac{m+1}{16\lceil\sqrt{m}\rceil^2} > \frac{1}{36}$. $\square$

---

### Theorem 3B (Conditional Cryptographic Separation from Any PRG / One-Way Function)

Assume the existence of a cryptographically secure pseudorandom generator (PRG) $G : \{0, 1\}^\lambda \to \{0, 1\}^{4\lambda}$ against non-uniform polynomial-size circuits $\mathrm{P}/\mathrm{poly}$ (which exists under the existence of any one-way function by Håstad–Impagliazzo–Levin–Luby 1999, or directly from any PRF family $\{F_K\}$ via $G(K) := (F_K(\langle 1 \rangle), \dots, F_K(\langle 4\lambda \rangle))$). That is, $G$ is uniformly computable in $\mathrm{poly}(\lambda)$ time and for every polynomial-size circuit family $\{D_\lambda\}$,
$$
\mathrm{Adv}^{\mathrm{PRG}}_G(D_\lambda) := \big|\Pr_{K \leftarrow \{0,1\}^\lambda}[D_\lambda(G(K)) = 1] - \Pr_{U \leftarrow \{0,1\}^{4\lambda}}[D_\lambda(U) = 1]\big| \le \mathrm{negl}(\lambda).
$$

**Construction of the Process $X^{(\lambda)}$ (Horizon $n := 4\lambda + 1$, Deterministic $X_0 = 0$)**:
Sample independently $K \leftarrow \{0, 1\}^\lambda$, $J \leftarrow \{1, 2, \dots, 4\lambda\}$, and $\sigma_0 \leftarrow \{-1, +1\}$ uniformly at random. Compute $(Y_1, \dots, Y_{4\lambda}) := G(K)$ and set $b_i := (-1)^{Y_i} \in \{-1, +1\}$. Define $X^{(\lambda)} = (X_0, X_1, \dots, X_{4\lambda + 1})$ by:
- $X_0 := 0$;
- $X_1 := \sigma_0 \frac{J}{16\lambda} \in [-\frac{1}{4}, +\frac{1}{4}] \setminus \{0\}$;
- For $1 \le t \le J - 1$: $X_{t+1} := X_1 + \frac{1}{16\lambda} \sum_{i=1}^t b_i \in [-\frac{1}{2}, +\frac{1}{2}]$;
- At $t = J$: $X_{J+1} := X_J + \frac{1}{2} b_J \in [-1, +1]$;
- For $J + 1 < t \le 4\lambda + 1$: $X_t := X_{J+1}$ (absorbed).

**Theorem 3B.** Under the PRG assumption above (with *no* extra injectivity or structural assumption on $G$), the uniformly $\mathrm{poly}(n)$-time samplable $[-1, 1]$-bounded process $X^{(\lambda)}$ satisfies:
1. **Computational $(\mathrm{P}/\mathrm{poly}, \mathrm{negl}(n))$-MPP**: For every stopping time $T$ computable by a $\mathrm{P}/\mathrm{poly}$ circuit family (at each step $t$, a poly-size circuit maps $(X_0, \dots, X_t)$ to $\{\mathrm{STOP}, \mathrm{CONT}\}$),
   $$
   \big|\mathbb{E}[X_T^{(\lambda)}] - \mathbb{E}[X_0^{(\lambda)}]\big| \le \mathrm{negl}(n).
   $$
2. **Exponential-Time Exploitability**: There exists an $(\mathcal{F}_t)$-stopping time $T^*$ (computable in $2^\lambda \cdot \mathrm{poly}(\lambda)$ time) such that
   $$
   \mathbb{E}[X_{T^*}^{(\lambda)}] - \mathbb{E}[X_0^{(\lambda)}] \ge \frac{3}{16} - \mathrm{negl}(n).
   $$
3. **$\Omega(1)$ Distance to Every True Martingale**:
   $$
   D_1(X^{(\lambda)}) \ge \frac{3}{8}, \qquad d_{\infty, 1}(X^{(\lambda)}, \mathcal{M}_n) \ge \mathcal{AW}_1^{\sup}(X^{(\lambda)}, \mathcal{M}_n) \ge \frac{3}{32} - \mathrm{negl}(n).
   $$

*Proof.*
First verify boundedness: $|X_1| \le \frac{4\lambda}{16\lambda} = \frac{1}{4}$, $|\frac{1}{16\lambda}\sum_{i=1}^{J-1} b_i| \le \frac{4\lambda}{16\lambda} = \frac{1}{4}$, so $|X_t| \le \frac{1}{2}$ for $t \le J$ and $|X_t| \le \frac{1}{2} + \frac{1}{2} = 1$ for all $t$.

(1) **Reduction to PRG Security**: Let $\widetilde{X}^{(\lambda)}$ be the ideal process obtained by replacing $G(K)$ with a uniformly random string $U \leftarrow \{0, 1\}^{4\lambda}$ (with $\tilde{b}_i := (-1)^{U_i}$ i.i.d. Rademacher independent of $(J, \sigma_0)$). Clearly $\widetilde{X}^{(\lambda)}$ is an **exact true martingale** with $\widetilde{X}_0^{(\lambda)} = 0$: $\mathbb{E}[\widetilde{X}_1] = \mathbb{E}[\sigma_0]\mathbb{E}[J/(16\lambda)] = 0$, and for $t \ge 1$ the increment is either $0$, $\frac{1}{16\lambda}\tilde{b}_t$, or $\frac{1}{2}\tilde{b}_J$, all conditionally zero-mean given $\sigma(J, \sigma_0, \tilde{b}_1, \dots, \tilde{b}_{t-1})$. Thus $\mathbb{E}[\widetilde{X}_T^{(\lambda)}] = 0$ for every stopping time $T$.

Given any $\mathrm{P}/\mathrm{poly}$ stopping time $T$, construct a randomized poly-size circuit distinguisher $D(z)$ on input $z \in \{0, 1\}^{4\lambda}$:
1. Sample $J \leftarrow \{1, \dots, 4\lambda\}$ and $\sigma_0 \leftarrow \{-1, +1\}$ uniformly, and build the trajectory $(W_0, \dots, W_{4\lambda+1})$ from $z$ using the exact formula above.
2. Simulate $T$ on $(W_0, \dots, W_{4\lambda+1})$ to obtain $W_T \in [-1, 1]$.
3. Output $1$ with probability $\frac{1 + W_T}{2} \in [0, 1]$ (and $0$ otherwise).

Then $\Pr[D(G(K)) = 1] = \frac{1 + \mathbb{E}[X_T^{(\lambda)}]}{2}$ and $\Pr[D(U) = 1] = \frac{1 + \mathbb{E}[\widetilde{X}_T^{(\lambda)}]}{2} = \frac{1}{2}$. By an averaging argument, fixing the internal coins of $D$ to the best choice yields a deterministic poly-size circuit $D'$ with
$$
\frac{1}{2}\big|\mathbb{E}[X_T^{(\lambda)}] - \mathbb{E}[X_0^{(\lambda)}]\big| = \big|\Pr[D(G(K)) = 1] - \Pr[D(U) = 1]\big| \le \mathrm{Adv}^{\mathrm{PRG}}_G(D') \le \mathrm{negl}(\lambda) = \mathrm{negl}(n).
$$

(2) & (3) **Information-Theoretic Entropy Chain-Rule Lower Bound**: Notice that $X_1 = \sigma_0 \frac{J}{16\lambda}$ uniquely reveals $J = 16\lambda |X_1|$ at $t = 1$, and for $1 \le i \le J - 1$, $X_{i+1} - X_i = \frac{1}{16\lambda} b_i$ uniquely reveals $b_i$ (hence $Y_i$). Thus $(J, Y_1, \dots, Y_{J-1})$ is $\mathcal{F}_J$-measurable!

Let $Y = (Y_1, \dots, Y_{4\lambda}) = G(K)$ for $K \leftarrow \{0, 1\}^\lambda$. Since $Y$ is a deterministic function of $K$, its Shannon entropy satisfies $H(Y) \le H(K) = \lambda$. By the chain rule of Shannon entropy,
$$
\frac{1}{4\lambda} \sum_{j=1}^{4\lambda} H(Y_j \mid Y_{<j}) = \frac{H(Y)}{4\lambda} \le \frac{\lambda}{4\lambda} = \frac{1}{4},
$$
where $Y_{<j} := (Y_1, \dots, Y_{j-1})$. For each $j$ and prefix $y_{<j}$, let $p_j(y_{<j}) := \Pr[Y_j = 1 \mid Y_{<j} = y_{<j}] \in [0, 1]$, and let $\mu_j(y_{<j}) := \mathbb{E}[b_j \mid Y_{<j} = y_{<j}] = 1 - 2p_j(y_{<j})$. Because the binary entropy function $h_2(p) := -p\log_2 p - (1-p)\log_2(1-p)$ is concave on $[0, 1/2]$ and on $[1/2, 1]$ with $h_2(0) = h_2(1) = 0$ and $h_2(1/2) = 1$, it dominates the piecewise-linear tent $1 - |2p - 1|$:
$$
h_2(p) \ge 1 - |2p - 1| \iff |1 - 2p| \ge 1 - h_2(p) \qquad \forall p \in [0, 1].
$$
Taking expectation over $Y_{<j}$ and averaging uniformly over $J \in \{1, \dots, 4\lambda\}$ yields
$$
\mathbb{E}\big[|\mu_J(Y_{<J})|\big] = \frac{1}{4\lambda} \sum_{j=1}^{4\lambda} \mathbb{E}\big[|1 - 2p_j(Y_{<j})|\big] \ge 1 - \frac{1}{4\lambda} \sum_{j=1}^{4\lambda} H(Y_j \mid Y_{<j}) \ge 1 - \frac{1}{4} = \frac{3}{4}.
$$
Since $J$ and $Y_{<J}$ are $\mathcal{F}_J$-measurable and $(J, \sigma_0)$ is independent of $K$, we have $\mathbb{E}[X_{J+1} - X_J \mid \mathcal{F}_J] = \frac{1}{2} \mu_J(Y_{<J})$, which immediately gives
$$
D_1(X^{(\lambda)}) \ge \mathbb{E}\Big[\big|\mathbb{E}[X_{J+1} - X_J \mid \mathcal{F}_J]\big|\Big] = \frac{1}{2} \mathbb{E}[|\mu_J(Y_{<J})|] \ge \frac{3}{8}.
$$
Now define the exponential-time $(\mathcal{F}_t)$-stopping time $T^*$: never stop before $t = J$; at $t = J$, enumerate all $2^\lambda$ seeds $K' \in \{0, 1\}^\lambda$ matching $Y_{<J}$ to compute the exact conditional expectation $\mu_J(Y_{<J})$; if $\mu_J(Y_{<J}) > 0$ continue to $t = J + 1$ (and stop), else stop at $t = J$.

Applying part (1) to the two trivial $\mathrm{poly}(\lambda)$-time stopping times $T_1 := J$ and $T_2 := J + 1$ (valid since $J = 16\lambda|X_1|$ is known at $t = 1$) gives $|\mathbb{E}[X_J - X_0]| \le \mathrm{negl}(n)$ and $|\mathbb{E}[X_{J+1} - X_0]| \le \mathrm{negl}(n)$, hence $|\frac{1}{2}\mathbb{E}[\mu_J(Y_{<J})]| = |\mathbb{E}[X_{J+1} - X_J]| \le \mathrm{negl}(n)$. Using $x_+ = \frac{|x| + x}{2}$,
$$
\mathbb{E}[X_{T^*}^{(\lambda)} - X_0^{(\lambda)}] = \mathbb{E}[X_J - X_0] + \frac{1}{2} \mathbb{E}\big[(\mu_J(Y_{<J}))_+\big] = \frac{1}{4}\mathbb{E}[|\mu_J(Y_{<J})|] + \frac{1}{4}\mathbb{E}[\mu_J(Y_{<J})] + \mathbb{E}[X_J - X_0] \ge \frac{3}{16} - \mathrm{negl}(n).
$$
Finally, Lemma 0.3(1) yields $d_{\infty, 1}(X^{(\lambda)}, \mathcal{M}_n) \ge \mathcal{AW}_1^{\sup}(X^{(\lambda)}, \mathcal{M}_n) \ge \frac{1}{2} G_{\mathrm{two}}(X^{(\lambda)}) \ge \frac{3}{32} - \mathrm{negl}(n)$. $\square$

---

## 4. Sharpness of the Drift-vs-Stopping-Gap Factor

How tightly does the total predictable $L^1$ drift $D_1(X) = \sum_{t=0}^{n-1} \mathbb{E}[|d_t|]$ relate to the optional stopping gap $G_{\mathrm{two}}(X) = \sup_{\tau \in \mathcal{S}_{\mathrm{all}}} |\mathbb{E}[X_\tau] - \mathbb{E}[X_0]|$? We determine the **exact worst-case constants** to the integer.

### Theorem 4 (Exact Sharp Constants for $D_1(X) / G_{\mathrm{two}}(X)$)
For every horizon $n \ge 1$ and every bounded process $X = (X_0, \dots, X_n)$ on $(\Omega, (\mathcal{F}_t)_{t=0}^n, \mathbb{P})$:
1. **Universal Two-Sided Bounds**:
   $$
   G_{\mathrm{two}}(X) \;\le\; D_1(X) \;\le\;
   \begin{cases}
   (2n - 1)\, G_{\mathrm{two}}(X) & \text{if } \mathcal{F}_0 \text{ is trivial (deterministic } X_0\text{)}, \\
   2n\, G_{\mathrm{two}}(X) & \text{for general } \mathcal{F}_0 \text{ (random } X_0\text{)}.
   \end{cases}
   $$
   Moreover, in terms of the oscillation $\mathrm{Osc}(X) = \sup_\tau \mathbb{E}[X_\tau] - \inf_\tau \mathbb{E}[X_\tau]$,
   $$
   D_1(X) \le n \, \mathrm{Osc}(X),
   $$
   which is sharp for all $n \ge 1$ (even for trivial $\mathcal{F}_0$ when $n = 1$, e.g. $X = (0, \delta)$ has $D_1 = \mathrm{Osc} = \delta$, and for all $n \ge 1$ with general $\mathcal{F}_0$ via part (2)).

2. **Exact Matching Lower Bounds (Sharpness)**:
   - **Lower bound $D_1(X) = G_{\mathrm{two}}(X)$**: Attained by the deterministic monotone process $X_t = \frac{t}{n} \in [0, 1]$ ($D_1 = 1$, $G_{\mathrm{two}} = 1$).
   - **Upper bound $D_1(X) = (2n - 1) G_{\mathrm{two}}(X)$ (trivial $\mathcal{F}_0$)**: Attained for every $n \ge 1$ and $\delta \in (0, 1]$ by the deterministic alternating process
     $$
     X_0 = 0, \qquad X_t = (-1)^{t-1} \delta \quad (1 \le t \le n),
     $$
     which has $D_1(X) = \delta + (n-1)(2\delta) = (2n - 1)\delta$ and $G_{\mathrm{two}}(X) = \delta$.
   - **Upper bound $D_1(X) = 2n\, G_{\mathrm{two}}(X)$ and $D_1(X) = n\,\mathrm{Osc}(X)$ (general $\mathcal{F}_0$)**: Attained for every $n \ge 1$ and $\delta \in (0, 1]$ by $X_0 \sim \mathrm{Unif}\{-\delta, +\delta\}$ and $X_t := (-1)^t X_0$ ($0 \le t \le n$), which has $D_1(X) = 2n\delta$, $G_{\mathrm{two}}(X) = \delta$, and $\mathrm{Osc}(X) = 2\delta$.

3. **Unboundedness for the One-Sided Gap $G_{\mathrm{one}}(X)$**: Neither $D_1(X)$ nor even the positive predictable drift $D_1^+(X) := \sum_{t=0}^{n-1} \mathbb{E}[(d_t)_+]$ can be bounded by any multiple of $G_{\mathrm{one}}(X)$. Indeed, the deterministic horizon-$2$ process $(X_0, X_1, X_2) = (0, -1, 0)$ has $G_{\mathrm{one}}(X) = \max(0, -1, 0) = 0$, while $D_1^+(X) = 1$ and $D_1(X) = 2$.

*Proof.*
(1) **Lower bound**: For any $\tau \in \mathcal{S}_{\mathrm{all}}$, Lemma 0.1 gives $|\mathbb{E}[X_\tau - X_0]| = |\sum_{t=0}^{n-1} \mathbb{E}[\mathbf{1}_{\{\tau > t\}} d_t]| \le \sum_{t=0}^{n-1} \mathbb{E}[|d_t|] = D_1(X)$. Taking $\sup_\tau$ gives $G_{\mathrm{two}}(X) \le D_1(X)$.

**Upper bound**: For each $t \in \{0, \dots, n-1\}$, define the two $(\mathcal{F}_s)$-stopping times
$$
\tau_t^+ := t + \mathbf{1}_{\{d_t > 0\}} \in \{t, t+1\}, \qquad \tau_t^- := t + \mathbf{1}_{\{d_t < 0\}} \in \{t, t+1\}.
$$
(Valid stopping times since $\{d_t > 0\}, \{d_t < 0\} \in \mathcal{F}_t$.) By Lemma 0.1,
$$
\mathbb{E}[X_{\tau_t^+} - X_t] = \mathbb{E}[\mathbf{1}_{\{d_t > 0\}} d_t] = \mathbb{E}[(d_t)_+], \qquad
\mathbb{E}[X_{\tau_t^-} - X_t] = \mathbb{E}[\mathbf{1}_{\{d_t < 0\}} d_t] = -\mathbb{E}[(d_t)_-].
$$
Subtracting the two identities eliminates $\mathbb{E}[X_t]$:
$$
\mathbb{E}[|d_t|] = \mathbb{E}[(d_t)_+] + \mathbb{E}[(d_t)_-] = \mathbb{E}[X_{\tau_t^+}] - \mathbb{E}[X_{\tau_t^-}] = \big(\mathbb{E}[X_{\tau_t^+}] - \mathbb{E}[X_0]\big) - \big(\mathbb{E}[X_{\tau_t^-}] - \mathbb{E}[X_0]\big).
$$
From the middle expression, $\mathbb{E}[|d_t|] \le \mathrm{Osc}(X)$, so summing over $t = 0, \dots, n-1$ gives $D_1(X) \le n \, \mathrm{Osc}(X)$. From the right-hand side, $\mathbb{E}[|d_t|] \le 2 \, G_{\mathrm{two}}(X)$ for every $t \in \{0, \dots, n-1\}$, which yields $D_1(X) \le 2n \, G_{\mathrm{two}}(X)$ in general.

When $\mathcal{F}_0$ is trivial, $d_0 = \mathbb{E}[X_1 - X_0]$ is deterministic, so $\mathbb{E}[|d_0|] = |\mathbb{E}[X_1 - X_0]| \le G_{\mathrm{two}}(X)$ (factor $1$ instead of $2$ at $t = 0$). Summing $1 + 2(n - 1)$ gives $D_1(X) \le (2n - 1) G_{\mathrm{two}}(X)$.

(2) **Verification of matching lower bounds**:
- For $X_0 = 0, X_t = (-1)^{t-1}\delta$ ($1 \le t \le n$): $|d_0| = \delta$, $|d_t| = |X_{t+1} - X_t| = 2\delta$ for $1 \le t \le n-1$, so $D_1(X) = \delta + 2(n-1)\delta = (2n-1)\delta$. Since $X_t \in \{-\delta, 0, +\delta\}$ for all $t$, $|\mathbb{E}[X_\tau] - 0| \le \delta$ for all $\tau$, and $\tau \equiv 1$ achieves $+\delta$, so $G_{\mathrm{two}}(X) = \delta$.
- For $X_0 \sim \mathrm{Unif}\{-\delta, +\delta\}$ and $X_t = (-1)^t X_0$: $|d_t| = 2\delta$ a.s. for all $t \in \{0, \dots, n-1\}$, so $D_1(X) = 2n\delta$. Since $X_t \in \{-\delta, +\delta\}$ and $\mathbb{E}[X_0] = 0$, every stopping time satisfies $\mathbb{E}[X_\tau] \in [-\delta, +\delta]$; stopping at $t = 0$ if $X_0 = +\delta$ and at $t = 1$ if $X_0 = -\delta$ gives $X_\tau \equiv +\delta$ (and the opposite gives $-\delta$), so $G_{\mathrm{two}}(X) = \delta$ and $\mathrm{Osc}(X) = 2\delta$.

(3) Immediate by inspection of $(0, -1, 0)$: $d_0 = -1, d_1 = +1$, $D_1^+ = 1$, $D_1 = 2$, $G_{\mathrm{one}} = \max(0, -1, 0) = 0$. $\square$

---

## 5. Computational Hardness of Optimal Stopping Verification

We characterize the computational complexity of verifying whether a discrete-time bounded process has a large optional stopping gap across both **explicit** finite-support processes (for restricted stopping classes) and **succinctly represented** processes given by polynomial-size sampling circuits (for all stopping times).

### Theorem 5A (NP-Hardness of Optimal Markov Stopping on Explicit Polynomial-Size Processes at $n = 3$)
Given an **explicit** finite-support $[-1, 1]$-bounded process $X = (X_0, X_1, X_2, X_3)$ at horizon $n = 3$ (listed as a polynomial-size table of trajectories with rational probabilities and values, which is even an exact martingale up to $t = 2$) and a rational threshold $\theta > 0$, deciding whether
$$
\sup_{\tau \in \mathcal{S}_{\mathrm{Mark}}} \big(\mathbb{E}[X_\tau] - \mathbb{E}[X_0]\big) \ge \theta
$$
is **NP-hard** (and remains NP-hard for $\mathcal{S}_{\mathrm{hom}}$ and for randomized Markov stopping times $\mathcal{S}_{\mathrm{Mark}}^{\mathrm{rand}}$; in fact, NP-hard to approximate within $N^{1 - \epsilon}$ for every $\epsilon > 0$).

*Proof.* We give a polynomial-time reduction from **Maximum Independent Set**: given an undirected graph $G = (V, E)$ with $V = \{1, \dots, N\}$ ($N \ge 2$) and integer $K \in \{1, \dots, N\}$, decide whether the independence number $\alpha(G) \ge K$.

Assign each vertex $v \in V$ the distinct rational state $x_v := \frac{v}{4N} \in (0, \frac{1}{4}]$, and let $\mu_1 := \frac{1}{N}\sum_{v=1}^N x_v = \frac{N+1}{8N} \in (0, \frac{1}{4}]$. Construct the explicit $O(N + |E|)$-trajectory process $X^{(G)} = (X_0, X_1, X_2, X_3)$ with $X_0 = 0$:
- At $t = 1$:
  - With probability $1/2$: move to absorbing state $-\mu_1$ ($X_1 = X_2 = X_3 = -\mu_1$).
  - For each $v \in V$, with probability $\frac{1}{2N}$: move to $X_1 = x_v$.
- At $t = 2$, from $X_1 = x_v$ ($v \in V$):
  - With probability $\frac{1}{2N}$: self-loop to $X_2 = x_v$.
  - For each neighbor $u \sim v$ in $G$, with probability $\frac{1}{2N}$: move to $X_2 = x_u$.
  - Let $q_v := 1 - \frac{1 + \deg(v)}{2N} \ge \frac{1}{2}$ (since $1 + \deg(v) \le N$) and $r_v := x_v - \frac{1}{2N}\big(x_v + \sum_{u \sim v} x_u\big)$. Since $0 < x_v \le \frac{1}{4}$ and $0 < \frac{1}{2N}(x_v + \sum_{u \sim v} x_u) \le \frac{1}{8}$, we have $|r_v| \le \frac{1}{4} < \frac{1}{2} \le q_v$. Thus $a_v := \frac{q_v + r_v}{2} > 0$ and $b_v := \frac{q_v - r_v}{2} > 0$ satisfy $a_v + b_v = q_v$ and $a_v - b_v = r_v$. Transition to absorbing $+1$ with probability $a_v$ and absorbing $-1$ with probability $b_v$.
- At $t = 3$:
  - On $(X_1, X_2) = (x_v, x_v)$ (probability $\frac{1}{4N^2}$): set $X_3 := x_v + \frac{1}{2} \in (\frac{1}{2}, \frac{3}{4}]$ (drift $+\frac{1}{2}$).
  - On $(X_1, X_2) = (x_v, x_u)$ with $\{v, u\} \in E$ (probability $\frac{1}{4N^2}$ for each ordered pair): set $X_3 := x_u - \frac{1}{2} \in (-\frac{1}{2}, -\frac{1}{4}]$ (drift $-\frac{1}{2}$).
  - On all other paths ($-\mu_1, \pm 1$): set $X_3 := X_2$ (drift $0$).

**Verification**:
1. **Exact martingale up to $t = 2$, pairwise distinct states, and bounded in $[-1, 1]$**: The states $\{-1, -\mu_1, 0, x_1, \dots, x_N, +1\}$ are pairwise distinct (since $-\mu_1 \in [-\frac{1}{4}, -\frac{1}{8})$ and $x_v = \frac{v}{4N} \in (0, \frac{1}{4}]$). Furthermore, $\mathbb{E}[X_1] = \frac{1}{2}(-\mu_1) + \frac{1}{2}\mu_1 = 0$, and for every $v \in V$, $\mathbb{E}[X_2 \mid X_1 = x_v] = \frac{1}{2N}(x_v + \sum_{u \sim v} x_u) + a_v(+1) + b_v(-1) = \frac{1}{2N}(x_v + \sum_{u \sim v} x_u) + r_v = x_v$. All values lie in $[-1, 1]$, and the total number of trajectories is $1 + 3N + 2|E| = O(N + |E|)$.
2. **Exact Evaluation of Optimal Markov Stopping**: Since $(X_0, X_1, X_2)$ is a martingale, Lemma 0.1 gives, for any randomized time-inhomogeneous Markov stopping time with continuation probabilities $p_0 \in [0, 1]$ at $(0, 0)$, $p_1(v) \in [0, 1]$ at $(1, x_v)$, and $p_2(v) \in [0, 1]$ at $(2, x_v)$,
   $$
   \mathbb{E}[X_\tau^{(G)} - X_0^{(G)}] = \frac{p_0}{8 N^2} \, f(p_1, p_2), \qquad
   f(p_1, p_2) := \sum_{v \in V} p_1(v) p_2(v) - \sum_{(u, v) : \{u, v\} \in E} p_1(u) p_2(v).
   $$
   Because $f(p_1, p_2)$ is bilinear (affine in $p_1$ for fixed $p_2$ and affine in $p_2$ for fixed $p_1$), its maximum over $[0, 1]^N \times [0, 1]^N$ is attained at an extreme point $(\mathbf{1}_{S_1}, \mathbf{1}_{S_2}) \in \{0, 1\}^N \times \{0, 1\}^N$ (deterministic $\tau_A \in \mathcal{S}_{\mathrm{Mark}}$). Let $S := S_1 \cap S_2$. Since $S \times S \subseteq S_1 \times S_2$, every ordered edge in $S \times S$ is also in $S_1 \times S_2$, so
   $$
   f(\mathbf{1}_{S_1}, \mathbf{1}_{S_2}) = |S| - \big|\{(u, v) \in S_1 \times S_2 : \{u, v\} \in E\}\big| \le |S| - 2|E(S)| = f(\mathbf{1}_S, \mathbf{1}_S).
   $$
   Finally, we claim $\max_{S \subseteq V} (|S| - 2|E(S)|) = \alpha(G)$:
   - Any independent set $S$ has $|E(S)| = 0$, giving $|S| - 2|E(S)| = |S|$, so $\max_S (|S| - 2|E(S)|) \ge \alpha(G)$.
   - Conversely, given any $S \subseteq V$, as long as $S$ contains an edge $\{u, v\} \in E(S)$, deleting $u$ reduces $|S|$ by $1$ and reduces $|E(S)|$ by at least $1$, so $|S| - 2|E(S)|$ strictly increases by at least $+1$. Iterating produces an independent set $S' \subseteq S$ with $|S'| \ge |S| - 2|E(S)|$.

   Since $f(\mathbf{1}_S, \mathbf{1}_S)$ is attained by the **time-homogeneous** hitting time $\tau_B \in \mathcal{S}_{\mathrm{hom}}$ with $B = \{x_v : v \notin S\}$ (noting $0 \notin B$), we obtain the exact identity
   $$
   \sup_{\tau \in \mathcal{S}_{\mathrm{hom}}} \big(\mathbb{E}[X_\tau^{(G)}] - \mathbb{E}[X_0^{(G)}]\big)
   = \sup_{\tau \in \mathcal{S}_{\mathrm{Mark}}} \big(\mathbb{E}[X_\tau^{(G)}] - \mathbb{E}[X_0^{(G)}]\big)
   = \sup_{\tau \in \mathcal{S}_{\mathrm{Mark}}^{\mathrm{rand}}} \big(\mathbb{E}[X_\tau^{(G)}] - \mathbb{E}[X_0^{(G)}]\big)
   = \frac{\alpha(G)}{8 N^2}.
   $$
   Setting $\theta := \frac{K}{8 N^2}$ completes the polynomial-time reduction (and inherits Håstad's $N^{1-\epsilon}$ NP-inapproximability of $\alpha(G)$). $\square$

### Theorem 5B (Succinct Sampling Circuits, Exact All-Stopping Verification: NP-Hardness & #P-Hardness at $n = 2$)
Given a polynomial-size Boolean circuit $C : \{0, 1\}^m \to ([-1, 1] \cap \mathbb{Q})^3$ specifying a horizon-$2$ process $(X_0, X_1, X_2) := C(r)$ for uniform $r \leftarrow \{0, 1\}^m$ (with $\mathbb{E}[X_0] = \mathbb{E}[X_1] = \mathbb{E}[X_2] = 0$):
1. Deciding whether $\sup_{\tau \in \mathcal{S}_{\mathrm{all}}} (\mathbb{E}[X_\tau] - \mathbb{E}[X_0]) > 0$ versus $= 0$ (exact martingale verification) is **NP-hard**.
2. Computing the exact rational value $\sup_{\tau \in \mathcal{S}_{\mathrm{all}}} (\mathbb{E}[X_\tau] - \mathbb{E}[X_0])$ is **#P-hard**.

*Proof.* Given any 3SAT formula $\varphi(z_1, \dots, z_k)$, let $m := k + 1$ with uniform seed $r = (z, b) \in \{0, 1\}^k \times \{0, 1\}$, and set $s := (-1)^b \in \{-1, +1\}$. Define the polynomial-size circuit $C_\varphi(z, b)$ outputting
$$
X_0 := 0, \qquad X_1 := \frac{1}{2} s, \qquad X_2 := \frac{1}{2} s \big(1 + \mathbf{1}_{\{\varphi(z) = 1\}}\big) \in \{-1, -\tfrac{1}{2}, +\tfrac{1}{2}, +1\}.
$$
Clearly $\mathbb{E}[X_0] = \mathbb{E}[X_1] = \mathbb{E}[X_2] = 0$ (by symmetry of $s$ independent of $z$). Let $\rho(\varphi) := \Pr_{z \leftarrow \{0,1\}^k}[\varphi(z) = 1] = \frac{\#\mathrm{SAT}(\varphi)}{2^k}$. Because $X_1 = \frac{1}{2} s$ is independent of $z$,
$$
\mathbb{E}[X_2 - X_1 \mid X_1 = +\tfrac{1}{2}] = +\frac{1}{2}\rho(\varphi), \qquad \mathbb{E}[X_2 - X_1 \mid X_1 = -\tfrac{1}{2}] = -\frac{1}{2}\rho(\varphi).
$$
Since $\mathcal{F}_0$ is trivial and $\mathcal{F}_1 = \sigma(X_1)$, the exact Snell envelope gives
$$
\sup_{\tau \in \mathcal{S}_{\mathrm{all}}} \big(\mathbb{E}[X_\tau] - \mathbb{E}[X_0]\big)
= \mathbb{E}\big[(\mathbb{E}[X_2 - X_1 \mid X_1])_+\big]
= \frac{1}{2} \cdot \frac{1}{2}\rho(\varphi)
= \frac{\#\mathrm{SAT}(\varphi)}{4 \cdot 2^k}.
$$
This equals $0$ iff $\varphi$ is unsatisfiable, is strictly positive iff $\varphi$ is satisfiable, and determines $\#\mathrm{SAT}(\varphi)$ exactly. $\square$

### Theorem 5C (Succinct Sampling Circuits, Constant-Gap All-Stopping Verification: $\mathrm{SZK}$-Hardness at $n = 2$)
Given a polynomial-size Boolean circuit $C : \{0, 1\}^m \to ([-1, 1] \cap \mathbb{Q})^3$ specifying a horizon-$2$ process $(X_0, X_1, X_2) := C(r)$ (with $X_0 = 0$ and $\mathbb{E}[X_1] = \mathbb{E}[X_2] = 0$), distinguishing between
- **YES**: $\sup_{\tau \in \mathcal{S}_{\mathrm{all}}} (\mathbb{E}[X_\tau] - \mathbb{E}[X_0]) \ge \frac{1}{6}$, and
- **NO**: $\sup_{\tau \in \mathcal{S}_{\mathrm{all}}} (\mathbb{E}[X_\tau] - \mathbb{E}[X_0]) \le \frac{1}{12}$ (or even $= 0$, exact martingale)

is **$\mathrm{SZK}$-hard** (hard for Statistical Zero Knowledge; and by polarization of Statistical Difference, distinguishing $\ge \frac{1}{4} - 2^{-k}$ from $\le 2^{-k}$ is also $\mathrm{SZK}$-hard).

*Proof.* We reduce from **Statistical Difference** ($\mathrm{SD}$, proved $\mathrm{SZK}$-complete by Sahai–Vadhan 2003): given two Boolean circuits $C_0, C_1 : \{0, 1\}^m \to \{0, 1\}^k$ promised to have either $\mathrm{TV}(C_0(U_m), C_1(U_m)) \ge 2/3$ (YES) or $\mathrm{TV}(C_0(U_m), C_1(U_m)) \le 1/3$ (NO), decide which holds.

Sample independently $b \leftarrow \{-1, +1\}$, $\sigma \leftarrow \{-1, +1\}$, and $r \leftarrow \{0, 1\}^m$. Let $y := C_{(1+b)/2}(r) \in \{0, 1\}^k$, interpreted as an integer $\mathrm{int}(y) \in \{0, 1, \dots, 2^k - 1\}$. Define the polynomial-size circuit outputting
$$
X_0 := 0, \qquad X_1 := \sigma \cdot \frac{\mathrm{int}(y) + 1}{2^{k+1}} \in [-\tfrac{1}{2}, +\tfrac{1}{2}] \setminus \{0\}, \qquad X_2 := X_1 + \frac{1}{2} b \in [-1, +1].
$$
Because $\sigma$ is independent of $(b, y)$, $\mathbb{E}[X_1] = 0$ and $\mathbb{E}[X_2] = \mathbb{E}[X_1] + \frac{1}{2}\mathbb{E}[b] = 0$. Moreover, $|X_1| = \frac{\mathrm{int}(y) + 1}{2^{k+1}}$ determines $y$ uniquely, while $\sigma$ is independent of $b$ given $y$. Letting $p_0(y) := \Pr[C_0(U_m) = y]$ and $p_1(y) := \Pr[C_1(U_m) = y]$, we have $\Pr[Y = y] = \frac{p_0(y) + p_1(y)}{2}$ and
$$
\mathbb{E}[X_2 - X_1 \mid X_1] = \frac{1}{2} \mathbb{E}[b \mid Y = y] = \frac{1}{2} \cdot \frac{p_1(y) - p_0(y)}{p_0(y) + p_1(y)}.
$$
Hence the exact optimal stopping gap is (summing over $y \in \mathrm{supp}(Y) = \{y : p_0(y) + p_1(y) > 0\}$)
$$
\sup_{\tau \in \mathcal{S}_{\mathrm{all}}} \big(\mathbb{E}[X_\tau] - \mathbb{E}[X_0]\big)
= \mathbb{E}\big[(\mathbb{E}[X_2 - X_1 \mid X_1])_+\big]
= \sum_{y \in \mathrm{supp}(Y)} \frac{p_0(y) + p_1(y)}{2} \cdot \frac{1}{2}\left(\frac{p_1(y) - p_0(y)}{p_0(y) + p_1(y)}\right)_+
= \frac{1}{4} \sum_{y \in \{0, 1\}^k} \big(p_1(y) - p_0(y)\big)_+
= \frac{1}{4} \, \mathrm{TV}\big(C_0(U_m), C_1(U_m)\big).
$$
Thus $\mathrm{TV} \ge 2/3 \iff \sup_\tau (\mathbb{E}[X_\tau] - \mathbb{E}[X_0]) \ge 1/6$ and $\mathrm{TV} \le 1/3 \iff \sup_\tau (\mathbb{E}[X_\tau] - \mathbb{E}[X_0]) \le 1/12$ (and $\mathrm{TV} = 0$ iff $X$ is an exact martingale). $\square$

> **Complexity Remark**: Theorem 5C explains why one should *not* expect constant-gap all-stopping verification for succinct horizon-$2$ circuits to be NP-hard: because the gap equals $\frac{1}{4}\mathrm{TV}$ (up to $\mathbb{E}[X_1]$), constant-gap verification at constant horizon sits in $\mathrm{SZK} \subseteq \mathrm{AM} \cap \mathrm{coAM}$, so proving it NP-hard would collapse the polynomial hierarchy. By contrast, exact ($> 0$ vs. $= 0$) verification IS NP-hard (Theorem 5B), and constant-horizon Markov stopping optimization IS NP-hard even for *explicit* tables (Theorem 5A).

---

## 6. Explicit Rational Constructions Catalog (For Python & Lean 4 Verification)

All finite constructions below take exact rational values in $[-1, 1]$ and exact rational probabilities summing to $1$:

| ID | Theorem | Horizon $n$ | Paths & Exact Probabilities | Exact Fooled Class ($\varepsilon = 0$ unless noted) | Exploiting Stopping Time & Exact Gap |
| :--- | :--- | :---: | :--- | :--- | :--- |
| **C-S1a** | Prop. S1a | $2$ | $\frac{1}{2}: (0, 0, 1)$; $\frac{1}{2}: (0, -1, -1)$ | All $\mathcal{S}_{\mathrm{hom}}$ (hence $\mathcal{S}_{\mathrm{int}}, \mathcal{S}_{\mathrm{thresh}}$) | $T \equiv 1 \in \mathcal{S}_{\mathrm{det}}$: $|\Delta| = \frac{1}{2}$ (sharp max) |
| **C-S1b** | Thm. S1c | $3$ | $\frac{1}{2}: (0, 1, \frac{1}{2}, 1)$; $\frac{1}{2}: (0, -1, -\frac{1}{2}, -1)$ | All $\mathcal{S}_{\mathrm{det}} \cup \mathcal{S}_{\mathrm{int}}$ (all intervals $I \subseteq \mathbb{R}$) | $\tau_{\{-1/2\}} \in \mathcal{S}_{\mathrm{hom}}$: $+\frac{1}{4}$ (general $\delta$: $\frac{1-\delta}{2}$) |
| **C-S2a** | Thm. S2a | $3$ | $\frac{1}{4}$ each: $(0, \frac{1}{2}, 1, 1)$, $(0, \frac{1}{2}, 0, 1)$, $(0, -\frac{1}{2}, 0, -1)$, $(0, -\frac{1}{2}, -1, -1)$ | All $\mathcal{S}_{1\text{-probe}}$ ($\mathbb{E}[X_{t+1} \mid X_t] = X_t$) + Peacock | $\tau_{-1/2}^{\le} \in \mathcal{S}_{\mathrm{thresh}}$: $+\frac{1}{4}$ |
| **C-S2b** | Thm. S2b | $3$ | 14 paths on $G = \{-\frac{1}{2}, \frac{1}{6}, \frac{1}{3}\}$ with $D_3$ (each $(g_i, g_j)$ prob $\frac{1}{18}$, $X_3 = g_j + \frac{1}{2}D_3(i,j)$; absorbing $\pm 1$ probs $\frac{1 \pm 2g_i}{12}$) | All $\mathcal{S}_{\mathrm{hom}} \cup \mathcal{S}_{1\text{-probe}}$ + Peacock | $\tau_A \in \mathcal{S}_{\mathrm{Mark}}$: $+\frac{1}{36}$; $\tau \in \mathcal{S}_{2\text{-mem}}$: $+\frac{1}{12}$ |
| **C-S2d** | Thm. S2d | $3$ | $M$-state $A_M$ ($M=2, \eta=\frac{1}{2}, G=\{-\frac{1}{2}, \frac{1}{2}\}$: 6 paths; $M=4, \eta=\frac{1}{2}, G=\{-\frac{1}{2}, -\frac{1}{6}, \frac{1}{6}, \frac{1}{2}\}$: 22 paths) | All $\mathcal{S}_{1\text{-probe}}$ + Peacock; $\sup_{\mathcal{S}_{\mathrm{Mark}}} \le \frac{\sqrt{2}}{16\sqrt{M}}$ | $\tau \in \mathcal{S}_{2\text{-mem}}$: $+\frac{1}{8}$ (ratio $\ge \sqrt{2M}$; $M=2$: $2\times$, $M=4$: $4\times$) |
| **C-S3a** | Thm. S3a | $k+2$ | $G = \{-\eta, \eta\}$, $\eta = \frac{1}{2(k+1)}$, $(k+1)$-bit XOR drift $+(1-\eta)\prod \mathrm{sgn}(X_t)$ ($k=1$: 6 paths, gain $\frac{9}{32}$; $k=2$: 14 paths, gain $\frac{125}{432}$) | All $\mathcal{S}_{k\text{-probe}}$ (and any $k$ of $k+1$ coords!) + Peacock | $\tau \in \mathcal{S}_{(k+1)\text{-probe}}$: $\frac{1}{2}(1-\eta)^{k+1} \ge \frac{9}{32}$ |
| **C-3A** | Thm. 3A(3) | $2m+k$ | $m$-bit reveal ($\pm \frac{1}{2m}$), bridge to $0/\pm 1$, $k$-pad at $0$, replay at step $\frac{1}{\lceil\sqrt{m}\rceil}$ ($m=4, k=2, n=10$: $D_1 = \frac{3}{4}$) | All $\mathcal{S}_{k\text{-probe}}$ + Peacock | $D_1 \ge \frac{m+1}{4\lceil\sqrt{m}\rceil} > \frac{\sqrt{m}}{6}$, $\mathcal{AW}_1^{\ell_1} > \frac{\sqrt{m}}{12}$ |
| **C-4a/b** | Thm. 4 | $n$ | (a) $X_0 = 0, X_t = (-1)^{t-1}$; (b) $X_0 \sim \mathrm{Unif}\{\pm 1\}, X_t = (-1)^t X_0$ | — | Exact sharp ratio $D_1 / G_{\mathrm{two}} = 2n - 1$ (a), $2n$ (b) |
| **C-5A** | Thm. 5A | $3$ | Graph $G = (V, E)$, $x_v = \frac{v}{4N}$, $1 + 3N + 2|E|$ paths | Exact martingale up to $t = 2$ | $\sup_{\mathcal{S}_{\mathrm{hom}}} = \sup_{\mathcal{S}_{\mathrm{Mark}}} = \frac{\alpha(G)}{8N^2}$ |
