# Phase 4 Frontier Theory: $L^p / L \log L$ Phase Transitions, Continuous-Time Breakdown, and Multi-Asset ($\mathbb{R}^d$) Shattering of the Snell-Midpoint Identity

This document pushes the sharpest geometric laws from Phases 1–3 until they genuinely **break**, pinpointing the exact breaking thresholds with tight upper bounds, matching lower bounds, and elementary finite-support counterexamples:

1. **Frontier A ($L^p / L \log L$ Phase Transition & Continuous-Time Breakdown of $\Phi(n)$)**:
   - **Mismatched $L^1$-normalization breaks immediately for $p > 1$**: For every $p \in (1, \infty]$, $\sup_X d_{\infty, p}(X, \mathcal{M}_n) / \mathrm{Osc}_1(X) = +\infty$ already at minimal horizon $n = 2$ (trivial $\mathcal{F}_0$) and $n = 1$ (general $\mathcal{F}_0$), whereas at $n = 1$ with trivial $\mathcal{F}_0$ the ratio equals $\frac{1}{2}$ for all $p \in [1, \infty]$.
   - **Exact $p = 1$ phase transition under terminal Snell-spread normalization $\|N_{n-1}\|_{L^p}$**:
     - For every $p \in (1, \infty]$, $d_{\infty, p}(X, \mathcal{M}_n) / \|N_{n-1}\|_{L^p}$ **collapses to a horizon-independent $O(1)$ constant** sandwiched tightly in $\big[\max(\frac{1}{2}, \frac{1}{2(p-1)^{1/p}}),\, \frac{p}{2(p-1)}\big]$ (exact asymptotic constant $\frac{1}{2(p-1)}$ as $p \downarrow 1$, exact $\frac{1}{2}$ at $p = \infty$, ratio $\le 2$ everywhere).
     - At $p = 1$, Doob's $L \log L$ inequality restores horizon-independence whenever $N_{n-1} \in L \log L$: $d_{\infty, 1}(X, \mathcal{M}_n) \le \frac{e}{2(e-1)}\big(\mathrm{Osc}_1(X) + \mathbb{E}[N_{n-1}\log^+(N_{n-1}/\mathrm{Osc}_1(X))]\big)$.
     - By contrast, the stopping-time distance $d_{\mathrm{opt}, p}(X, \mathcal{M}_n) \le \frac{1}{2}\|N_{n-1}\|_{L^p}$ holds with **exact constant $\frac{1}{2}$ for every $p \in [1, \infty]$** (no blow-up as $p \downarrow 1$).
   - **Continuous-time breakdown**: $\sup_{X \in [-1, 1] \text{ cont.}} d_{\infty, 1}(X, \mathcal{M}_{[0,1]}) / \mathrm{Osc}_{[0,1]}(X) = +\infty$ even over continuous $[-1, 1]$-valued paths (via $\widetilde{X}_t^{(n)} = 2^{-n}\cos(\pi n t) N_t^{(n)}$), and an explicit single continuous $L^1$ process on $[0, 1]$ has $\mathrm{Osc}_{[0,1]}(X) = 1$ yet $d_{\infty, 1}(X, \mathcal{M}_{[0,1]}) = +\infty$.

2. **Frontier C2 (Multi-Asset $\mathbb{R}^d$ Breaking Point of the 1D Constant $\frac{1}{2}$)**:
   - **Deterministic processes (Jung's Theorem)**: In Euclidean $(\mathbb{R}^d, \|\cdot\|_2)$, the 1D constant $\frac{1}{2}$ shatters immediately at $d = 2, n = 2$ to the exact Jung constant $\sqrt{\frac{d}{2(d+1)}}$ ($\frac{1}{\sqrt{3}} \approx 0.5774$ at $d = 2$, $\uparrow \frac{1}{\sqrt{2}}$ as $d \to \infty$), attained by the regular $d$-simplex. In $\ell_1^d$, it holds at $d = 2$ ($\frac{1}{2}$) and breaks at $d = 3$ ($\frac{3}{4}$ on a regular tetrahedron). In $\ell_\infty^d$, deterministic processes **preserve exact $\frac{1}{2}$** in every dimension $d$.
   - **Stochastic processes (Banach-Space $1$-Summing Explosion, already at $n = 2$!)**: Across general adapted $\mathbb{R}^d$-valued processes, the ratio $d_{\mathrm{opt}, \|\cdot\|}(\mathbf{X}, \mathcal{M}_n^d) / \mathrm{Osc}_{\|\cdot\|}^{\mathrm{weak}}(\mathbf{X})$ explodes with dimension $d$ as $\ge \frac{1}{2}\pi_1(\mathrm{id}_{(\mathbb{R}^d, \|\cdot\|)})$:
     - In **$\ell_\infty^d$**: breaks from $\frac{1}{2}$ (deterministic) all the way to **exact $\frac{d}{2}$** for every $d \ge 1$ and $n \ge 2$ (tight upper and lower bounds!).
     - In **$\ell_2^d$**: breaks from $\sqrt{\frac{d}{2(d+1)}} < \frac{1}{\sqrt{2}}$ (deterministic) to $\ge \frac{c_d}{2} \sim \sqrt{\frac{\pi d}{8}}$ (and $\ge \frac{\sqrt{d}}{2}$ via an explicit $2d$-path rational process, with universal upper bound $\le \frac{d}{2}$).
     - In **$\ell_1^d$**: breaks to $\ge \frac{d}{2\,\mathbb{E}[|\sum_{i=1}^d \xi_i|]} \sim \sqrt{\frac{\pi d}{8}}$ (explicit $2^d$-path Rademacher process, exact $1, 1, \frac{4}{3}, \frac{4}{3}, \frac{8}{5}$ for $d = 2..6$, upper bound $\le \frac{d}{2}$).

---

## 1. Frontier A: The $L^p / L \log L$ Phase Transition & Continuous-Time Breakdown

For a finite-horizon adapted process $X = (X_0, \dots, X_n)$ on $(\Omega, (\mathcal{F}_t)_{t=0}^n, \mathbb{P})$ and $p \in [1, \infty]$, define
$$
d_{\infty, p}(X, \mathcal{M}_n) := \inf_{M \in \mathcal{M}_n} \Big\|\max_{0 \le t \le n} |X_t - M_t|\Big\|_{L^p}, \qquad
d_{\mathrm{opt}, p}(X, \mathcal{M}_n) := \inf_{M \in \mathcal{M}_n} \sup_{T \in \mathcal{T}_n} \|X_T - M_T\|_{L^p}.
$$
Recall the Doob decompositions $U_t = M_t^U - A_t^U$, $L_t = M_t^L + A_t^L$ of the upper and lower Snell envelopes, the Snell-midpoint martingale $M_t^* := \frac{1}{2}(M_t^U + M_t^L)$, and the nonnegative Snell-spread martingale $N_t := M_t^U - M_t^L \ge 0$, which satisfies $|X_t - M_t^*| \le \frac{1}{2} N_t$, $N_n = N_{n-1}$ a.s., and $\|N_{n-1}\|_{L^1} = \mathbb{E}[N_0] = \mathrm{Osc}_1(X)$.

### Theorem P4-1 (Immediate Breakdown Under Mismatched $L^1$ Normalization for $p > 1$)
Let $p \in (1, \infty]$.
1. **Horizon $n = 1$ with trivial $\mathcal{F}_0$ (no blow-up)**: For every process $X = (X_0, X_1)$ with deterministic $X_0$,
   $$
   d_{\infty, p}(X, \mathcal{M}_1) = d_{\mathrm{opt}, p}(X, \mathcal{M}_1) = \frac{1}{2}\,\mathrm{Osc}_1(X) \qquad \forall p \in [1, \infty].
   $$
2. **Horizon $n = 1$ with general $\mathcal{F}_0$ (immediate blow-up)**: For any $\epsilon \in (0, 1)$, let $\Omega = \{\omega_1, \omega_2\}$ with $\mathbb{P}(\omega_1) = \epsilon$, $\mathbb{P}(\omega_2) = 1 - \epsilon$, $\mathcal{F}_0 = \mathcal{F}_1 = 2^\Omega$, $(X_0, X_1)(\omega_1) = (0, 1)$, $(X_0, X_1)(\omega_2) = (0, 0)$ (values in $[0, 1]$). Then $\mathrm{Osc}_1(X) = \epsilon$ and
   $$
   \frac{d_{\infty, p}(X, \mathcal{M}_1)}{\mathrm{Osc}_1(X)} = \frac{d_{\mathrm{opt}, p}(X, \mathcal{M}_1)}{\mathrm{Osc}_1(X)} = \frac{1}{2}\epsilon^{-(1 - 1/p)} \xrightarrow{\epsilon \downarrow 0} +\infty.
   $$
3. **Minimal horizon $n = 2$ with trivial $\mathcal{F}_0$ (immediate blow-up)**: For any $\epsilon \in (0, 1)$, let $\Omega = \{A, B\}$ with $\mathbb{P}(A) = 1 - \epsilon$, $\mathbb{P}(B) = \epsilon$, $\mathcal{F}_0 = \{\emptyset, \Omega\}$, $\mathcal{F}_1 = \mathcal{F}_2 = 2^\Omega$, and
   $$
   (X_0, X_1, X_2)(A) = (0, 0, 0), \qquad (X_0, X_1, X_2)(B) = (0, 1, 0) \qquad (\text{bounded in } [0, 1]).
   $$
   Then $\mathrm{Osc}_1(X) = \Gamma_1(X) = \epsilon$, yet
   $$
   \frac{d_{\infty, p}(X, \mathcal{M}_2)}{\mathrm{Osc}_1(X)} \;\ge\; \frac{d_{\mathrm{opt}, p}(X, \mathcal{M}_2)}{\mathrm{Osc}_1(X)} \;\ge\; \frac{1}{2}\,\epsilon^{-(1 - 1/p)} \xrightarrow{\epsilon \downarrow 0} +\infty.
   $$

*Proof.*
(1) Set $M_1 := X_1 - \frac{1}{2}(\mathbb{E}[X_1] - X_0)$ and $M_0 := \mathbb{E}[M_1] = X_0 + \frac{1}{2}(\mathbb{E}[X_1] - X_0)$. Then $|X_0 - M_0| = |X_1 - M_1| = \frac{1}{2}|\mathbb{E}[X_1] - X_0| = \frac{1}{2}\mathrm{Osc}_1(X)$ pointwise everywhere, so $d_{\infty, p} \le \frac{1}{2}\mathrm{Osc}_1(X)$, while $d_{\mathrm{opt}, p} \ge d_{\mathrm{opt}, 1} = \frac{1}{2}\mathrm{Osc}_1(X)$.

(2) Since $\mathcal{F}_0 = \mathcal{F}_1$, every martingale satisfies $M_1 = M_0$, so on $\omega_1$ we have $\max(|0 - M_0(\omega_1)|, |1 - M_0(\omega_1)|) \ge \frac{1}{2}$ (attained at $M_0(\omega_1) = \frac{1}{2}, M_0(\omega_2) = 0$). For $T \equiv 0$ vs. $T \equiv 1$, Minkowski's inequality gives $\max(\|X_0 - M_0\|_{L^p}, \|X_1 - M_0\|_{L^p}) \ge \frac{1}{2}\|X_1 - X_0\|_{L^p} = \frac{1}{2}\epsilon^{1/p}$ (convention $\epsilon^{1/\infty} := 1$). Dividing by $\mathrm{Osc}_1(X) = \epsilon$ gives $\frac{1}{2}\epsilon^{-(1-1/p)}$.

(3) Here $U_0 = \mathbb{E}[X_1] = \epsilon$ and $L_0 = 0$, so $\mathrm{Osc}_1(X) = \Gamma_1(X) = \epsilon$. Since $\mathcal{F}_1 = \mathcal{F}_2$, every martingale satisfies $M_2 = M_1$. Applying Minkowski's inequality to the deterministic stopping times $T \equiv 1$ and $T \equiv 2$ yields
$$
\sup_{T \in \mathcal{T}_2} \|X_T - M_T\|_{L^p} \ge \frac{1}{2}\big(\|X_1 - M_1\|_{L^p} + \|0 - M_1\|_{L^p}\big) \ge \frac{1}{2}\|X_1\|_{L^p} = \frac{1}{2}\epsilon^{1/p}.
$$
Dividing by $\mathrm{Osc}_1(X) = \epsilon$ gives $\frac{1}{2}\epsilon^{-(1 - 1/p)} \to +\infty$. $\square$

---

### Theorem P4-2 (Sharp $L^p$ and $L \log L$ Horizon-Independent Collapse under Snell-Spread Normalization)
For every horizon $n \ge 1$ and every bounded adapted process $X = (X_0, \dots, X_n)$ with nonnegative Snell-spread martingale $N_t = M_t^U - M_t^L$:
1. **Universal $L^p$ Stopping-Time Bound (Exact Constant $\frac{1}{2}$ for All $p \in [1, \infty]$)**:
   $$
   d_{\mathrm{opt}, p}(X, \mathcal{M}_n) \;\le\; \frac{1}{2}\|N_{n-1}\|_{L^p} \qquad \forall p \in [1, \infty],
   $$
   attained with exact equality by $X = (0, 1)$.
2. **Horizon-Independent $L^p$ Pathwise Collapse ($p > 1$) & Tight $p \downarrow 1$ Rate**:
   For every $p \in (1, \infty]$ (with $\frac{p}{2(p-1)} := \frac{1}{2}$ at $p = \infty$),
   $$
   \max\left(\frac{1}{2},\; \frac{1}{2(p - 1)^{1/p}}\right)
   \;\le\; \sup_{n \ge 1,\, X : N_{n-1} \ne 0} \frac{d_{\infty, p}(X, \mathcal{M}_n)}{\|N_{n-1}\|_{L^p}}
   \;\le\; \frac{p}{2(p - 1)}.
   $$
   In particular:
   - As $p \downarrow 1$, both sides are $\frac{1}{2(p - 1)}(1 + o(1))$ (pinning down the exact divergence rate as $p \downarrow 1$);
   - At $p = \infty$, the exact supremum equals $\frac{1}{2}$;
   - For every $p \in (1, \infty]$, the upper and lower bounds match within a universal factor of at most $2$ (maximum ratio $2$ at $p = 2$).
3. **Horizon-Independent $L \log L$ Restoration at $p = 1$**:
   Whenever $\mathrm{Osc}_1(X) > 0$,
   $$
   d_{\infty, 1}(X, \mathcal{M}_n)
   \;\le\; \frac{e}{2(e - 1)} \left(\mathrm{Osc}_1(X) + \mathbb{E}\Big[N_{n-1} \log^+ \frac{N_{n-1}}{\mathrm{Osc}_1(X)}\Big]\right),
   $$
   completely independent of the horizon $n$.

*Proof.*
(1) Since $|X_T - M_T^*| \le \frac{1}{2} N_T$ pointwise, for $p = \infty$ we have $N_T = \mathbb{E}[N_{n-1} \mid \mathcal{F}_T] \le \|N_{n-1}\|_{L^\infty}$ a.s., giving $d_{\mathrm{opt}, \infty} \le \frac{1}{2}\|N_{n-1}\|_{L^\infty}$. For $p \in [1, \infty)$, convexity of $u \mapsto u^p$ on $[0, \infty)$ implies that $(N_t^p)_{t=0}^{n-1}$ is a submartingale (with $N_n = N_{n-1}$ a.s.), so Doob's optional stopping theorem gives $\mathbb{E}[N_T^p] \le \mathbb{E}[N_{n-1}^p]$, hence $\|X_T - M_T^*\|_{L^p} \le \frac{1}{2}\|N_{n-1}\|_{L^p}$.

(2) **Upper bound**: Since $\max_{0 \le t \le n} |X_t - M_t^*| \le \frac{1}{2} \max_{0 \le t \le n-1} N_t$ a.s. (using $N_n = N_{n-1}$), at $p = \infty$ we have $\max_t N_t \le \|N_{n-1}\|_{L^\infty}$ a.s., giving $d_{\infty, \infty} \le \frac{1}{2}\|N_{n-1}\|_{L^\infty}$. For $p \in (1, \infty)$, Doob's $L^p$ maximal inequality applied to the nonnegative martingale $(N_0, \dots, N_{n-1})$ directly yields
$$
d_{\infty, p}(X, \mathcal{M}_n) \le \frac{1}{2}\Big\|\max_{0 \le t \le n-1} N_t\Big\|_{L^p} \le \frac{p}{2(p - 1)} \|N_{n-1}\|_{L^p}.
$$

**Matching lower bound**: First, at $n = 1$, $X = (0, 1)$ gives $d_{\infty, p} = \frac{1}{2}$ and $\|N_0\|_{L^p} = 1$, yielding the constant lower bound $\frac{1}{2}$ for all $p \in (1, \infty]$. Next, fix $p \in (1, \infty)$ and $q \in (0, 1)$, and consider the $(n+1)$-leaf $[-1, 1]$-bounded alternating caterpillar $X_{\mathrm{start}}^{(n, q)}$ from Theorem P2-2: $\mathbb{P}(d_{t+1}) = q^t(1 - q)$ ($0 \le t \le n-1$), $\mathbb{P}(v_n) = q^n$, $X_t(E_t) = (-1)^t q^{n-t}$, and $X_s(d_{t+1}) = 0$ ($s \ge t + 1$).
- **Exact $\|N_{n-1}\|_{L^p}$**: On $X_{\mathrm{start}}^{(n, q)}$, for every $t \in \{0, \dots, n-2\}$ we have $U_t(E_t) = +q^{n-t} = q \cdot q^{n-t-1} + (1 - q)\cdot 0 = \mathbb{E}[U_{t+1} \mid E_t]$ and $L_t(E_t) = -q^{n-t} = \mathbb{E}[L_{t+1} \mid E_t]$ (with $U = L = 0$ on all dead leaves), so $U_t$ and $L_t$ are exact martingales on $t \in \{0, \dots, n-1\}$. Thus $A_{n-1}^U = A_{n-1}^L = 0$, giving $N_{n-1} = M_{n-1}^U - M_{n-1}^L = U_{n-1} - L_{n-1} = 2q\,\mathbf{1}_{E_{n-1}}$ (supported on $E_{n-1} = \{d_n, v_n\}$ of probability $q^{n-1}$). Hence
  $$
  \|N_{n-1}\|_{L^p}^p = q^{n-1} (2q)^p = 2^p q^{n - 1 + p}.
  $$
- **Minkowski lower bound on $d_{\infty, p}$**: For *any* martingale $M \in \mathcal{M}_n$, set $a_t := q^{t-n} M_t(E_t)$ ($0 \le t \le n$); the martingale condition gives $M_{t+1}(d_{t+1}) = \frac{q^{n-t}}{1-q}(a_t - a_{t+1})$. Writing $u_t := |(-1)^t - a_t|$ ($0 \le t \le n$), $v_t := \frac{1}{1-q}|a_t - a_{t+1}|$ ($0 \le t \le n-1$), $z_t := \max(u_t, v_t)$ ($0 \le t \le n-1$), and $z_n := u_n$, we have $\max_s |X_s(d_{t+1}) - M_s(d_{t+1})| \ge q^{n-t} z_t$ and $\max_s |X_s(v_n) - M_s(v_n)| \ge z_n$. Defining the positive weights $w_t := q^t(1 - q) q^{p(n-t)}$ ($0 \le t \le n-1$) and $w_n := q^n$, we obtain
  $$
  \|z\|_{L^p(w)} := \left(\sum_{t=0}^n w_t z_t^p\right)^{1/p} \le \Big\|\max_{0 \le s \le n} |X_s - M_s|\Big\|_{L^p}.
  $$
  For every $t \in \{0, \dots, n-1\}$, the triangle inequality gives
  $$
  2 = |(-1)^t - (-1)^{t+1}| \le u_t + (1 - q) v_t + u_{t+1} \le (2 - q) z_t + z_{t+1}.
  $$
  Observe that $w_t / w_{t+1} = q^{p-1}$ for $0 \le t \le n-2$ and $w_{n-1} / w_n = (1-q) q^{p-1} \le q^{p-1}$, so $w_t \le q^{p-1} w_{t+1}$ for all $t \in \{0, \dots, n-1\}$. Applying Minkowski's inequality on $\{0, \dots, n-1\}$ with weights $w_0, \dots, w_{n-1}$ gives
  $$
  2 \left(\sum_{t=0}^{n-1} w_t\right)^{1/p}
  \le (2 - q)\left(\sum_{t=0}^{n-1} w_t z_t^p\right)^{1/p} + \left(\sum_{t=0}^{n-1} w_t z_{t+1}^p\right)^{1/p}
  \le \big(2 - q + q^{(p-1)/p}\big) \|z\|_{L^p(w)}.
  $$
  Evaluating the geometric sum $\sum_{t=0}^{n-1} w_t = (1-q) q^{np} \frac{q^{-n(p-1)} - 1}{q^{-(p-1)} - 1}$ and dividing by $\|N_{n-1}\|_{L^p}^p = 2^p q^{n-1+p}$ yields
  $$
  \frac{\sum_{t=0}^{n-1} w_t}{\|N_{n-1}\|_{L^p}^p}
  = \frac{1 - q}{2^p (1 - q^{p-1})} \big(1 - q^{n(p-1)}\big)
  \xrightarrow{n \to \infty} \frac{1 - q}{2^p (1 - q^{p-1})}.
  $$
  Therefore, taking $\inf_M$, then $n \to \infty$, and finally $q \uparrow 1$ (using L'Hôpital's rule $\lim_{q \uparrow 1} \frac{1 - q}{1 - q^{p-1}} = \frac{1}{p - 1}$ and $\lim_{q \uparrow 1}(2 - q + q^{(p-1)/p}) = 2$),
  $$
  \sup_{n \ge 1,\, X} \frac{d_{\infty, p}(X, \mathcal{M}_n)}{\|N_{n-1}\|_{L^p}}
  \ge \lim_{q \uparrow 1} \frac{2}{2 - q + q^{(p-1)/p}} \cdot \frac{1}{2}\left(\frac{1 - q}{1 - q^{p-1}}\right)^{1/p}
  = \frac{1}{2(p - 1)^{1/p}}.
  $$

(3) **Self-contained $L \log L$ proof**: Let $N^* := \max_{0 \le t \le n-1} N_t$ and fix any scale $c > 0$. By Doob's weak maximal inequality, $\lambda\,\mathbb{P}(N^* \ge \lambda) \le \mathbb{E}[N_{n-1} \mathbf{1}_{\{N^* \ge \lambda\}}]$ for all $\lambda > 0$. Integrating over $\lambda \in [0, \infty)$ split at $c$:
$$
\mathbb{E}[N^*] = \int_0^\infty \mathbb{P}(N^* \ge \lambda)\,d\lambda
\le c + \int_c^\infty \frac{1}{\lambda}\,\mathbb{E}[N_{n-1}\mathbf{1}_{\{N^* \ge \lambda\}}]\,d\lambda
= c + \mathbb{E}\Big[N_{n-1}\log^+\frac{N^*}{c}\Big].
$$
Since $\ln x \le \frac{x}{e}$ for all $x > 0$, for all $a, b \ge 0$ we have $a\log^+ b \le a\log^+ a + \frac{b}{e}$ (trivial if $b \le 1$ or $a = 0$; otherwise $a\ln b = a\ln a + a\ln(b/a) \le a\log^+ a + \frac{b}{e}$). Setting $a = N_{n-1}/c$ and $b = N^*/c$ gives
$$
\mathbb{E}\Big[\frac{N^*}{c}\Big] \le 1 + \mathbb{E}\Big[\frac{N_{n-1}}{c}\log^+\frac{N_{n-1}}{c}\Big] + \frac{1}{e}\mathbb{E}\Big[\frac{N^*}{c}\Big]
\implies \mathbb{E}[N^*] \le \frac{e}{e - 1}\left(c + \mathbb{E}\Big[N_{n-1}\log^+\frac{N_{n-1}}{c}\Big]\right).
$$
Setting $c := \mathrm{Osc}_1(X)$ and using $d_{\infty, 1}(X, \mathcal{M}_n) \le \frac{1}{2}\mathbb{E}[N^*]$ completes the proof. $\square$

---

### Theorem P4-3 (Continuous-Time Breakdown of $d_{\infty, 1} / \mathrm{Osc}_1$ on $[0, 1]$)
Let $\mathcal{M}_{[0, 1]}$ denote the set of right-continuous uniformly integrable martingales on $[0, 1]$, and $\mathrm{Osc}_{[0,1]}(X) := \sup_{\tau \in \mathcal{T}_{[0,1]}} \mathbb{E}[X_\tau] - \inf_{\tau \in \mathcal{T}_{[0,1]}} \mathbb{E}[X_\tau]$.
1. **Unbounded Ratio over Continuous $[-1, 1]$-Bounded Paths**:
   $$
   \sup_{\substack{X : [0, 1] \to [-1, 1] \text{ continuous} \\ \mathrm{Osc}_{[0, 1]}(X) > 0}} \frac{d_{\infty, 1}(X, \mathcal{M}_{[0, 1]})}{\mathrm{Osc}_{[0, 1]}(X)} \;=\; +\infty.
   $$
2. **Single Continuous $L^1$ Process with Finite Oscillation and Infinite Martingale Distance**: There exists a single continuous adapted process $(X_t)_{t \in [0, 1]}$ with $\mathrm{Osc}_{[0, 1]}(X) = 1$ yet $d_{\infty, 1}(X, \mathcal{M}_{[0, 1]}) = +\infty$.

*Proof.*
(1) For each integer $n \ge 1$, set $t_k := k / n$ ($k = 0, \dots, n$) and construct a continuous bounded nonnegative martingale $(N_t^{(n)})_{t \in [0, 1]}$ in $[0, 2^n]$ starting at $N_0^{(n)} = 1$: inductively on each interval $[t_{k-1}, t_k]$ ($k = 1, \dots, n$), if $N_{t_{k-1}}^{(n)} = 0$ keep $N_t^{(n)} \equiv 0$; if $N_{t_{k-1}}^{(n)} = 2^{k-1}$, run an independent time-changed standard Brownian motion $2^{k-1} + B_{\tan(\frac{\pi}{2}\frac{t - t_{k-1}}{t_k - t_{k-1}})}$ stopped upon first hitting $\{0, 2^k\}$ (which occurs a.s. strictly before $t_k$, so $N_{t_k}^{(n)} \in \{0, 2^k\}$ with conditional probability $\frac{1}{2}$ each). Then $N^{(n)}$ is a continuous bounded true martingale in $[0, 2^n]$ with $\mathbb{E}[N_\tau^{(n)}] = N_0^{(n)} = 1$ for every stopping time $\tau \in \mathcal{T}_{[0, 1]}$.

Now define the continuous $[-1, 1]$-bounded adapted process
$$
\widetilde{X}_t^{(n)} := 2^{-n} \cos(\pi n t)\, N_t^{(n)} \in [-1, 1] \qquad (t \in [0, 1]).
$$
- **Exact Oscillation Bound**: Since $|\widetilde{X}_t^{(n)}| \le 2^{-n} N_t^{(n)}$ everywhere on $[0, 1]$, every stopping time $\tau \in \mathcal{T}_{[0, 1]}$ satisfies $|\mathbb{E}[\widetilde{X}_\tau^{(n)}]| \le 2^{-n}\mathbb{E}[N_\tau^{(n)}] = 2^{-n}$, so $\mathrm{Osc}_{[0, 1]}(\widetilde{X}^{(n)}) \le 2^{1 - n}$. Meanwhile, $\mathbb{E}[\widetilde{X}_0^{(n)}] = +2^{-n}$ and $\mathbb{E}[\widetilde{X}_{1/n}^{(n)}] = -2^{-n}$, so $\mathrm{Osc}_{[0, 1]}(\widetilde{X}^{(n)}) = 2^{1 - n}$ **exactly**.
- **Exact Caterpillar Dual Lower Bound via Filtration Immersion**: At the grid times $t_k = k/n$ ($k = 0, \dots, n$), $\cos(\pi n t_k) = (-1)^k$ and $2^{-n} N_{t_k}^{(n)} = 2^{-(n-k)} \mathbf{1}_{E_k}$, so $(\widetilde{X}_{t_k}^{(n)})_{k=0}^n$ coincides identically with the discrete caterpillar $X_{\mathrm{start}}^{(n, 1/2)}$ of Theorem P2-2 in the coarse caterpillar filtration $\mathcal{G}_k := \sigma(E_1, \dots, E_k) \subseteq \mathcal{F}_{t_k}$. Because the Brownian motions on successive intervals $[t_s, t_{s+1}]$ are independent, the future caterpillar indicators $(E_{s+1}, \dots, E_n)$ are conditionally independent of the full Brownian filtration $\mathcal{F}_{t_s}$ given $\mathcal{G}_s$ (immersion / $\mathcal{H}$-hypothesis). Consequently, the $\mathcal{G}_n$-measurable Lemma P3-4 dual witness $W = (W_0, \dots, W_n)$ (with $\sum_{k=0}^n |W_k| \le 1$ a.s. and tail sums $C_s = \sum_{r=s}^n W_r$) satisfies
  $$
  \mathbb{E}[C_s \mid \mathcal{F}_{t_s}] = \mathbb{E}[C_s \mid \mathcal{G}_s] \in \mathcal{G}_{s-1} \subseteq \mathcal{F}_{t_{s-1}} \quad (1 \le s \le n), \qquad \mathbb{E}[C_0] = 0,
  $$
  making $W$ orthogonal to **every** discrete $(\mathcal{F}_{t_k})$-martingale $(M_{t_k})_{k=0}^n$, and in particular to every continuous-time martingale $M \in \mathcal{M}_{[0, 1]}$ restricted to $\{t_0, \dots, t_n\}$. By weak duality and Lemma P3-4 (with $\epsilon = \frac{1}{2}$),
  $$
  d_{\infty, 1}(\widetilde{X}^{(n)}, \mathcal{M}_{[0, 1]})
  \ge \mathbb{E}\Big[\sum_{k=0}^n W_k \widetilde{X}_{t_k}^{(n)}\Big]
  = \frac{1}{2}\alpha_n \cdot 2^{1 - n}
  \ge \frac{n}{6}\,\mathrm{Osc}_{[0, 1]}(\widetilde{X}^{(n)}) \xrightarrow{n \to \infty} +\infty.
  $$

(2) Partition $\Omega = \bigsqcup_{m=1}^\infty \Omega_m$ in $\mathcal{F}_0$ with $\mathbb{P}(\Omega_m) = \frac{6}{\pi^2 m^2}$. On $\Omega_m$, define $X_t := \frac{1}{2}\cos(\pi m t)\, N_t^{(m)} = 2^{m - 1} \widetilde{X}_t^{(m)}$, which has continuous paths and $\mathrm{Osc}_{[0, 1]}(X|_{\Omega_m}) = 1$. Then $\mathrm{Osc}_{[0, 1]}(X) = \sum_{m=1}^\infty \frac{6}{\pi^2 m^2} \cdot 1 = 1$, while conditioning on $\Omega_m \in \mathcal{F}_0$ yields
$$
d_{\infty, 1}(X, \mathcal{M}_{[0, 1]}) \ge \sum_{m=1}^\infty \frac{6}{\pi^2 m^2} \cdot \frac{m}{6} = \frac{1}{\pi^2} \sum_{m=1}^\infty \frac{1}{m} = +\infty. \qquad \square
$$

---

## 2. Frontier C2: Multi-Asset ($\mathbb{R}^d$) Shattering of the Exact Snell-Midpoint Identity

Let $(\mathbb{R}^d, \|\cdot\|)$ be a $d$-dimensional normed space with dual norm $\|u\|_* := \sup_{\|x\| \le 1} \langle u, x \rangle$. For an $\mathbb{R}^d$-valued adapted process $\mathbf{X} = (\mathbf{X}_0, \dots, \mathbf{X}_n)$ and the space $\mathcal{M}_n^d$ of $\mathbb{R}^d$-valued $(\mathcal{F}_t)$-martingales, define
$$
d_{\mathrm{opt}, \|\cdot\|}(\mathbf{X}, \mathcal{M}_n^d) := \inf_{\mathbf{M} \in \mathcal{M}_n^d} \sup_{T \in \mathcal{T}_n} \mathbb{E}\big[\|\mathbf{X}_T - \mathbf{M}_T\|\big],
\qquad
\mathrm{Osc}_{\|\cdot\|}^{\mathrm{weak}}(\mathbf{X}) := \sup_{\|u\|_* \le 1} \mathrm{Osc}\big(\langle u, \mathbf{X} \rangle\big) = \sup_{T_1, T_2 \in \mathcal{T}_n} \big\|\mathbb{E}[\mathbf{X}_{T_1} - \mathbf{X}_{T_2}]\big\|.
$$
*(Remark on weak vs. strong oscillation: the pathwise diameter $\mathrm{Osc}_{\|\cdot\|}^{\mathrm{strong}}(\mathbf{X}) := \sup_{T_1, T_2} \mathbb{E}[\|\mathbf{X}_{T_1} - \mathbf{X}_{T_2}\|]$ fails to vanish even on 1D true martingales—e.g. $X_0 = 0, X_1 = \pm 1$ has $\mathrm{Osc}^{\mathrm{strong}} = 1$ yet $d_{\mathrm{opt}} = 0$—whereas $\mathrm{Osc}_{\|\cdot\|}^{\mathrm{weak}}(\mathbf{X}) = 0 \iff \mathbf{X} \in \mathcal{M}_n^d$, and on deterministic processes both definitions coincide with $\mathrm{diam}_{\|\cdot\|}\{\mathbf{x}_0, \dots, \mathbf{x}_n\}$.)*

Note first that at **$n = 1$ with trivial $\mathcal{F}_0$**, setting $\mathbf{M}_1 := \mathbf{X}_1 - \frac{1}{2}(\mathbb{E}[\mathbf{X}_1] - \mathbf{X}_0)$ and $\mathbf{M}_0 := \mathbf{X}_0 + \frac{1}{2}(\mathbb{E}[\mathbf{X}_1] - \mathbf{X}_0)$ preserves the exact 1D constant $\frac{1}{2}$ in *every* norm and dimension: $d_{\mathrm{opt}, \|\cdot\|}(\mathbf{X}, \mathcal{M}_1^d) = \frac{1}{2}\mathrm{Osc}_{\|\cdot\|}^{\mathrm{weak}}(\mathbf{X})$. The breakdown occurs immediately at **$n = 2$**!

### Theorem P4-4 (Deterministic Processes: Jung's Theorem Shattering in $\ell_2^d$ & $\ell_1^d$, Preservation in $\ell_\infty^d$)
Restrict to deterministic processes $\mathbf{x} = (\mathbf{x}_0, \dots, \mathbf{x}_n) \in (\mathbb{R}^d)^{n+1}$ (so $\mathcal{M}_n^d$ consists of constant vectors $\mathbf{m} \in \mathbb{R}^d$, $d_{\mathrm{opt}, \|\cdot\|}$ is the Chebyshev radius, and $\mathrm{Osc}_{\|\cdot\|}^{\mathrm{weak}}$ is the diameter).
1. **Euclidean $\ell_2^d$ (Exact Jung Constant)**: For every $d \ge 1$ and $n \ge d$,
   $$
   \sup_{\mathbf{x} \in (\mathbb{R}^d)^{n+1} \text{ non-const}} \frac{d_{\mathrm{opt}, \ell_2}(\mathbf{x}, \mathcal{M}_n^d)}{\mathrm{Osc}_{\ell_2}^{\mathrm{weak}}(\mathbf{x})} \;=\; \sqrt{\frac{d}{2(d + 1)}}.
   $$
   Already at $d = 2, n = 2$ (equilateral triangle), the 1D constant $\frac{1}{2}$ breaks to $\frac{1}{\sqrt{3}} \approx 0.5774 > \frac{1}{2}$, increasing to $\frac{1}{\sqrt{2}} \approx 0.7071$ as $d \to \infty$.
2. **$\ell_1^d$ (Exact $\frac{1}{2}$ at $d = 2$, Breaks at $d = 3$)**: At $d = 2$, $\ell_1^2$ is isometric to $\ell_\infty^2$, so the deterministic ratio is $\frac{1}{2}$. At $d = 3, n = 3$, the four vertices $(1,0,0), (0,1,0), (0,0,1), (1,1,1)$ have $\mathrm{Osc}_{\ell_1}^{\mathrm{weak}} = 2$ and exact Chebyshev $\ell_1$-radius $\frac{3}{2}$, giving ratio $\frac{3}{4} > \frac{1}{2}$.
3. **$\ell_\infty^d$ (Preservation on Deterministic Processes)**: For every $d \ge 1$ and $n \ge 0$, every deterministic process satisfies $d_{\mathrm{opt}, \ell_\infty}(\mathbf{x}, \mathcal{M}_n^d) = \frac{1}{2}\mathrm{Osc}_{\ell_\infty}^{\mathrm{weak}}(\mathbf{x})$.

*Proof.*
(1) **Self-contained proof of Jung's Theorem**: Let $D := \max_{s,t}\|\mathbf{x}_s - \mathbf{x}_t\|_2$ and let $\mathbf{m}^* \in \mathbb{R}^d$ be the minimum-enclosing-ball center with radius $R := \max_t \|\mathbf{x}_t - \mathbf{m}^*\|_2$. By Carathéodory's theorem applied to KKT optimality, $\mathbf{m}^* = \sum_{j=0}^k \lambda_j \mathbf{v}_j$ for $k + 1 \le d + 1$ active boundary points $\|\mathbf{v}_j - \mathbf{m}^*\|_2 = R$ ($\lambda_j > 0, \sum \lambda_j = 1$). Expanding $\sum_{i,j=0}^k \lambda_i \lambda_j \|\mathbf{v}_i - \mathbf{v}_j\|_2^2 = 2 R^2 - 2\|\sum_j \lambda_j(\mathbf{v}_j - \mathbf{m}^*)\|_2^2 = 2R^2$ and using $\|\mathbf{v}_i - \mathbf{v}_j\|_2^2 \le D^2$ ($i \ne j$) plus Cauchy–Schwarz $\sum_{j=0}^k \lambda_j^2 \ge \frac{1}{k+1} \ge \frac{1}{d+1}$ gives
$$
2 R^2 \le D^2\Big(1 - \sum_{j=0}^k \lambda_j^2\Big) \le \frac{d}{d + 1} D^2 \implies R \le \sqrt{\frac{d}{2(d + 1)}}\, D.
$$
Equality is attained at $n = d$ by the regular $d$-simplex $\mathbf{e}_0, \dots, \mathbf{e}_d$ in the $d$-dimensional hyperplane $H_d = \{z \in \mathbb{R}^{d+1} : \sum_j z_j = 1\} \cong \mathbb{R}^d$ (pairwise distance $D = \sqrt{2}$): for any $\mathbf{m} \in H_d$, $\sum_{j=0}^d \|\mathbf{e}_j - \mathbf{m}\|_2^2 = (d+1)\|\mathbf{m} - \bar{\mathbf{m}}\|_2^2 + d \ge d$ ($\bar{\mathbf{m}} = \frac{1}{d+1}\mathbf{1}$), so $\max_j \|\mathbf{e}_j - \mathbf{m}\|_2 \ge \sqrt{\frac{d}{d+1}}$ and $R / D = \sqrt{\frac{d}{2(d+1)}}$.

(2) For $\mathbf{v}_0 = (1,0,0), \mathbf{v}_1 = (0,1,0), \mathbf{v}_2 = (0,0,1), \mathbf{v}_3 = (1,1,1)$ in $\ell_1^3$, all pairwise $\ell_1$-distances equal $2$. For any $\mathbf{m} = (m_1, m_2, m_3) \in \mathbb{R}^3$,
$$
\sum_{i=0}^3 \|\mathbf{v}_i - \mathbf{m}\|_1 = \sum_{j=1}^3 \big(2|1 - m_j| + 2|m_j|\big) \ge \sum_{j=1}^3 2 = 6 \implies \max_{0 \le i \le 3} \|\mathbf{v}_i - \mathbf{m}\|_1 \ge \frac{3}{2},
$$
attained at $\mathbf{m} = (\frac{1}{2}, \frac{1}{2}, \frac{1}{2})$, so $d_{\mathrm{opt}, \ell_1} / \mathrm{Osc}_{\ell_1}^{\mathrm{weak}} = \frac{3}{4}$.

(3) Setting $m_i := \frac{1}{2}(\max_t x_{t,i} + \min_t x_{t,i})$ yields $\max_t \|\mathbf{x}_t - \mathbf{m}\|_\infty = \frac{1}{2}\max_i(\max_t x_{t,i} - \min_t x_{t,i}) = \frac{1}{2}\mathrm{diam}_\infty$. $\square$

---

### Theorem P4-5 (Stochastic Multi-Asset Explosion: Banach-Space $1$-Summing Blow-Up Already at $n = 2$)
Let $\Psi_{\|\cdot\|}(d, n) := \sup_{\mathbf{X}} \frac{d_{\mathrm{opt}, \|\cdot\|}(\mathbf{X}, \mathcal{M}_n^d)}{\mathrm{Osc}_{\|\cdot\|}^{\mathrm{weak}}(\mathbf{X})}$ over all bounded $\mathbb{R}^d$-valued adapted processes at horizon $n \ge 2$ (even with trivial $\mathcal{F}_0$ and $\mathbf{X}_0 = \mathbf{0}$).
1. **Universal Coordinatewise Upper Bound**: For every $p \in [1, \infty]$, every $d \ge 1$, and every $n \ge 1$,
   $$
   \Psi_{\ell_p}(d, n) \;\le\; \frac{d}{2}.
   $$
2. **Exact $1$-Summing Lower Bound on Symmetric Impulse Processes**: For *any* norm $\|\cdot\|$ on $\mathbb{R}^d$ and any $n \ge 2$,
   $$
   \Psi_{\|\cdot\|}(d, n) \;\ge\; \frac{1}{2}\,\pi_1\big(\mathrm{id}_{(\mathbb{R}^d, \|\cdot\|)}\big),
   \qquad \text{where } \pi_1\big(\mathrm{id}_{(\mathbb{R}^d, \|\cdot\|)}\big) := \sup_{\mathbf{V} \ne 0} \frac{\mathbb{E}[\|\mathbf{V}\|]}{\sup_{\|u\|_* \le 1} \mathbb{E}[|\langle u, \mathbf{V} \rangle|]}.
   $$
3. **Explicit Sharp Dimensional Explosions (All at $n = 2$, Trivial $\mathcal{F}_0$, Bounded in Unit Ball)**:
   - **$\ell_\infty^d$ (Exact Tight Formula $\frac{d}{2}$!)**: For every $d \ge 1$ and $n \ge 2$,
     $$
     \Psi_{\ell_\infty}(d, n) \;=\; \frac{d}{2} \qquad \text{(EXACT EQUALITY!)},
     $$
     attained by the explicit $2d$-path process $\mathbf{X}_0 = \mathbf{0}$, $\mathbf{X}_1 = \sigma \mathbf{e}_I$ ($\sigma \sim \mathrm{Unif}\{\pm 1\}$, $I \sim \mathrm{Unif}\{1, \dots, d\}$ independent), $\mathbf{X}_2 = \mathbf{0}$. *(Contrast with Theorem P4-4(3): $\ell_\infty^d$ stays $\frac{1}{2}$ on all deterministic processes, yet explodes maximally to $\frac{d}{2}$ on stochastic processes!)*
   - **Euclidean $\ell_2^d$ ($\Omega(\sqrt{d})$ Explosion, Shattering Jung's $\frac{1}{\sqrt{2}}$ Ceiling)**:
     $$
     \frac{\sqrt{d}}{2} \;\le\; \frac{c_d}{2} \;=\; \frac{\sqrt{\pi}\,\Gamma\big(\frac{d+1}{2}\big)}{2\,\Gamma\big(\frac{d}{2}\big)} \;\le\; \Psi_{\ell_2}(d, n) \;\le\; \frac{d}{2} \qquad (\forall d \ge 1,\; n \ge 2),
     $$
     where $\frac{\sqrt{d}}{2}$ is attained by the explicit $2d$-path rational process $(\mathbf{0}, \sigma \mathbf{e}_I, \mathbf{0})$ and $\frac{c_d}{2} \sim \sqrt{\frac{\pi}{8}} \sqrt{d}$ is attained by $(\mathbf{0}, \mathbf{U}, \mathbf{0})$ with $\mathbf{U} \sim \mathrm{Unif}(S^{d-1})$ (already at $d = 2$: $\frac{\pi}{4} \approx 0.7854 > \frac{\sqrt{2}}{2} \approx 0.7071 > \frac{1}{\sqrt{3}}$; at $d = 3$: $1 > \frac{\sqrt{3}}{2}$).
   - **$\ell_1^d$ ($\Omega(\sqrt{d})$ Explosion via Rademacher Cube)**: For every $d \ge 1$ and $n \ge 2$, the explicit $2^d$-path process $(\mathbf{0}, \boldsymbol{\xi}, \mathbf{0})$ with $\boldsymbol{\xi} \sim \mathrm{Unif}\{-1, +1\}^d$ (scaled by $1/d$ to lie in the $\ell_1$-unit ball) achieves
     $$
     \Psi_{\ell_1}(d, n) \;\ge\; \frac{d}{2\,\mathbb{E}\big[|\sum_{i=1}^d \xi_i|\big]} \;\ge\; \frac{\sqrt{d}}{2} \qquad \Big(\text{asymptotically } \sqrt{\frac{\pi}{8}}\sqrt{d}; \text{ exact values } 1, 1, \frac{4}{3}, \frac{4}{3}, \frac{8}{5} \text{ for } d = 2..6\Big).
     $$

*Proof.*
(1) Apply the 1D Snell-midpoint martingale $M^{*(i)} \in \mathcal{M}_n$ independently to each coordinate $X^{(i)}$ ($i = 1, \dots, d$), forming $\mathbf{M}^* = (M^{*(1)}, \dots, M^{*(d)}) \in \mathcal{M}_n^d$. For any $p \in [1, \infty]$ and any stopping time $T \in \mathcal{T}_n$, $\|\mathbf{v}\|_p \le \|\mathbf{v}\|_1$ gives
$$
\mathbb{E}\big[\|\mathbf{X}_T - \mathbf{M}_T^*\|_p\big]
\le \sum_{i=1}^d \mathbb{E}\big[|X_T^{(i)} - M_T^{*(i)}|\big]
\le \frac{1}{2} \sum_{i=1}^d \mathrm{Osc}(X^{(i)})
\le \frac{d}{2}\,\mathrm{Osc}_{\ell_p}^{\mathrm{weak}}(\mathbf{X}),
$$
since $\|\mathbf{e}_i\|_{p^*} = 1$ implies $\mathrm{Osc}(X^{(i)}) = \mathrm{Osc}(\langle \mathbf{e}_i, \mathbf{X} \rangle) \le \mathrm{Osc}_{\ell_p}^{\mathrm{weak}}(\mathbf{X})$.

(2) For any finitely supported random vector $\mathbf{V} \in \mathbb{R}^d$, symmetrize by letting $\widetilde{\mathbf{V}} := \sigma \mathbf{V}$ with an independent Rademacher sign $\sigma \sim \mathrm{Unif}\{-1, +1\}$ (preserving both $\mathbb{E}[\|\mathbf{V}\|]$ and $\mathbb{E}[|\langle u, \mathbf{V} \rangle|]$). Consider the horizon-$2$ process $\mathbf{X} = (\mathbf{0}, \widetilde{\mathbf{V}}, \mathbf{0})$ with $\mathcal{F}_0 = \{\emptyset, \Omega\}$ and $\mathcal{F}_1 = \mathcal{F}_2 = \sigma(\widetilde{\mathbf{V}})$ (padded with zeros for $n > 2$).
- Since $\mathcal{F}_1 = \mathcal{F}_2$, every $\mathbf{M} \in \mathcal{M}_2^d$ has $\mathbf{M}_2 = \mathbf{M}_1$. Comparing $T \equiv 1$ and $T \equiv 2$,
  $$
  \sup_{T \in \mathcal{T}_2} \mathbb{E}\big[\|\mathbf{X}_T - \mathbf{M}_T\|\big]
  \ge \frac{1}{2}\big(\mathbb{E}[\|\widetilde{\mathbf{V}} - \mathbf{M}_1\|] + \mathbb{E}[\|\mathbf{M}_1\|]\big)
  \ge \frac{1}{2}\,\mathbb{E}[\|\widetilde{\mathbf{V}}\|] = \frac{1}{2}\,\mathbb{E}[\|\mathbf{V}\|]
  $$
  (attained with equality by $\mathbf{M}_0 = \mathbf{0}, \mathbf{M}_1 = \mathbf{M}_2 = \frac{1}{2}\widetilde{\mathbf{V}}$ since $\mathbb{E}[\widetilde{\mathbf{V}}] = \mathbf{0}$).
- For any $u \in \mathbb{R}^d$, the 1D projected process $(0, \langle u, \widetilde{\mathbf{V}} \rangle, 0)$ has $U_0(u) = \mathbb{E}[(\langle u, \widetilde{\mathbf{V}} \rangle)_+] = \frac{1}{2}\mathbb{E}[|\langle u, \mathbf{V} \rangle|]$ and $L_0(u) = -\frac{1}{2}\mathbb{E}[|\langle u, \mathbf{V} \rangle|]$ by symmetry, so $\mathrm{Osc}(\langle u, \mathbf{X} \rangle) = \mathbb{E}[|\langle u, \mathbf{V} \rangle|]$.
Taking the supremum over $\mathbf{V} \ne 0$ gives $\Psi_{\|\cdot\|}(d, n) \ge \frac{1}{2}\pi_1(\mathrm{id}_{(\mathbb{R}^d, \|\cdot\|)})$.

(3) Evaluate (2) on each explicit witness:
- **$\mathbf{V} = \sigma \mathbf{e}_I$**: $\|\mathbf{V}\|_p = 1$ for all $p$, so $d_{\mathrm{opt}, \ell_p} = \frac{1}{2}$. Meanwhile $\mathbb{E}[|\langle u, \mathbf{V} \rangle|] = \frac{1}{d}\|u\|_1$. By Hölder's inequality, $\sup_{\|u\|_{p^*} \le 1} \frac{1}{d}\|u\|_1 = d^{-(1 - 1/p)}$, giving ratio $\frac{1}{2} d^{1 - 1/p}$: exactly $\frac{d}{2}$ for $p = \infty$ (matching (1) with equality!) and $\frac{\sqrt{d}}{2}$ for $p = 2$.
- **$\mathbf{V} = \mathbf{U} \sim \mathrm{Unif}(S^{d-1})$ in $\ell_2^d$** (approached arbitrarily closely by finite equidistributed nets on $S^{d-1}$): $\|\mathbf{U}\|_2 = 1$, and by rotational invariance $\mathbb{E}[|\langle u, \mathbf{U} \rangle|] = \|u\|_2 \mathbb{E}[|U_1|] = \|u\|_2 / c_d$, where $c_d = \frac{\sqrt{\pi}\,\Gamma((d+1)/2)}{\Gamma(d/2)} \sim \sqrt{\frac{\pi d}{2}}$, giving ratio $\frac{c_d}{2}$.
- **$\mathbf{V} = \boldsymbol{\xi} \sim \mathrm{Unif}\{-1, +1\}^d$ in $\ell_1^d$**: $\|\boldsymbol{\xi}\|_1 = d$, so $d_{\mathrm{opt}, \ell_1} = \frac{d}{2}$. Since $u \mapsto \mathbb{E}[|\langle u, \boldsymbol{\xi} \rangle|]$ is convex on $[-1, 1]^d$, its maximum is attained at a corner $u \in \{-1, +1\}^d$; by sign symmetry of $\boldsymbol{\xi}$, every corner gives $\mathbb{E}[|\sum_{i=1}^d \xi_i|] \le \sqrt{\mathbb{E}[(\sum_{i=1}^d \xi_i)^2]} = \sqrt{d}$ (and asymptotically $\sqrt{2d/\pi}$ by CLT). Dividing $\frac{d}{2}$ by $\mathbb{E}[|\sum_{i=1}^d \xi_i|]$ completes the proof. $\square$

---

## 3. Exact Rational Verification Catalog (For Python & Lean 4)

| ID | Theorem | Parameters | Exact Specification | Target Verified Property |
| :--- | :--- | :--- | :--- | :--- |
| **P4-A1** | Thm. P4-1(3) | $n = 2$, trivial $\mathcal{F}_0$, $\epsilon \in (0, 1) \cap \mathbb{Q}$ | $A$ (prob $1-\epsilon$): $(0,0,0)$; $B$ (prob $\epsilon$): $(0,1,0)$ | $\mathrm{Osc}_1 = \epsilon$, $d_{\infty, p}/\mathrm{Osc}_1 \ge \frac{1}{2}\epsilon^{-(1-1/p)} \to \infty$ ($\forall p > 1$) |
| **P4-A2** | Thm. P4-2(2) | $p \in (1, \infty)$, $q \in (0, 1)$, $n \ge 1$ | Caterpillar $X_{\mathrm{start}}^{(n, q)}$ | $\frac{d_{\infty, p}}{\|N_{n-1}\|_{L^p}} \in \big[\max(\frac{1}{2}, \frac{1}{2(p-1)^{1/p}}),\, \frac{p}{2(p-1)}\big]$ as $n\to\infty, q\uparrow 1$ |
| **P4-C2a** | Thm. P4-4(1) | $d \ge 1, n = d$ (det.) | Regular $d$-simplex $\mathbf{e}_0, \dots, \mathbf{e}_d \in H_d \cong \mathbb{R}^d$ | Exact ratio $\sqrt{\frac{d}{2(d+1)}}$ ($d=2$: $\frac{1}{\sqrt{3}} > \frac{1}{2}$) |
| **P4-C2b** | Thm. P4-4(2) | $d = 3, n = 3$ (det., $\ell_1^3$) | $(1,0,0), (0,1,0), (0,0,1), (1,1,1)$ | $\mathrm{Osc}_{\ell_1}^{\mathrm{weak}} = 2$, $d_{\mathrm{opt}, \ell_1} = \frac{3}{2}$, ratio $= \frac{3}{4} > \frac{1}{2}$ |
| **P4-C2c** | Thm. P4-5(3) | $d \ge 1, n = 2$ (stoch., $2d$ paths) | $(\mathbf{0}, \sigma \mathbf{e}_I, \mathbf{0})$ ($\sigma \in \{\pm 1\}, I \in [d]$) | Exact $d_{\mathrm{opt}} = \frac{1}{2}$; $\ell_\infty^d$ ratio $= \frac{d}{2}$ (EXACT max!), $\ell_2^d$ ratio $= \frac{\sqrt{d}}{2}$ |
| **P4-C2d** | Thm. P4-5(3) | $d \ge 1, n = 2$ (stoch., $2^d$ paths, $\ell_1^d$) | $(\mathbf{0}, \boldsymbol{\xi}, \mathbf{0})$ ($\boldsymbol{\xi} \sim \mathrm{Unif}\{\pm 1\}^d$) | Exact ratio $\frac{d}{2\mathbb{E}[|\sum \xi_i|]}$ ($d=2..6$: $1, 1, \frac{4}{3}, \frac{4}{3}, \frac{8}{5}$) |
