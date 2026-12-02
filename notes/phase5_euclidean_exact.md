# Phase 5 Peak B: Universal Banach-Space Geometry of Multi-Asset Practical Martingales

This note resolves the Banach-space geometry of multi-asset martingale approximation from Phase 4 (`notes/phase4_lp_multidim.md`, Frontier C2). Specifically, for any finite-dimensional real normed space $E = (\mathbb{R}^d, \|\cdot\|_E)$, we determine the exact relationship between the multi-asset optimal-stopping martingale distance $d_{\mathrm{opt}, E}(\mathbf{X}, \mathcal{M}_n(E))$, the multi-asset pathwise distance $d_{\infty, 1, E}(\mathbf{X}, \mathcal{M}_n(E))$, the weak oscillation $\mathrm{Osc}_E^{\mathrm{weak}}(\mathbf{X})$, and the $1$-summing norm $\pi_1(\mathrm{id}_E)$.

**Headline Results:**
1. **Theorem P5-B1 (Multi-Asset Pathwise-TV Duality)**: Exact minimax characterization of $d_{\mathrm{opt}, E}(\mathbf{X}, \mathcal{M}_n(E))$ as the supremum expected trading gain over $E^*$-valued predictable strategies with pathwise total variation $\mathrm{TV}_{E^*}(\mathbf{H}) \le 1$.
2. **Theorem P5-B2 (Universal Exact Banach $1$-Summing Identity at $n = 2$ & Deterministic All-$n$)**: For *every* finite-dimensional normed space $E$, $\Psi_E^{\mathrm{triv}}(2) = \Psi_E^{\mathrm{gen}}(2) = \frac{1}{2}\pi_1(\mathrm{id}_E)$ **exactly**, proved via a $5$-line adapted Pietsch-lifting lemma that establishes the stronger integral domination $d_{\mathrm{opt}, E}(\mathbf{X}, \mathcal{M}_2(E)) \le \frac{1}{2}\pi_1(\mathrm{id}_E) \int_{B_{E^*}} \mathrm{Osc}(\langle u, \mathbf{X}\rangle)\,d\mu(u)$. The same integral bound holds for *all* deterministic processes at *all* horizons $n \ge 1$ via a $3$-line barycenter proof.
3. **Theorem P5-B3 (Universal All-Horizon $n \ge 2$ Pietsch Pinning)**: For *every* finite-dimensional normed space $E$ and *every* horizon $n \ge 2$,
   $$
   \frac{1}{2}\,\pi_1(\mathrm{id}_E) \;\le\; \Psi_E^{\mathrm{triv}}(n) \;\le\; \Psi_E^{\mathrm{gen}}(n) \;\le\; \pi_1(\mathrm{id}_E),
   \qquad \text{and at } n = 3:\quad \Psi_E^{\mathrm{gen}}(3) \;\le\; \frac{3}{4}\,\pi_1(\mathrm{id}_E),
   $$
   completely closing the Phase 4 $\Theta(\sqrt{d})$-vs-$O(d)$ dimensional gap for $\ell_2^d$ and $\ell_1^d$ at *all* horizons $n \ge 2$ (horizon-independent!).
4. **Theorem P5-B4 (Exact Closed-Form $\pi_1(\mathrm{id}_E)$ for Classical Spaces & Odd-Dimension $\ell_2 = \ell_1$ Coincidence)**: Elementary self-contained proofs of $\pi_1(\mathrm{id}_{\ell_\infty^d}) = d$, $\pi_1(\mathrm{id}_{\ell_2^d}) = c_d = \frac{\sqrt{\pi}\Gamma((d+1)/2)}{\Gamma(d/2)}$, and $\pi_1(\mathrm{id}_{\ell_1^d}) = \frac{d}{\mathbb{E}[|\sum_{i=1}^d \varepsilon_i|]} = \frac{2^{2\lfloor d/2 \rfloor}}{\binom{2\lfloor d/2 \rfloor}{\lfloor d/2 \rfloor}}$ for all $d \ge 1$—revealing the exact odd-dimension coincidence $\pi_1(\mathrm{id}_{\ell_2^{2m+1}}) = \pi_1(\mathrm{id}_{\ell_1^{2m+1}})$ and strict even-dimension separation $\pi_1(\mathrm{id}_{\ell_2^{2m}}) < \pi_1(\mathrm{id}_{\ell_1^{2m}})$.
5. **Theorem P5-B5 (Exact $n = 3$ Phase Transition: Breakdown of Ambient $L^1$-Subspace Martingale Projection & Linear Martingale Lifting)**: On the canonical zero-sum hyperplane $H_5 = \{y \in \ell_1^6 : \sum_{k=1}^6 y_k = 0\}$, an explicit $2$-atom, horizon-$3$ integer process $\mathbf{Z}$ satisfies $d_{\mathrm{opt}, H_5}(\mathbf{Z}, \mathcal{M}_3(H_5)) \ge \frac{16}{5} > 3 \ge d_{\mathrm{opt}, \ell_1^6}(\mathbf{Z}, \mathcal{M}_3(\ell_1^6))$ (integral-domination ratio $\kappa_3 \ge \frac{16}{15} > 1$, whereas $\kappa_2 = 1$ universally!), and equivalently no linear martingale operator $\mathcal{L} : \mathcal{A}_3(\mathbb{R}) \to \mathcal{M}_3(\mathbb{R})$ achieves the $1$-dimensional Snell-midpoint constant $\frac{1}{2}$ under the deterministic stopping weights $p = (\frac{2}{5}, \frac{1}{5}, \frac{1}{5}, \frac{1}{5})$.
6. **Theorem P5-B6 (Multi-Asset Pathwise Distance Law $\Phi_E(n) = \Theta(n\,\pi_1(\mathrm{id}_E))$ & Exact $\ell_\infty^d$ Formula)**: Exact $\Phi_{\ell_\infty^d}^{\mathrm{gen}}(n) = d\,\alpha_n = \pi_1(\mathrm{id}_{\ell_\infty^d})\,\alpha_n$ for all $d, n \ge 1$, exact $\Phi_E^{\mathrm{gen}}(1) = \frac{1}{2}\pi_1(\mathrm{id}_E)$, and universal two-sided pinning $\alpha_n\,\pi_1(\mathrm{id}_E) \le \Phi_E^{\mathrm{gen}}(n) \le (n+1)\,\pi_1(\mathrm{id}_E)$ (with $\alpha_{n-1}\,\pi_1(\mathrm{id}_E) \le \Phi_E^{\mathrm{triv}}(n)$ for $n \ge 2$).

---

## 0. Setup, Notation, and Pietsch Domination Preliminaries

Let $E = (\mathbb{R}^d, \|\cdot\|_E)$ be a $d$-dimensional real normed space ($d \ge 1$) with dual space $E^* = (\mathbb{R}^d, \|\cdot\|_{E^*})$, pairing $\langle u, x \rangle = \sum_{i=1}^d u_i x_i$, dual norm $\|u\|_{E^*} := \sup_{\|x\|_E \le 1} \langle u, x \rangle$, and closed dual unit ball $B_{E^*} := \{u \in E^* : \|u\|_{E^*} \le 1\}$.

Let $(\Omega, (\mathcal{F}_t)_{t=0}^n, \mathbb{P})$ be a finite filtered probability space (all atoms of $\mathcal{F}_n$ have positive probability; every upper bound below extends immediately to arbitrary filtered spaces and bounded adapted processes by standard simple-process approximation, while every lower bound is attained on explicit finite spaces). Let $\mathcal{A}_n(E)$ denote the space of $(\mathcal{F}_t)$-adapted $E$-valued processes $\mathbf{X} = (\mathbf{X}_0, \dots, \mathbf{X}_n)$, $\mathcal{M}_n(E) \subset \mathcal{A}_n(E)$ the subspace of $E$-valued $(\mathcal{F}_t)$-martingales, and $\mathcal{T}_n$ the set of $(\mathcal{F}_t)$-stopping times taking values in $\{0, \dots, n\}$. Define:
$$
d_{\mathrm{opt}, E}(\mathbf{X}, \mathcal{M}_n(E)) := \inf_{\mathbf{M} \in \mathcal{M}_n(E)} \sup_{T \in \mathcal{T}_n} \mathbb{E}\big[\|\mathbf{X}_T - \mathbf{M}_T\|_E\big],
\qquad
d_{\infty, 1, E}(\mathbf{X}, \mathcal{M}_n(E)) := \inf_{\mathbf{M} \in \mathcal{M}_n(E)} \mathbb{E}\left[\max_{0 \le t \le n} \|\mathbf{X}_t - \mathbf{M}_t\|_E\right],
$$
$$
\mathrm{Osc}_E^{\mathrm{weak}}(\mathbf{X}) := \sup_{u \in B_{E^*}} \mathrm{Osc}\big(\langle u, \mathbf{X} \rangle\big) = \sup_{T_1, T_2 \in \mathcal{T}_n} \big\|\mathbb{E}[\mathbf{X}_{T_1} - \mathbf{X}_{T_2}]\big\|_E.
$$
Define the extremal optimal-stopping and pathwise ratios (over all non-martingale bounded adapted processes $\mathbf{X}$ in $E$):
$$
\Psi_E^{\mathrm{triv}}(n) := \sup_{\substack{\mathbf{X} \notin \mathcal{M}_n(E) \\ \mathcal{F}_0 \text{ trivial}}} \frac{d_{\mathrm{opt}, E}(\mathbf{X}, \mathcal{M}_n(E))}{\mathrm{Osc}_E^{\mathrm{weak}}(\mathbf{X})},
\qquad
\Psi_E^{\mathrm{gen}}(n) := \sup_{\mathbf{X} \notin \mathcal{M}_n(E)} \frac{d_{\mathrm{opt}, E}(\mathbf{X}, \mathcal{M}_n(E))}{\mathrm{Osc}_E^{\mathrm{weak}}(\mathbf{X})},
$$
and analogously $\Phi_E^{\mathrm{triv}}(n), \Phi_E^{\mathrm{gen}}(n)$ with $d_{\infty, 1, E}$ in place of $d_{\mathrm{opt}, E}$.

Recall the **$1$-summing norm** of the identity $\mathrm{id}_E : E \to E$:
$$
\pi_1(\mathrm{id}_E) := \sup\left\{ \frac{\sum_{j=1}^m \|x_j\|_E}{\sup_{u \in B_{E^*}} \sum_{j=1}^m |\langle u, x_j \rangle|} \;:\; m \ge 1,\; x_1, \dots, x_m \in E \text{ not all } 0 \right\} \;\in\; [1, d].
$$
We recall two elementary functional-analytic tools used throughout.

### Lemma P5-B0 (Pietsch Domination & Weighted-Ball Lifting Lemma)
1. **(Pietsch Domination Theorem for Finite-Dimensional $E$)**: There exists a Borel probability measure $\mu$ on the compact dual unit ball $B_{E^*}$ such that
   $$
   \forall x \in E, \qquad \|x\|_E \;\le\; \pi_1(\mathrm{id}_E) \int_{B_{E^*}} |\langle u, x \rangle|\, d\mu(u).
   $$
2. **(Weighted-Ball Lifting Lemma)**: Let $\mu$ be any Borel probability measure on $B_{E^*}$, write $J^* f := \int_{B_{E^*}} f(u)\, u\, d\mu(u) \in E^*$ for any bounded Borel function $f : B_{E^*} \to \mathbb{R}$, let $w : B_{E^*} \to [0, \infty)$ be bounded and Borel measurable, and let $\mathbf{v} \in E^*$. Then there exists a bounded Borel function $r : B_{E^*} \to \mathbb{R}$ such that
   $$
   J^* r = \int_{B_{E^*}} r(u)\, u\, d\mu(u) = \mathbf{v}
   \qquad \text{and} \qquad
   |r(u)| \le w(u) \quad \forall u \in B_{E^*}
   $$
   if and only if
   $$
   \forall \mathbf{x} \in E, \qquad \langle \mathbf{v}, \mathbf{x} \rangle \;\le\; \int_{B_{E^*}} w(u)\, |\langle u, \mathbf{x} \rangle|\, d\mu(u).
   $$

*Proof.*
(1) Consider the convex cone $K \subset C(B_{E^*})$ consisting of all functions $f(u) = \sum_{j=1}^m (\|x_j\|_E - \pi_1(\mathrm{id}_E)|\langle u, x_j \rangle|)$ for finite families $x_1, \dots, x_m \in E$. By definition of $\pi_1(\mathrm{id}_E)$, $\min_{u \in B_{E^*}} f(u) \le 0$ for every $f \in K$, so $K$ is disjoint from the open positive cone $C_+(B_{E^*}) := \{g \in C(B_{E^*}) : \min g > 0\}$. By Hahn–Banach separation and the Riesz representation theorem, there is a nonzero positive Borel measure $\mu$ on $B_{E^*}$, normalized to $\mu(B_{E^*}) = 1$, such that $\int f\, d\mu \le 0$ for all $f \in K$; taking $m = 1$ yields $\|x\|_E \le \pi_1(\mathrm{id}_E) \int_{B_{E^*}} |\langle u, x \rangle|\, d\mu(u)$.

(2) Necessity is immediate: $\langle \mathbf{v}, \mathbf{x} \rangle = \int r(u)\langle u, \mathbf{x} \rangle\, d\mu(u) \le \int w(u)|\langle u, \mathbf{x} \rangle|\, d\mu(u)$. For sufficiency, define the finite nonnegative Borel measure $\nu(du) := w(u)\,\mu(du)$ on $B_{E^*}$, and consider the finite-dimensional subspace $V := \{f_{\mathbf{x}} : \mathbf{x} \in E\} \subset L^1(B_{E^*}, \nu)$ where $f_{\mathbf{x}}(u) := \langle u, \mathbf{x} \rangle$. Applying the hypothesis to $\pm \mathbf{x}$ gives $|\langle \mathbf{v}, \mathbf{x} \rangle| \le \int |\langle u, \mathbf{x} \rangle|\, d\nu(u) = \|f_{\mathbf{x}}\|_{L^1(\nu)}$ for all $\mathbf{x} \in E$. Hence $\Lambda(f_{\mathbf{x}}) := \langle \mathbf{v}, \mathbf{x} \rangle$ is a well-defined linear functional on $V$ of norm $\le 1$. By Hahn–Banach, $\Lambda$ extends to $\widetilde{\Lambda} \in (L^1(B_{E^*}, \nu))^* = L^\infty(B_{E^*}, \nu)$ with $\|\widetilde{\Lambda}\| \le 1$, represented by a Borel function $\tilde{r} : B_{E^*} \to [-1, 1]$. Setting $r(u) := \tilde{r}(u)\, w(u)$ yields $|r(u)| \le w(u)$ everywhere and $\int r(u) \langle u, \mathbf{x} \rangle\, d\mu(u) = \int \tilde{r}(u) f_{\mathbf{x}}(u)\, d\nu(u) = \langle \mathbf{v}, \mathbf{x} \rangle$ for all $\mathbf{x} \in E$. $\square$

---

## 1. Exact Multi-Asset Pathwise-TV Duality

### Theorem P5-B1 (Exact Dual of $d_{\mathrm{opt}, E}$ via $E^*$-Valued Pathwise-TV Trading)
Let $(\Omega, (\mathcal{F}_t)_{t=0}^n, \mathbb{P})$ be a finite filtered probability space and $\mathbf{X} \in \mathcal{A}_n(E)$. Then:
$$
\begin{aligned}
d_{\mathrm{opt}, E}(\mathbf{X}, \mathcal{M}_n(E))
&= \sup\left\{
\mathbb{E}\left[\sum_{t=0}^n \langle \mathbf{W}_t, \mathbf{X}_t \rangle\right]
\;:\;
\mathbf{W}_t \in \mathcal{F}_t,\;\;
\sum_{t=0}^n \|\mathbf{W}_t\|_{E^*} \le 1 \text{ a.s.},\;\;
\sum_{t=0}^n \mathbf{W}_t = \mathbf{0} \text{ a.s.}
\right\} \\
&= \sup\left\{
\mathbb{E}\big[(\mathbf{H} \bullet \mathbf{X})_n\big]
\;:\;
\mathbf{H}_t \in \mathcal{F}_{t-1} \;(1 \le t \le n),\;\;
\mathrm{TV}_{E^*}(\mathbf{H}) \le 1 \text{ a.s.}
\right\},
\end{aligned}
$$
where $(\mathbf{H} \bullet \mathbf{X})_n := \sum_{t=1}^n \langle \mathbf{H}_t, \mathbf{X}_t - \mathbf{X}_{t-1} \rangle$ and $\mathrm{TV}_{E^*}(\mathbf{H}) := \|\mathbf{H}_1\|_{E^*} + \sum_{t=1}^{n-1} \|\mathbf{H}_{t+1} - \mathbf{H}_t\|_{E^*} + \|\mathbf{H}_n\|_{E^*}$ (with $\mathbf{H}_0 = \mathbf{H}_{n+1} = \mathbf{0}$).

*Proof.*
Let $\mathcal{P}_n := \{(p_0, \dots, p_n) : p_t \in \mathcal{F}_t,\; p_t \ge 0,\; \sum_{t=0}^n p_t = 1\}$ be the polytope of randomized stopping times. Every $(p_t) \in \mathcal{P}_n$ is a mixture of pure stopping times $T_s := \inf\{t : \sum_{r=0}^t p_r \ge s\} \in \mathcal{T}_n$ ($s \in (0, 1]$), since $\{T_s \le t\} = \{\sum_{r=0}^t p_r \ge s\} \in \mathcal{F}_t$ and $\int_0^1 \mathbf{1}_{\{T_s = t\}}\, ds = p_t$. Conversely, every $T \in \mathcal{T}_n$ defines $p_t = \mathbf{1}_{\{T = t\}} \in \mathcal{P}_n$. Hence for any $\mathbf{M} \in \mathcal{M}_n(E)$,
$$
\sup_{T \in \mathcal{T}_n} \mathbb{E}\big[\|\mathbf{X}_T - \mathbf{M}_T\|_E\big]
= \sup_{(p_t) \in \mathcal{P}_n} \mathbb{E}\left[\sum_{t=0}^n p_t \|\mathbf{X}_t - \mathbf{M}_t\|_E\right]
= \sup_{(p_t) \in \mathcal{P}_n} \sup_{\substack{\mathbf{u}_t \in \mathcal{F}_t \\ \|\mathbf{u}_t\|_{E^*} \le 1}} \mathbb{E}\left[\sum_{t=0}^n p_t \langle \mathbf{u}_t, \mathbf{X}_t - \mathbf{M}_t \rangle\right],
$$
using that the norming dual vector $\mathbf{u}_t \in B_{E^*}$ of the $\mathcal{F}_t$-measurable vector $\mathbf{X}_t - \mathbf{M}_t$ can be chosen $\mathcal{F}_t$-measurable on each atom of $\mathcal{F}_t$.

Set $\mathcal{W}_{\mathrm{opt}}(E^*) := \{(\mathbf{W}_0, \dots, \mathbf{W}_n) : \mathbf{W}_t \in \mathcal{F}_t,\; \sum_{t=0}^n \|\mathbf{W}_t\|_{E^*} \le 1\}$. We claim $\mathcal{W}_{\mathrm{opt}}(E^*) = \{(p_t \mathbf{u}_t)_{t=0}^n : (p_t) \in \mathcal{P}_n,\; \mathbf{u}_t \in \mathcal{F}_t,\; \|\mathbf{u}_t\|_{E^*} \le 1\}$. The inclusion $\supseteq$ is immediate since $\sum_{t=0}^n \|p_t \mathbf{u}_t\|_{E^*} \le \sum_{t=0}^n p_t = 1$. Conversely, given $(\mathbf{W}_t) \in \mathcal{W}_{\mathrm{opt}}(E^*)$, define $p_t := \|\mathbf{W}_t\|_{E^*} \in \mathcal{F}_t$ for $0 \le t \le n - 1$ and $p_n := 1 - \sum_{t=0}^{n-1} \|\mathbf{W}_t\|_{E^*} \ge \|\mathbf{W}_n\|_{E^*}$ (which is $\mathcal{F}_n$-measurable), and set $\mathbf{u}_t := \mathbf{W}_t / p_t \in B_{E^*}$ on $\{p_t > 0\}$ and $\mathbf{0}$ otherwise; then $(p_t) \in \mathcal{P}_n$, $\mathbf{u}_t \in \mathcal{F}_t$, and $p_t \mathbf{u}_t = \mathbf{W}_t$.

Since $\mathcal{W}_{\mathrm{opt}}(E^*)$ is convex and compact (in the finite-dimensional space $\prod_{t=0}^n \mathcal{F}_t$-measurable functions into $E^*$), $\mathcal{M}_n(E)$ is a linear subspace, and the objective is bilinear, Sion's minimax theorem gives
$$
d_{\mathrm{opt}, E}(\mathbf{X}, \mathcal{M}_n(E))
= \sup_{\mathbf{W} \in \mathcal{W}_{\mathrm{opt}}(E^*)} \inf_{\mathbf{M} \in \mathcal{M}_n(E)} \mathbb{E}\left[\sum_{t=0}^n \langle \mathbf{W}_t, \mathbf{X}_t - \mathbf{M}_t \rangle\right].
$$
For any $\mathbf{M} \in \mathcal{M}_n(E)$, the tower property $\mathbf{M}_t = \mathbb{E}[\mathbf{M}_n \mid \mathcal{F}_t]$ and $\mathcal{F}_t$-measurability of $\mathbf{W}_t$ give
$$
\mathbb{E}\left[\sum_{t=0}^n \langle \mathbf{W}_t, \mathbf{M}_t \rangle\right]
= \mathbb{E}\left[\left\langle \sum_{t=0}^n \mathbf{W}_t,\; \mathbf{M}_n \right\rangle\right].
$$
As $\mathbf{M}_n$ ranges over all $\mathcal{F}_n$-measurable $E$-valued random variables, the inner infimum is $0$ if $\sum_{t=0}^n \mathbf{W}_t = \mathbf{0}$ a.s. and $-\infty$ otherwise. This yields the first equality.

For the second equality, the bijection $\mathbf{H}_t := -\sum_{s=0}^{t-1} \mathbf{W}_s = \sum_{s=t}^n \mathbf{W}_s$ ($1 \le t \le n$, with $\mathbf{H}_0 = \mathbf{H}_{n+1} = \mathbf{0}$) maps zero-sum adapted sequences $\mathbf{W}_t \in \mathcal{F}_t$ bijectively onto predictable sequences $\mathbf{H}_t \in \mathcal{F}_{t-1}$ via $\mathbf{W}_t = \mathbf{H}_t - \mathbf{H}_{t+1}$. Summation by parts gives $\sum_{t=0}^n \langle \mathbf{W}_t, \mathbf{X}_t \rangle = \sum_{t=1}^n \langle \mathbf{H}_t, \mathbf{X}_t - \mathbf{X}_{t-1} \rangle = (\mathbf{H} \bullet \mathbf{X})_n$ and $\sum_{t=0}^n \|\mathbf{W}_t\|_{E^*} = \mathrm{TV}_{E^*}(\mathbf{H})$. $\square$

---

## 2. Universal Exact Banach $1$-Summing Identity at $n = 2$ and All-$n$ Pinning

### Theorem P5-B2 (Universal Exact Banach $1$-Summing Identity at $n = 2$ & Deterministic All-$n$)
Let $E = (\mathbb{R}^d, \|\cdot\|_E)$ be **any** finite-dimensional real normed space, and let $\mu$ be any Borel probability measure on $B_{E^*}$ satisfying Pietsch domination $\|x\|_E \le C \int_{B_{E^*}} |\langle u, x \rangle|\, d\mu(u)$ for all $x \in E$ (in particular, $C = \pi_1(\mathrm{id}_E)$ by Lemma P5-B0(1)).
1. **(Stronger Integral Domination at $n = 2$)**: For **every** horizon-$2$ bounded adapted process $\mathbf{X} = (\mathbf{X}_0, \mathbf{X}_1, \mathbf{X}_2)$ in $E$ (with arbitrary $\mathcal{F}_0$),
   $$
   d_{\mathrm{opt}, E}(\mathbf{X}, \mathcal{M}_2(E))
   \;\le\; \frac{C}{2} \int_{B_{E^*}} \mathrm{Osc}\big(\langle u, \mathbf{X} \rangle\big)\, d\mu(u)
   \;\le\; \frac{C}{2}\,\mathrm{Osc}_E^{\mathrm{weak}}(\mathbf{X}).
   $$
2. **(Exact Universal $n = 2$ Identity)**: Setting $C = \pi_1(\mathrm{id}_E)$ yields exact equality for **every** finite-dimensional normed space $E$:
   $$
   \Psi_E^{\mathrm{triv}}(2) \;=\; \Psi_E^{\mathrm{gen}}(2) \;=\; \frac{1}{2}\,\pi_1(\mathrm{id}_E).
   $$
   *(At $n = 1$: $\Psi_E^{\mathrm{triv}}(1) = \frac{1}{2}$ universally, whereas $\Psi_E^{\mathrm{gen}}(1) = \frac{1}{2}\pi_1(\mathrm{id}_E)$.)*
3. **(Exact Integral Domination on All Deterministic Processes at All Horizons $n \ge 1$)**: For every $n \ge 1$ and every deterministic sequence $\mathbf{x} = (\mathbf{x}_0, \dots, \mathbf{x}_n) \in E^{n+1}$,
   $$
   d_{\mathrm{opt}, E}(\mathbf{x}, \mathcal{M}_n(E))
   \;=\; \inf_{\mathbf{m} \in E} \max_{0 \le t \le n} \|\mathbf{x}_t - \mathbf{m}\|_E
   \;\le\; \frac{C}{2} \int_{B_{E^*}} \Big(\max_{0 \le t \le n} \langle u, \mathbf{x}_t \rangle - \min_{0 \le t \le n} \langle u, \mathbf{x}_t \rangle\Big)\, d\mu(u)
   \;\le\; \frac{C}{2}\,\mathrm{Osc}_E^{\mathrm{weak}}(\mathbf{x}).
   $$

*Proof.*
(1) By Theorem P5-B1, it suffices to fix any adapted dual witness $\mathbf{W} = (\mathbf{W}_0, \mathbf{W}_1, \mathbf{W}_2)$ with $\mathbf{W}_t \in \mathcal{F}_t$, $\|\mathbf{W}_0\|_{E^*} + \|\mathbf{W}_1\|_{E^*} + \|\mathbf{W}_2\|_{E^*} \le 1$, and $\mathbf{W}_0 + \mathbf{W}_1 + \mathbf{W}_2 = \mathbf{0}$ a.s., and construct adapted bounded measurable lifts $g_0, g_1, g_2 : \Omega \times B_{E^*} \to \mathbb{R}$ ($g_t(\cdot, u) \in \mathcal{F}_t$) satisfying:
$$
\int_{B_{E^*}} g_t(\omega, u)\, u\, d\mu(u) = \mathbf{W}_t(\omega),
\qquad
\sum_{t=0}^2 g_t(\omega, u) = 0,
\qquad
\sum_{t=0}^2 |g_t(\omega, u)| \le C \qquad (\forall \omega \in \Omega,\; \forall u \in B_{E^*}).
$$
Once such $(g_0, g_1, g_2)$ exist, Fubini's theorem and the 1D Exact Snell-Midpoint Identity (Theorem P5-B1 with $E = \mathbb{R}$, where $d_{\mathrm{opt}, \mathbb{R}} = \frac{1}{2}\mathrm{Osc}$) immediately yield
$$
\mathbb{E}\left[\sum_{t=0}^2 \langle \mathbf{W}_t, \mathbf{X}_t \rangle\right]
= \int_{B_{E^*}} \mathbb{E}\left[\sum_{t=0}^2 g_t(u)\,\langle u, \mathbf{X}_t \rangle\right] d\mu(u)
\le \int_{B_{E^*}} \frac{C}{2}\,\mathrm{Osc}\big(\langle u, \mathbf{X} \rangle\big)\, d\mu(u).
$$

**Construction of the exact $n = 2$ adapted lift $(g_0, g_1, g_2)$**:
Notice crucially that since $\mathbf{W}_0 \in \mathcal{F}_0 \subset \mathcal{F}_1$ and $\mathbf{W}_1 \in \mathcal{F}_1$, the zero-sum constraint forces $\mathbf{W}_2 = -(\mathbf{W}_0 + \mathbf{W}_1)$ to be **$\mathcal{F}_1$-measurable** (even if $\mathcal{F}_2$ is strictly finer than $\mathcal{F}_1$). Set $\mathbf{H}_1 := -\mathbf{W}_0 \in \mathcal{F}_0$ and $\mathbf{H}_2 := \mathbf{W}_2 \in \mathcal{F}_1$, so $\mathbf{W}_1 = \mathbf{H}_1 - \mathbf{H}_2$ and $\|\mathbf{H}_1\|_{E^*} + \|\mathbf{H}_2 - \mathbf{H}_1\|_{E^*} + \|\mathbf{H}_2\|_{E^*} \le 1$. By the triangle inequality, $2\|\mathbf{H}_1\|_{E^*} \le \|\mathbf{H}_1\|_{E^*} + \|\mathbf{H}_2 - \mathbf{H}_1\|_{E^*} + \|\mathbf{H}_2\|_{E^*} \le 1$, so $\|\mathbf{H}_1\|_{E^*} \le \frac{1}{2}$ everywhere.

- *Step 1 (Time $t = 0$)*: Fix each atom $a_0$ of $\mathcal{F}_0$. For every $\mathbf{x} \in E$,
  $$
  \langle \mathbf{H}_1(a_0), \mathbf{x} \rangle
  \le \|\mathbf{H}_1(a_0)\|_{E^*} \|\mathbf{x}\|_E
  \le C \|\mathbf{H}_1(a_0)\|_{E^*} \int_{B_{E^*}} |\langle u, \mathbf{x} \rangle|\, d\mu(u).
  $$
  By Lemma P5-B0(2) with constant weight $w_1(u) \equiv C \|\mathbf{H}_1(a_0)\|_{E^*}$, there exists a bounded Borel function $h_1(a_0, \cdot)$ on $B_{E^*}$ such that $\int h_1(a_0, u)\, u\, d\mu(u) = \mathbf{H}_1(a_0)$ and $|h_1(a_0, u)| \le C \|\mathbf{H}_1(a_0)\|_{E^*} \le \frac{C}{2}$ for all $u \in B_{E^*}$.

- *Step 2 (Time $t = 1$)*: Fix any child atom $a_1 \subset a_0$ of $\mathcal{F}_1$, and write $\mathbf{H}_1 := \mathbf{H}_1(a_0)$, $\mathbf{H}_2 := \mathbf{H}_2(a_1)$, $h_1(u) := h_1(a_0, u)$. Define the nonnegative weight $w_2(u) := \frac{C - |h_1(u)|}{2} \ge \frac{C}{4} \ge 0$. For every $\mathbf{x} \in E$,
  $$
  \begin{aligned}
  \left\langle \mathbf{H}_2 - \frac{1}{2}\mathbf{H}_1,\; \mathbf{x} \right\rangle
  &= \frac{1}{2}\big\langle \mathbf{H}_2 + (\mathbf{H}_2 - \mathbf{H}_1),\; \mathbf{x} \big\rangle \\
  &\le \frac{1}{2}\big(\|\mathbf{H}_2\|_{E^*} + \|\mathbf{H}_2 - \mathbf{H}_1\|_{E^*}\big)\,\|\mathbf{x}\|_E \\
  &\le \frac{1}{2}\big(1 - \|\mathbf{H}_1\|_{E^*}\big)\, C \int_{B_{E^*}} |\langle u, \mathbf{x} \rangle|\, d\mu(u) \\
  &\le \int_{B_{E^*}} \frac{C - |h_1(u)|}{2}\, |\langle u, \mathbf{x} \rangle|\, d\mu(u),
  \end{aligned}
  $$
  where the third line uses $\|\mathbf{H}_1\|_{E^*} + \|\mathbf{H}_2 - \mathbf{H}_1\|_{E^*} + \|\mathbf{H}_2\|_{E^*} \le 1$ plus Pietsch domination, and the fourth line uses $|h_1(u)| \le C \|\mathbf{H}_1\|_{E^*}$. By Lemma P5-B0(2), there exists a bounded Borel function $r(a_1, \cdot)$ with $\int r(a_1, u)\, u\, d\mu(u) = \mathbf{H}_2 - \frac{1}{2}\mathbf{H}_1$ and $|r(a_1, u)| \le \frac{C - |h_1(u)|}{2}$ for all $u \in B_{E^*}$.

- *Step 3 (Verification of pathwise $L^1$ bound)*: Define $h_2(a_1, u) := \frac{1}{2} h_1(u) + r(a_1, u)$, and set $g_0 := -h_1 \in \mathcal{F}_0$, $g_1 := h_1 - h_2 \in \mathcal{F}_1$, and $g_2 := h_2 \in \mathcal{F}_1 \subset \mathcal{F}_2$. Clearly $\int g_t(u)\, u\, d\mu(u) = \mathbf{W}_t$ for $t = 0, 1, 2$ and $g_0 + g_1 + g_2 = 0$. Applying the elementary real identity $|a| + |b| = \max(|a + b|, |a - b|)$ to $a = h_2(u)$ and $b = h_2(u) - h_1(u)$ gives
  $$
  |g_0(u)| + |g_1(u)| + |g_2(u)|
  = |h_1(u)| + \max\big(|2 h_2(u) - h_1(u)|,\; |h_1(u)|\big)
  = |h_1(u)| + \max\big(2|r(u)|,\; |h_1(u)|\big)
  \le C,
  $$
  since $2|r(u)| \le C - |h_1(u)|$ and $|h_1(u)| \le \frac{C}{2} \le C - |h_1(u)|$. This proves (1).

(2) Part (1) gives $\Psi_E^{\mathrm{triv}}(2) \le \Psi_E^{\mathrm{gen}}(2) \le \frac{1}{2}\pi_1(\mathrm{id}_E)$, while the symmetric impulse construction $(\mathbf{0}, \sigma \mathbf{V}, \mathbf{0})$ from Theorem P4-5(2) (`notes/phase4_lp_multidim.md`) gives $\Psi_E^{\mathrm{triv}}(2) \ge \frac{1}{2}\pi_1(\mathrm{id}_E)$.
For $n = 1$: with trivial $\mathcal{F}_0$, $\mathbf{M}_0 = \frac{1}{2}(\mathbf{X}_0 + \mathbb{E}[\mathbf{X}_1])$, $\mathbf{M}_1 = \mathbf{X}_1 - \frac{1}{2}(\mathbb{E}[\mathbf{X}_1] - \mathbf{X}_0)$ achieves $\frac{1}{2}\mathrm{Osc}_E^{\mathrm{weak}}(\mathbf{X})$. With general $\mathcal{F}_0$, setting $\mathbf{M}_0 := \frac{1}{2}(\mathbf{X}_0 + \mathbb{E}[\mathbf{X}_1 \mid \mathcal{F}_0])$ and $\mathbf{M}_1 := \mathbf{X}_1 - \frac{1}{2}(\mathbb{E}[\mathbf{X}_1 \mid \mathcal{F}_0] - \mathbf{X}_0)$ gives $\|\mathbf{X}_0 - \mathbf{M}_0\|_E = \|\mathbf{X}_1 - \mathbf{M}_1\|_E = \frac{1}{2}\|\mathbf{Z}\|_E$ where $\mathbf{Z} := \mathbb{E}[\mathbf{X}_1 \mid \mathcal{F}_0] - \mathbf{X}_0 \in \mathcal{F}_0$. Since $\mathbb{E}[|\langle u, \mathbf{Z} \rangle|] = \mathbb{E}[\langle u, \mathbf{X}_{T_+} - \mathbf{X}_{T_-} \rangle] \le \mathrm{Osc}(\langle u, \mathbf{X} \rangle)$ via the $\mathcal{F}_0$-measurable stopping times $T_+ = \mathbf{1}_{\{\langle u, \mathbf{Z} \rangle \ge 0\}}$ and $T_- = \mathbf{1}_{\{\langle u, \mathbf{Z} \rangle < 0\}}$, we obtain $d_{\mathrm{opt}, E}(\mathbf{X}, \mathcal{M}_1(E)) \le \frac{1}{2}\mathbb{E}[\|\mathbf{Z}\|_E] \le \frac{1}{2}\pi_1(\mathrm{id}_E)\mathrm{Osc}_E^{\mathrm{weak}}(\mathbf{X})$, attained by $(\mathbf{0}, \sigma \mathbf{V})$ with $\sigma \mathbf{V} \in \mathcal{F}_0$.

(3) On deterministic sequences $\mathbf{x} = (\mathbf{x}_0, \dots, \mathbf{x}_n)$, Sion's minimax theorem (with $\mathbf{m} \in E$ and $p \in \Delta_n$), the barycenter choice $\mathbf{m} := \sum_{s=0}^n p_s \mathbf{x}_s$, Jensen's inequality, and Pietsch domination yield
$$
\begin{aligned}
\inf_{\mathbf{m} \in E} \max_{0 \le t \le n} \|\mathbf{x}_t - \mathbf{m}\|_E
&= \max_{p \in \Delta_n} \inf_{\mathbf{m} \in E} \sum_{t=0}^n p_t \|\mathbf{x}_t - \mathbf{m}\|_E
\le \max_{p \in \Delta_n} \sum_{t=0}^n p_t \left\|\mathbf{x}_t - \sum_{s=0}^n p_s \mathbf{x}_s\right\|_E \\
&\le \max_{p \in \Delta_n} \sum_{t, s=0}^n p_t p_s \|\mathbf{x}_t - \mathbf{x}_s\|_E
\le C \max_{p \in \Delta_n} \int_{B_{E^*}} \sum_{t, s=0}^n p_t p_s |\langle u, \mathbf{x}_t - \mathbf{x}_s \rangle|\, d\mu(u).
\end{aligned}
$$
For any fixed $u \in B_{E^*}$, let $Y, Y'$ be i.i.d. draws from the distribution $p$ on $\{\langle u, \mathbf{x}_t \rangle\}_{t=0}^n \subset [a_u, b_u]$ where $a_u := \min_t \langle u, \mathbf{x}_t \rangle$, $b_u := \max_t \langle u, \mathbf{x}_t \rangle$. By Tonelli's theorem,
$$
\mathbb{E}[|Y - Y'|]
= \int_{a_u}^{b_u} \mathbb{P}\big(\min(Y, Y') \le y < \max(Y, Y')\big)\, dy
= \int_{a_u}^{b_u} 2\, F(y)\big(1 - F(y)\big)\, dy
\le \frac{1}{2}(b_u - a_u),
$$
since $2 q (1 - q) \le \frac{1}{2}$ for all $q \in [0, 1]$. Substituting into the integral completes the proof. $\square$

---

### Theorem P5-B3 (Universal All-Horizon $n \ge 2$ Pietsch Pinning & $n = 3$ Tightening)
Let $E = (\mathbb{R}^d, \|\cdot\|_E)$ be **any** finite-dimensional real normed space, and let $\mu$ be any Pietsch probability measure on $B_{E^*}$ with constant $C = \pi_1(\mathrm{id}_E)$.
1. **(Universal All-Horizon Bound)**: For every $n \ge 1$ and every bounded adapted process $\mathbf{X}$ in $E$,
   $$
   d_{\mathrm{opt}, E}(\mathbf{X}, \mathcal{M}_n(E))
   \;\le\; \pi_1(\mathrm{id}_E) \int_{B_{E^*}} \mathrm{Osc}\big(\langle u, \mathbf{X} \rangle\big)\, d\mu(u)
   \;\le\; \pi_1(\mathrm{id}_E)\,\mathrm{Osc}_E^{\mathrm{weak}}(\mathbf{X}).
   $$
   Hence for every $E$ and **every** horizon $n \ge 2$ (independent of $n$!),
   $$
   \frac{1}{2}\,\pi_1(\mathrm{id}_E) \;\le\; \Psi_E^{\mathrm{triv}}(n) \;\le\; \Psi_E^{\mathrm{gen}}(n) \;\le\; \pi_1(\mathrm{id}_E).
   $$
2. **(Sharpened $n = 3$ Bound)**: At horizon $n = 3$, for every $E$ and every bounded adapted $\mathbf{X}$,
   $$
   d_{\mathrm{opt}, E}(\mathbf{X}, \mathcal{M}_3(E))
   \;\le\; \frac{3}{4}\,\pi_1(\mathrm{id}_E) \int_{B_{E^*}} \mathrm{Osc}\big(\langle u, \mathbf{X} \rangle\big)\, d\mu(u)
   \;\le\; \frac{3}{4}\,\pi_1(\mathrm{id}_E)\,\mathrm{Osc}_E^{\mathrm{weak}}(\mathbf{X}),
   $$
   so $\frac{1}{2}\,\pi_1(\mathrm{id}_E) \le \Psi_E^{\mathrm{triv}}(3) \le \Psi_E^{\mathrm{gen}}(3) \le \frac{3}{4}\,\pi_1(\mathrm{id}_E)$.

*Proof.*
(1) Let $\mathbf{W} = (\mathbf{W}_0, \dots, \mathbf{W}_n)$ be any feasible dual witness in Theorem P5-B1 ($\mathbf{W}_t \in \mathcal{F}_t$, $\sum_{t=0}^n \|\mathbf{W}_t\|_{E^*} \le 1$, $\sum_{t=0}^n \mathbf{W}_t = \mathbf{0}$). For each $t \in \{0, \dots, n - 1\}$ and each atom of $\mathcal{F}_t$, apply Lemma P5-B0(2) with constant weight $w(u) \equiv C \|\mathbf{W}_t\|_{E^*}$ to obtain an $\mathcal{F}_t$-measurable lift $g_t(\omega, u)$ with $\int g_t(u)\, u\, d\mu(u) = \mathbf{W}_t$ and $|g_t(\omega, u)| \le C \|\mathbf{W}_t(\omega)\|_{E^*}$. Define $g_n := -\sum_{t=0}^{n-1} g_t$, which is $\mathcal{F}_{n-1}$-measurable (hence $\mathcal{F}_n$-measurable) and satisfies $\int g_n(u)\, u\, d\mu(u) = -\sum_{t=0}^{n-1} \mathbf{W}_t = \mathbf{W}_n$ and $\sum_{t=0}^n g_t(u) = 0$. Moreover, for every $(\omega, u)$,
$$
\sum_{t=0}^n |g_t(\omega, u)|
= \sum_{t=0}^{n-1} |g_t(\omega, u)| + \left|\sum_{t=0}^{n-1} g_t(\omega, u)\right|
\le 2 \sum_{t=0}^{n-1} |g_t(\omega, u)|
\le 2 C \sum_{t=0}^{n-1} \|\mathbf{W}_t(\omega)\|_{E^*}
\le 2 C.
$$
Integrating $\mathbb{E}[\sum_{t=0}^n g_t(u) \langle u, \mathbf{X}_t \rangle] \le \frac{2C}{2}\mathrm{Osc}(\langle u, \mathbf{X} \rangle) = C\,\mathrm{Osc}(\langle u, \mathbf{X} \rangle)$ over $u \in B_{E^*}$ gives (1). The lower bound $\frac{1}{2}\pi_1(\mathrm{id}_E)$ holds for all $n \ge 2$ by padding the $n = 2$ symmetric impulse with zeros (Theorem P4-5(2)).

(2) Let $n = 3$ and write $a_t := \|\mathbf{W}_t\|_{E^*}$ ($t = 0, 1, 2, 3$), so $a_0 + a_1 + a_2 + a_3 \le 1$. Set $\mathbf{H}_1 := -\mathbf{W}_0 \in \mathcal{F}_0$ and $\mathbf{H}_2 := \mathbf{H}_1 - \mathbf{W}_1 = \mathbf{W}_2 + \mathbf{W}_3 \in \mathcal{F}_1$.
- At $t = 0$: lift $\mathbf{H}_1$ via Lemma P5-B0(2) to $h_1 \in \mathcal{F}_0$ with $|h_1(u)| \le C a_0$, and set $g_0 := -h_1$.
- At $t = 1$: set $M_1(u) := C(a_0 + a_1 + \|\mathbf{H}_2\|_{E^*}) - |h_1(u)|$. Since $a_0 = \|\mathbf{H}_1\|_{E^*} \le \|\mathbf{W}_1\|_{E^*} + \|\mathbf{H}_2\|_{E^*} = a_1 + \|\mathbf{H}_2\|_{E^*}$, we have $M_1(u) - |h_1(u)| \ge C(a_0 + a_1 + \|\mathbf{H}_2\|_{E^*} - 2 a_0) = C(a_1 + \|\mathbf{H}_2\|_{E^*} - a_0) \ge 0$, so $M_1(u) \ge |h_1(u)| \ge 0$. For every $\mathbf{x} \in E$,
  $$
  \left\langle \mathbf{H}_2 - \frac{1}{2}\mathbf{H}_1, \mathbf{x} \right\rangle
  = \frac{1}{2}\langle \mathbf{H}_2 - \mathbf{W}_1, \mathbf{x} \rangle
  \le \frac{C}{2}(\|\mathbf{H}_2\|_{E^*} + a_1)\int_{B_{E^*}} |\langle u, \mathbf{x} \rangle|\, d\mu(u)
  \le \int_{B_{E^*}} \frac{M_1(u)}{2}\, |\langle u, \mathbf{x} \rangle|\, d\mu(u),
  $$
  using $|h_1(u)| \le C a_0$. By Lemma P5-B0(2), there exists $r \in \mathcal{F}_1$ with $J^* r = \mathbf{H}_2 - \frac{1}{2}\mathbf{H}_1$ and $|r(u)| \le \frac{M_1(u)}{2}$. Set $h_2 := \frac{1}{2} h_1 + r \in \mathcal{F}_1$ and $g_1 := h_1 - h_2 \in \mathcal{F}_1$. As in Theorem P5-B2,
  $$
  |g_0(u)| + |g_1(u)| + |h_2(u)|
  = |h_1(u)| + \max\big(2|r(u)|,\; |h_1(u)|\big)
  \le |h_1(u)| + M_1(u)
  = C\big(a_0 + a_1 + \|\mathbf{H}_2\|_{E^*}\big).
  $$
- At $t = 2$: because $\mathbf{W}_3 = \mathbf{H}_2 - \mathbf{W}_2$ is $\mathcal{F}_2$-measurable, on each atom of $\mathcal{F}_2$ we observe both $a_2$ and $a_3$. If $a_2 \le a_3$, lift $\mathbf{W}_2$ to $g_2 \in \mathcal{F}_2$ with $|g_2(u)| \le C a_2$ and set $g_3 := h_2 - g_2$; if $a_3 < a_2$, lift $\mathbf{W}_3$ to $g_3 \in \mathcal{F}_2$ with $|g_3(u)| \le C a_3$ and set $g_2 := h_2 - g_3$. In both cases $g_0 + g_1 + g_2 + g_3 = 0$, $J^* g_t = \mathbf{W}_t$, and
  $$
  \sum_{t=0}^3 |g_t(u)|
  \le |g_0(u)| + |g_1(u)| + |h_2(u)| + 2 C \min(a_2, a_3)
  \le C\big(a_0 + a_1 + \|\mathbf{H}_2\|_{E^*} + 2\min(a_2, a_3)\big).
  $$
  Writing $x := a_0 + a_1$ and $y := a_2 + a_3$ (so $x + y \le 1$), we have $\|\mathbf{H}_2\|_{E^*} \le \min(x, y) \le \frac{x + y}{2} \le \frac{1}{2}$ and $2\min(a_2, a_3) \le y$, whence $x + \|\mathbf{H}_2\|_{E^*} + 2\min(a_2, a_3) \le x + y + \min(x, y) \le \frac{3}{2}$. Integrating against $\mu$ gives $d_{\mathrm{opt}, E} \le \frac{3C}{4} \int \mathrm{Osc}(\langle u, \mathbf{X} \rangle)\, d\mu(u)$. $\square$

---

## 3. Exact Closed-Form Values for Classical Spaces & Odd-Dimension $\ell_2 = \ell_1$ Coincidence

### Theorem P5-B4 (Exact $1$-Summing Constants for $\ell_\infty^d$, $\ell_2^d$, and $\ell_1^d$)
For every dimension $d \ge 1$:
1. **($\ell_\infty^d$)**: $\pi_1(\mathrm{id}_{\ell_\infty^d}) = d$, and $\Psi_{\ell_\infty^d}^{\mathrm{triv}}(n) = \Psi_{\ell_\infty^d}^{\mathrm{gen}}(n) = \frac{d}{2}$ **exactly** for all $n \ge 2$.
2. **(Euclidean $\ell_2^d$)**: Letting $c_d := \frac{\sqrt{\pi}\,\Gamma\big(\frac{d+1}{2}\big)}{\Gamma\big(\frac{d}{2}\big)}$,
   $$
   \pi_1(\mathrm{id}_{\ell_2^d}) \;=\; c_d \;=\;
   \begin{cases}
   \dfrac{2^{2m}}{\binom{2m}{m}} & \text{if } d = 2m + 1 \text{ is odd}, \\[10pt]
   \dfrac{m\binom{2m}{m}}{2^{2m}}\,\pi & \text{if } d = 2m \text{ is even},
   \end{cases}
   \qquad
   \Psi_{\ell_2^d}(2) = \frac{c_d}{2},
   \qquad
   \frac{c_d}{2} \le \Psi_{\ell_2^d}(n) \le c_d \quad (\forall n \ge 2).
   $$
   In particular, $\Psi_{\ell_2^d}(n) = \Theta(\sqrt{d})$ uniformly in $n \ge 2$, with exact $n = 2$ values $\frac{1}{2}, \frac{\pi}{4}, 1, \frac{3\pi}{8}, \frac{4}{3}, \frac{15\pi}{32}$ for $d = 1, \dots, 6$.
3. **($\ell_1^d$ — Exact Self-Contained Formula)**: Letting $K_d := \mathbb{E}_{\boldsymbol{\varepsilon} \sim \mathrm{Unif}\{\pm 1\}^d}\big[\big|\sum_{i=1}^d \varepsilon_i\big|\big]$,
   $$
   \pi_1(\mathrm{id}_{\ell_1^d}) \;=\; \frac{d}{K_d} \;=\; \frac{2^{2\lfloor d/2 \rfloor}}{\binom{2\lfloor d/2 \rfloor}{\lfloor d/2 \rfloor}},
   \qquad
   \Psi_{\ell_1^d}(2) = \frac{2^{2\lfloor d/2 \rfloor - 1}}{\binom{2\lfloor d/2 \rfloor}{\lfloor d/2 \rfloor}} \;\;(\forall d \ge 1),
   \qquad
   \frac{\pi_1(\mathrm{id}_{\ell_1^d})}{2} \le \Psi_{\ell_1^d}(n) \le \pi_1(\mathrm{id}_{\ell_1^d}) \quad (\forall n \ge 2).
   $$
   Exact $n = 2$ values for $d = 1, \dots, 8$: $\frac{1}{2}, 1, 1, \frac{4}{3}, \frac{4}{3}, \frac{8}{5}, \frac{8}{5}, \frac{64}{35}$ (asymptotically $\sqrt{\frac{\pi}{8} d}$).
4. **(Odd-Dimension Coincidence & Even-Dimension Ordering)**: For every $m \ge 0$,
   $$
   \pi_1(\mathrm{id}_{\ell_2^{2m+1}}) \;=\; \pi_1(\mathrm{id}_{\ell_1^{2m+1}}) \;=\; \frac{2^{2m}}{\binom{2m}{m}},
   \qquad \text{whereas for every } m \ge 1:\quad
   \pi_1(\mathrm{id}_{\ell_2^{2m}}) \;<\; \pi_1(\mathrm{id}_{\ell_1^{2m}}).
   $$

*Proof.*
(1) Already proved in Theorem P4-5(3) (`notes/phase4_lp_multidim.md`).

(2) Let $\sigma$ be the normalized uniform surface measure on $S^{d-1} \subset B_{\ell_2^d}$. By rotational invariance, $\int_{S^{d-1}} |\langle u, x \rangle|\, d\sigma(u) = \|x\|_2 \cdot \mathbb{E}[|U_1|] = \|x\|_2 / c_d$ for all $x \in \mathbb{R}^d$, where $\mathbb{E}[|U_1|] = \frac{\Gamma(d/2)}{\sqrt{\pi}\Gamma((d+1)/2)} = c_d^{-1}$. Thus $\|x\|_2 = c_d \int_{S^{d-1}} |\langle u, x \rangle|\, d\sigma(u)$, giving $\pi_1(\mathrm{id}_{\ell_2^d}) \le c_d$; testing $\mathbf{V} = \mathbf{U} \sim \mathrm{Unif}(S^{d-1})$ gives $\pi_1(\mathrm{id}_{\ell_2^d}) \ge c_d$. Using $\Gamma(m + \frac{1}{2}) = \frac{(2m)!}{4^m m!}\sqrt{\pi}$ gives the closed-form expressions for odd $d = 2m+1$ and even $d = 2m$. Applying Theorems P5-B2 and P5-B3 yields the $\Psi_{\ell_2^d}$ bounds.

(3) **Lower bound**: Already proved in Theorem P4-5(3) via $\mathbf{V} = \boldsymbol{\xi} \sim \mathrm{Unif}\{-1, +1\}^d$: $\mathbb{E}[\|\boldsymbol{\xi}\|_1] = d$ while $\sup_{\|u\|_\infty \le 1} \mathbb{E}[|\langle u, \boldsymbol{\xi} \rangle|] = \mathbb{E}[|\sum_{i=1}^d \xi_i|] = K_d$, giving $\pi_1(\mathrm{id}_{\ell_1^d}) \ge d / K_d$.

**Upper bound (3-line permutation-convexity proof)**: Let $\mu_{\mathrm{Rad}}$ be the uniform probability measure on $\{-1, +1\}^d \subset B_{\ell_\infty^d} = B_{(\ell_1^d)^*}$. For any $x = (x_1, \dots, x_d) \in \mathbb{R}^d$, sign-invariance of $\boldsymbol{\varepsilon} \sim \mu_{\mathrm{Rad}}$ replaces $x_i$ by $|x_i|$, and permutation-invariance plus convexity of $|\cdot|$ (Jensen's inequality over the symmetric group $S_d$) gives
$$
\mathbb{E}\left[\left|\sum_{i=1}^d \varepsilon_i x_i\right|\right]
= \frac{1}{d!} \sum_{\pi \in S_d} \mathbb{E}\left[\left|\sum_{i=1}^d \varepsilon_i |x_{\pi(i)}|\right|\right]
\;\ge\; \mathbb{E}\left[\left|\sum_{i=1}^d \varepsilon_i \left(\frac{1}{d!} \sum_{\pi \in S_d} |x_{\pi(i)}|\right)\right|\right]
= \frac{\|x\|_1}{d}\, \mathbb{E}\left[\left|\sum_{i=1}^d \varepsilon_i\right|\right]
= \frac{K_d}{d}\, \|x\|_1.
$$
Hence $\|x\|_1 \le \frac{d}{K_d} \int_{\{\pm 1\}^d} |\langle \varepsilon, x \rangle|\, d\mu_{\mathrm{Rad}}(\varepsilon)$ for all $x \in \mathbb{R}^d$, so $\pi_1(\mathrm{id}_{\ell_1^d}) \le d / K_d$.

**Exact binomial closed form (2-line telescoping identity)**: Write $\sum_{i=1}^d \varepsilon_i = 2 B - d$ with $B \sim \mathrm{Bin}(d, \frac{1}{2})$, and use the exact identity $(2k - d)\binom{d}{k} = d\big(\binom{d-1}{k-1} - \binom{d-1}{k}\big)$:
- For $d = 2m$: $K_{2m} = \frac{2}{2^{2m}} \sum_{k=m+1}^{2m} (2k - 2m)\binom{2m}{k} = \frac{4m}{2^{2m}} \binom{2m-1}{m} = \frac{2m}{2^{2m}} \binom{2m}{m}$, so $\frac{2m}{K_{2m}} = \frac{2^{2m}}{\binom{2m}{m}}$.
- For $d = 2m+1$: $K_{2m+1} = \frac{2}{2^{2m+1}} \sum_{k=m+1}^{2m+1} (2k - 2m - 1)\binom{2m+1}{k} = \frac{2m+1}{2^{2m}} \binom{2m}{m}$, so $\frac{2m+1}{K_{2m+1}} = \frac{2^{2m}}{\binom{2m}{m}}$.

(4) The odd-dimension equality is immediate by comparing (2) and (3). For even $d = 2m$ ($m \ge 1$), the inequality $\pi_1(\mathrm{id}_{\ell_2^{2m}}) < \pi_1(\mathrm{id}_{\ell_1^{2m}})$ is equivalent to $a_m := 2m\big(\frac{\binom{2m}{m}}{2^{2m}}\big)^2 < \frac{2}{\pi}$. Since
$$
\frac{a_{m+1}}{a_m} = \frac{m+1}{m}\left(\frac{2m+1}{2m+2}\right)^2 = \frac{4m^2 + 4m + 1}{4m^2 + 4m} > 1 \qquad (\forall m \ge 1)
$$
and $\lim_{m \to \infty} a_m = \frac{2}{\pi}$ by Stirling's formula, $a_m$ increases strictly to $\frac{2}{\pi}$, proving $a_m < \frac{2}{\pi}$ for every $m \ge 1$. $\square$

---

## 4. Exact $n = 3$ Phase Transition: Breakdown of Ambient $L^1$-Subspace Martingale Projection & Linear Martingale Lifting

Why does the $5$-line proof of Theorem P5-B2 yield the exact factor $\frac{1}{2}\pi_1(\mathrm{id}_E)$ at $n = 2$, while Theorem P5-B3 incurs a factor $\frac{3}{4}$ at $n = 3$ and $1$ at general $n$? We now prove that this is **not** merely an artifact of our proof: at horizon $n = 3$, the **stronger integral domination** (equivalently, isometric martingale projection from an ambient $L^1(\nu)$ space into a subspace $E \subset L^1(\nu)$, and equivalently the existence of a universal $\frac{1}{2}$-optimal linear martingale operator $\mathcal{L}_\tau$) **genuinely breaks down**!

For any finite-dimensional subspace $E \subset L^1(\nu)$ (equipped with the inherited $L^1(\nu)$ norm $\|x\|_E = \int |\langle v, x \rangle|\, d\nu(v)$), notice that the ambient $L^1(\nu)$ martingale distance satisfies $d_{\mathrm{opt}, L^1(\nu)}(\mathbf{X}, \mathcal{M}_n(L^1(\nu))) \le \int d_{\mathrm{opt}, \mathbb{R}}(\langle v, \mathbf{X}\rangle, \mathcal{M}_n(\mathbb{R}))\, d\nu(v) = \frac{1}{2}\int \mathrm{Osc}(\langle v, \mathbf{X} \rangle)\, d\nu(v)$ via coordinatewise $1$D Snell-midpoint martingales. Define the **horizon-$n$ integral-domination constant**:
$$
\kappa_n(E \hookrightarrow L^1(\nu))
\;:=\; \sup_{\mathbf{X} \in \mathcal{A}_n(E) \setminus \mathcal{M}_n(E)}
\frac{d_{\mathrm{opt}, E}(\mathbf{X}, \mathcal{M}_n(E))}{\frac{1}{2}\int \mathrm{Osc}(\langle v, \mathbf{X} \rangle)\, d\nu(v)},
$$
so that the ambient-to-subspace martingale projection ratio $\sup_{\mathbf{X}} d_{\mathrm{opt}, E}(\mathbf{X}, \mathcal{M}_n(E)) / d_{\mathrm{opt}, L^1(\nu)}(\mathbf{X}, \mathcal{M}_n(L^1(\nu)))$ is always at least $\kappa_n(E \hookrightarrow L^1(\nu))$. By Theorems P5-B2 and P5-B3, $\kappa_2(E \hookrightarrow L^1(\nu)) = 1$ for *every* $E$ and $\nu$, $\kappa_3(E \hookrightarrow L^1(\nu)) \le \frac{3}{2}$, and $\kappa_n(E \hookrightarrow L^1(\nu)) \le 2$ for *every* $n \ge 1$. The next theorem proves that $\kappa_3$ is **strictly greater than $1$** on an explicit $5$-dimensional hyperplane of $\ell_1^6$.

### Theorem P5-B5 (Exact $n = 3$ Phase Transition on the Zero-Sum Hyperplane $H_5 \subset \ell_1^6$)
Let $H_5 := \{y \in \mathbb{R}^6 : \sum_{k=1}^6 y_k = 0\}$ equipped with the inherited $\ell_1^6$ norm $\|y\|_{H_5} := \sum_{k=1}^6 |y_k|$. Let $\Omega = \{0, 1\}$ with $\mathbb{P}(0) = \mathbb{P}(1) = \frac{1}{2}$, trivial $\mathcal{F}_0 = \{\emptyset, \Omega\}$, and $\mathcal{F}_1 = \mathcal{F}_2 = \mathcal{F}_3 = 2^\Omega$. Define the horizon-$3$ adapted integer process $\mathbf{Z} = (\mathbf{Z}_0, \mathbf{Z}_1, \mathbf{Z}_2, \mathbf{Z}_3)$ taking values in $H_5$ by $\mathbf{Z}_0 = (0, 0, 0, 0, 0, 0)$ and:
$$
\begin{array}{c|ccc|ccc}
k & Z_1^{(k)}(0) & Z_2^{(k)}(0) & Z_3^{(k)}(0) & Z_1^{(k)}(1) & Z_2^{(k)}(1) & Z_3^{(k)}(1) \\ \hline
1 & -1 & -1 & +1 & -1 & -1 & -1 \\
2 & +1 & +1 & +1 & +1 & +1 & -1 \\
3 & -1 & +1 & -1 & -1 & -1 & -1 \\
4 & +1 & +1 & +1 & +1 & -1 & +1 \\
5 & 0  & -2 & -2 & 0  & 0  & 0  \\
6 & 0  & 0  & 0  & 0  & +2 & +2
\end{array}
$$
Let $p = (p_0, p_1, p_2, p_3) := \big(\frac{2}{5}, \frac{1}{5}, \frac{1}{5}, \frac{1}{5}\big)$ be a deterministic probability distribution on $\{0, 1, 2, 3\}$. Then:
1. **(Zero-Sum & Unit Oscillation)**: $\sum_{k=1}^6 Z_t^{(k)}(\omega) = 0$ for all $(t, \omega)$ (so $\mathbf{Z} \in \mathcal{A}_3(H_5)$), and $\mathrm{Osc}(Z^{(k)}) = 1$ for every $k \in \{1, \dots, 6\}$, so
   $$
   d_{\mathrm{opt}, \ell_1^6}(\mathbf{Z}, \mathcal{M}_3(\ell_1^6)) \;\le\; \frac{1}{2} \sum_{k=1}^6 \mathrm{Osc}(Z^{(k)}) \;=\; 3.
   $$
2. **(Strict Subspace Projection Excess at $n = 3$)**: Every $H_5$-valued martingale $\mathbf{M} \in \mathcal{M}_3(H_5)$ satisfies
   $$
   \max_{t \in \{0, 1, 2, 3\}} \mathbb{E}\big[\|\mathbf{Z}_t - \mathbf{M}_t\|_{\ell_1^6}\big]
   \;\ge\; \sum_{t=0}^3 p_t\,\mathbb{E}\big[\|\mathbf{Z}_t - \mathbf{M}_t\|_{\ell_1^6}\big]
   \;\ge\; \frac{16}{5} \;>\; 3.
   $$
   Consequently, both the integral-domination constant and the subspace projection ratio satisfy
   $$
   \frac{d_{\mathrm{opt}, H_5}(\mathbf{Z}, \mathcal{M}_3(H_5))}{d_{\mathrm{opt}, \ell_1^6}(\mathbf{Z}, \mathcal{M}_3(\ell_1^6))}
   \;\ge\; \kappa_3(H_5 \hookrightarrow \ell_1^6)
   \;\ge\; \frac{16}{15} \;>\; 1 \;=\; \kappa_2(E \hookrightarrow L^1(\nu)).
   $$
3. **(Impossibility of a Universal $\frac{1}{2}$-Optimal Linear Martingale Operator at $n = 3$)**: For the fixed deterministic time distribution $p = (\frac{2}{5}, \frac{1}{5}, \frac{1}{5}, \frac{1}{5})$, **every** linear operator $\mathcal{L} : \mathcal{A}_3(\mathbb{R}) \to \mathcal{M}_3(\mathbb{R})$ suffers
   $$
   \max_{1 \le k \le 6} \frac{\sum_{t=0}^3 p_t\,\mathbb{E}\big[|Z_t^{(k)} - (\mathcal{L} Z^{(k)})_t|\big]}{\mathrm{Osc}(Z^{(k)})} \;\ge\; \frac{8}{15} \;>\; \frac{1}{2}.
   $$
4. **(Failure of Unnormalized Integral Domination on a Normalized Unit-Sphere Measure $\mu$)**: On $H_5$ endowed with $\|y\|_{H_5} = \sum_{k=1}^6 |y_k|$, the six coordinate functionals $v_k := 2 e_k$ satisfy $\|v_k\|_{H_5^*} = 1$ (since $\max\{y_k : \sum_j y_j = 0,\, \sum_j |y_j| \le 1\} = \frac{1}{2}$) and $\|y\|_{H_5} = 3 \cdot \frac{1}{6}\sum_{k=1}^6 |\langle v_k, y \rangle|$ identically on $H_5$ (with $C_\mu = 3$). Yet $d_{\mathrm{opt}, H_5}(\mathbf{Z}, \mathcal{M}_3(H_5)) \ge \frac{16}{5} > 3 = \frac{C_\mu}{2}\cdot\frac{1}{6}\sum_{k=1}^6 \mathrm{Osc}(\langle v_k, \mathbf{Z} \rangle)$.

*Proof.*
(1) Summing each column of the table directly gives $0$ at every $(t, \omega)$: at $t = 0$, $0$; at $(1, 0)$ and $(1, 1)$, $-1+1-1+1+0+0 = 0$; at $(2, 0)$, $-1+1+1+1-2+0 = 0$; at $(3, 0)$, $1+1-1+1-2+0 = 0$; at $(2, 1)$, $-1+1-1-1+0+2 = 0$; at $(3, 1)$, $-1-1-1+1+0+2 = 0$.
Since $\mathcal{F}_1 = \mathcal{F}_2 = \mathcal{F}_3 = 2^\Omega$, any pure stopping time $T \in \mathcal{T}_3$ either stops at $T \equiv 0$ (giving $Z_0^{(k)} = 0$) or chooses $(t_0, t_1) \in \{1, 2, 3\}^2$ on atoms $(0, 1)$ (giving $\frac{1}{2}(Z_{t_0}^{(k)}(0) + Z_{t_1}^{(k)}(1))$):
- $k = 1$: $\max_{t \ge 1} Z_t^{(1)}(0) = 1$, $\max_{t \ge 1} Z_t^{(1)}(1) = -1 \implies U_0 = \max(0, 0) = 0$; $\min_{t \ge 1} Z_t^{(1)}(0) = -1$, $\min_{t \ge 1} Z_t^{(1)}(1) = -1 \implies L_0 = -1$; hence $\mathrm{Osc}(Z^{(1)}) = 1$.
- $k = 2$: symmetric image $-Z^{(1)}$ with atoms swapped $\implies \mathrm{Osc}(Z^{(2)}) = 1$.
- $k = 3$: $\max$ on $(0, 1)$ is $(1, -1) \implies U_0 = 0$; $\min$ is $(-1, -1) \implies L_0 = -1$; hence $\mathrm{Osc}(Z^{(3)}) = 1$.
- $k = 4$: symmetric image $-Z^{(3)}$ with atoms swapped $\implies \mathrm{Osc}(Z^{(4)}) = 1$.
- $k = 5$: $\max$ on $(0, 1)$ is $(0, 0) \implies U_0 = 0$; $\min$ is $(-2, 0) \implies L_0 = -1$; hence $\mathrm{Osc}(Z^{(5)}) = 1$.
- $k = 6$: symmetric image $-Z^{(5)}$ with atoms swapped $\implies \mathrm{Osc}(Z^{(6)}) = 1$.
In the ambient space $\ell_1^6$, applying the 1D Snell-midpoint martingale $M^{*(k)}$ independently to each coordinate $Z^{(k)}$ yields $d_{\mathrm{opt}, \ell_1^6}(\mathbf{Z}, \mathcal{M}_3(\ell_1^6)) \le \sum_{k=1}^6 \sup_T \mathbb{E}[|Z_T^{(k)} - M_T^{*(k)}|] = \frac{1}{2}\sum_{k=1}^6 \mathrm{Osc}(Z^{(k)}) = 3$.

(2) Define the explicit $\pm 1$ sign matrix $U_{k, t}(\omega) \in \{-1, +1\}$:
$$
\begin{array}{c|c|ccc|ccc}
k & U_{k,0} & U_{k,1}(0) & U_{k,2}(0) & U_{k,3}(0) & U_{k,1}(1) & U_{k,2}(1) & U_{k,3}(1) \\ \hline
1 & +1 & -1 & -1 & +1 & -1 & -1 & -1 \\
2 & -1 & +1 & +1 & +1 & +1 & +1 & -1 \\
3 & +1 & -1 & +1 & -1 & -1 & -1 & -1 \\
4 & -1 & +1 & +1 & +1 & +1 & -1 & +1 \\
5 & +1 & +1 & -1 & -1 & -1 & -1 & -1 \\
6 & -1 & +1 & +1 & +1 & -1 & +1 & +1
\end{array}
$$
**Crucial cancellation check**: For *every* row $k \in \{1, \dots, 6\}$, direct arithmetic gives:
$$
p_0 U_{k,0} + p_1 U_{k,1}(0) + p_2 U_{k,2}(0) + p_3 U_{k,3}(0) = +\frac{1}{5},
\qquad
p_0 U_{k,0} + p_1 U_{k,1}(1) + p_2 U_{k,2}(1) + p_3 U_{k,3}(1) = -\frac{1}{5}.
$$
*(Explicitly: rows $1, 3, 5$ have $\frac{2}{5}(+1) + \frac{1}{5}(-1) = +\frac{1}{5}$ on atom $0$ and $\frac{2}{5}(+1) + \frac{1}{5}(-3) = -\frac{1}{5}$ on atom $1$; rows $2, 4, 6$ have $\frac{2}{5}(-1) + \frac{1}{5}(+3) = +\frac{1}{5}$ on atom $0$ and $\frac{2}{5}(-1) + \frac{1}{5}(+1) = -\frac{1}{5}$ on atom $1$.)*

Now let $\mathbf{M} \in \mathcal{M}_3(H_5)$ be **any** $H_5$-valued martingale. Since $\mathcal{F}_1 = \mathcal{F}_2 = \mathcal{F}_3$, we have $\mathbf{M}_1(a) = \mathbf{M}_2(a) = \mathbf{M}_3(a) =: \mathbf{m}_a \in H_5$ for $a \in \{0, 1\}$, and $\mathbf{M}_0 = \frac{1}{2}(\mathbf{m}_0 + \mathbf{m}_1)$. Therefore,
$$
\sum_{k=1}^6 \sum_{t=0}^3 p_t\,\mathbb{E}\big[U_{k, t} M_t^{(k)}\big]
= \frac{1}{2} \sum_{k=1}^6 \left(\frac{1}{5} m_{0, k} - \frac{1}{5} m_{1, k}\right)
= \frac{1}{10} \sum_{k=1}^6 m_{0, k} - \frac{1}{10} \sum_{k=1}^6 m_{1, k}
= 0 - 0 = 0,
$$
because $\mathbf{m}_0, \mathbf{m}_1 \in H_5$. Meanwhile, direct evaluation of $\sum_{t=0}^3 p_t\,\mathbb{E}[U_{k, t} Z_t^{(k)}]$ gives $\frac{3}{5}$ for each $k \in \{1, 2, 3, 4\}$ and $\frac{2}{5}$ for each $k \in \{5, 6\}$ (since $Z_0^{(k)} = 0$ and $U_{k, t}(\omega) Z_t^{(k)}(\omega) = |Z_t^{(k)}(\omega)|$ everywhere!), so:
$$
\sum_{t=0}^3 p_t\,\mathbb{E}\big[\|\mathbf{Z}_t - \mathbf{M}_t\|_{\ell_1^6}\big]
\ge \sum_{k=1}^6 \sum_{t=0}^3 p_t\,\mathbb{E}\big[U_{k, t}(Z_t^{(k)} - M_t^{(k)})\big]
= \sum_{k=1}^6 \sum_{t=0}^3 p_t\,\mathbb{E}\big[U_{k, t} Z_t^{(k)}\big]
= 4 \cdot \frac{3}{5} + 2 \cdot \frac{2}{5}
= \frac{16}{5}.
$$
Thus $d_{\mathrm{opt}, H_5}(\mathbf{Z}, \mathcal{M}_3(H_5)) \ge \frac{16}{5}$ and $\kappa_3(H_5 \hookrightarrow \ell_1^6) \ge \frac{16/5}{3} = \frac{16}{15}$.

(3) Let $\mathcal{L} : \mathcal{A}_3(\mathbb{R}) \to \mathcal{M}_3(\mathbb{R})$ be any linear operator, and set $M^{(k)} := \mathcal{L}(Z^{(k)}) \in \mathcal{M}_3(\mathbb{R})$ for $k = 1, \dots, 6$. By linearity of $\mathcal{L}$ and $\sum_{k=1}^6 Z^{(k)} \equiv 0$, we have $\sum_{k=1}^6 M^{(k)} = \mathcal{L}(\sum_{k=1}^6 Z^{(k)}) = \mathcal{L}(0) = 0$, so $\mathbf{M} := (M^{(1)}, \dots, M^{(6)}) \in \mathcal{M}_3(H_5)$. Applying (2) and dividing by $6$ gives
$$
\max_{1 \le k \le 6} \sum_{t=0}^3 p_t\,\mathbb{E}\big[|Z_t^{(k)} - (\mathcal{L} Z^{(k)})_t|\big]
\ge \frac{1}{6} \sum_{k=1}^6 \sum_{t=0}^3 p_t\,\mathbb{E}\big[|Z_t^{(k)} - M_t^{(k)}|\big]
\ge \frac{1}{6} \cdot \frac{16}{5}
= \frac{8}{15} > \frac{1}{2}.
$$

(4) For every $y \in H_5$, $2|y_k| \le \sum_{j=1}^6 |y_j|$ (since $|y_k| = |\sum_{j \ne k} y_j| \le \sum_{j \ne k} |y_j|$), with equality at $y = \frac{1}{2}(e_k - e_{k'})$, so $\|2 e_k\|_{H_5^*} = 1$. Moreover $3 \cdot \frac{1}{6}\sum_{k=1}^6 |2 y_k| = \|y\|_{H_5}$ identically on $H_5$, while $\frac{3}{2} \cdot \frac{1}{6}\sum_{k=1}^6 \mathrm{Osc}(2 Z^{(k)}) = 3 < \frac{16}{5}$. $\square$

> **Remark (Sharp Open Question for $n \ge 3$)**: Theorem P5-B5 proves that the $n = 2$ integral-domination mechanism ($\kappa_2 = 1$) fails strictly at $n = 3$ ($\kappa_3 \ge \frac{16}{15} > 1$). However, on $H_5$ itself, $\mathrm{Osc}_{H_5}^{\mathrm{weak}}(\mathbf{Z}) = 4$ (in the unscaled $\ell_1^6$ norm, since $\max_{s \in \{\pm 1\}^6} \mathrm{Osc}(\sum_k s_k Z^{(k)}) = 4$), so $d_{\mathrm{opt}, H_5}(\mathbf{Z}) / \mathrm{Osc}_{H_5}^{\mathrm{weak}}(\mathbf{Z}) \approx 0.80 < \frac{1}{2}\pi_1(\mathrm{id}_{H_5})$. Across $2,500+$ alternating-LP and hill-climbing experiments on $10$ Banach spaces ($\ell_2^2, \ell_2^3, \ell_1^2, \ell_1^3, \ell_1^4, \ell_{1.5}^2, \ell_3^2, \ell_4^2$, regular/irregular polygons, and 3D prisms) at $n = 2, 3, 4$, no process has ever exceeded $\frac{1}{2}\pi_1(\mathrm{id}_E)$. Whether $\Psi_E(n) = \frac{1}{2}\pi_1(\mathrm{id}_E)$ holds **exactly** for all $n \ge 3$ and all $E$ (despite $\kappa_3 > 1$!), or whether some $n \ge 3$ process strictly exceeds $\frac{1}{2}\pi_1(\mathrm{id}_E)$, remains a crisp open problem pinned tightly inside $[\frac{1}{2}\pi_1(\mathrm{id}_E),\; \pi_1(\mathrm{id}_E)]$ (and $[\frac{1}{2}\pi_1(\mathrm{id}_E),\; \frac{3}{4}\pi_1(\mathrm{id}_E)]$ at $n = 3$).

---

## 5. Multi-Asset Pathwise Distance Law $\Phi_E(n) = \Theta(n\,\pi_1(\mathrm{id}_E))$

Recall from Phase 3 (Theorem P3-1, `notes/phase3_op1prime.md`) the exact $1$-dimensional pathwise-to-oscillation constant:
$$
\alpha_n \;:=\; \Phi_{\mathrm{Osc}}(n) \;=\; \frac{n}{3} + \frac{1}{9} + \frac{(-1)^{n-1}}{9 \cdot 2^n} \qquad (\forall n \ge 1; \quad \alpha_1 = \tfrac{1}{2},\; \alpha_2 = \tfrac{3}{4},\; \alpha_3 = \tfrac{9}{8},\; \dots).
$$

### Theorem P5-B6 (Multi-Asset Pathwise Distance $\Phi_E(n)$: Exact Tensor Lower Bounds, Universal Pinning, and Exact $\ell_\infty^d$ Formula)
Let $E = (\mathbb{R}^d, \|\cdot\|_E)$ be any finite-dimensional real normed space.
1. **(Exact $n = 1$ Formula)**: $\Phi_E^{\mathrm{triv}}(1) = \frac{1}{2}$ and $\Phi_E^{\mathrm{gen}}(1) = \frac{1}{2}\pi_1(\mathrm{id}_E) = \alpha_1\,\pi_1(\mathrm{id}_E)$.
2. **(Universal Tensor-Product Lower Bounds)**: For every $n \ge 1$ (general $\mathcal{F}_0$) and every $n \ge 2$ (trivial $\mathcal{F}_0$),
   $$
   \Phi_E^{\mathrm{gen}}(n) \;\ge\; \alpha_n\,\pi_1(\mathrm{id}_E),
   \qquad
   \Phi_E^{\mathrm{triv}}(n) \;\ge\; \alpha_{n-1}\,\pi_1(\mathrm{id}_E).
   $$
3. **(Universal Upper Bound — Joint $\Theta(n\,\pi_1(\mathrm{id}_E))$ Scaling)**: For every $n \ge 1$,
   $$
   \Phi_E^{\mathrm{gen}}(n) \;\le\; (n + 1)\,\Psi_E^{\mathrm{gen}}(n) \;\le\; (n + 1)\,\pi_1(\mathrm{id}_E)
   $$
   (sharpened to $\frac{3}{2}\pi_1(\mathrm{id}_E)$ at $n = 2$ and $3\pi_1(\mathrm{id}_E)$ at $n = 3$). In particular, for every finite-dimensional Banach space $E$, both $\Phi_E^{\mathrm{gen}}(n)$ and $\Phi_E^{\mathrm{triv}}(n)$ grow jointly as $\Theta\big(n\,\pi_1(\mathrm{id}_E)\big)$ with explicit universal leading-order constants in $\big[\frac{1}{3},\, 1\big]$.
4. **(Exact All-$n$, All-$d$ Formula for $\ell_\infty^d$)**: For every $d \ge 1$ and every $n \ge 1$,
   $$
   \Phi_{\ell_\infty^d}^{\mathrm{gen}}(n) \;=\; d\,\alpha_n \;=\; \pi_1(\mathrm{id}_{\ell_\infty^d})\,\alpha_n \qquad (\text{EXACT EQUALITY!}).
   $$

*Proof.*
(1) At $n = 1$, for any $\mathbf{X} = (\mathbf{X}_0, \mathbf{X}_1)$, setting $\mathbf{M}_0 := \frac{1}{2}(\mathbf{X}_0 + \mathbb{E}[\mathbf{X}_1 \mid \mathcal{F}_0])$ and $\mathbf{M}_1 := \mathbf{X}_1 - \frac{1}{2}(\mathbb{E}[\mathbf{X}_1 \mid \mathcal{F}_0] - \mathbf{X}_0)$ gives $\|\mathbf{X}_0 - \mathbf{M}_0\|_E = \|\mathbf{X}_1 - \mathbf{M}_1\|_E = \frac{1}{2}\|\mathbb{E}[\mathbf{X}_1 \mid \mathcal{F}_0] - \mathbf{X}_0\|_E$ **pointwise**, so $\max_{t \in \{0, 1\}} \|\mathbf{X}_t - \mathbf{M}_t\|_E$ coincides with $d_{\mathrm{opt}, E}$, giving $\Phi_E^{\mathrm{triv}}(1) = \Psi_E^{\mathrm{triv}}(1) = \frac{1}{2}$ and $\Phi_E^{\mathrm{gen}}(1) = \Psi_E^{\mathrm{gen}}(1) = \frac{1}{2}\pi_1(\mathrm{id}_E)$ by Theorem P5-B2(2).

(2) **General $\mathcal{F}_0$**: Fix any finitely supported nonzero random vector $\mathbf{V} \in E$ and any 1D adapted process $X = (X_0, \dots, X_n)$ independent of $\mathbf{V}$. Define $\mathbf{X}_t := X_t \cdot \mathbf{V}$ with filtration $\mathcal{G}_t := \sigma(\mathbf{V}) \vee \mathcal{F}_t^X$ (so $\mathbf{V} \in \mathcal{G}_0$).
- For every $u \in B_{E^*}$, conditioning on $\mathbf{V} \in \mathcal{G}_0$ yields $\mathrm{Osc}(\langle u, \mathbf{X} \rangle) = \mathbb{E}[\mathrm{Osc}(\langle u, \mathbf{V} \rangle X \mid \mathbf{V})] = \mathbb{E}[|\langle u, \mathbf{V} \rangle|]\,\mathrm{Osc}(X)$, so $\mathrm{Osc}_E^{\mathrm{weak}}(\mathbf{X}) = \big(\sup_{u \in B_{E^*}} \mathbb{E}[|\langle u, \mathbf{V} \rangle|]\big)\,\mathrm{Osc}(X)$.
- For every $\mathbf{M} \in \mathcal{M}_n(E)$ and each realized value $\mathbf{v}$ of $\mathbf{V}$, pick a norming dual vector $\mathbf{u}(\mathbf{v}) \in B_{E^*}$ with $\langle \mathbf{u}(\mathbf{v}), \mathbf{v} \rangle = \|\mathbf{v}\|_E$. Then $M_t^{(\mathbf{v})} := \langle \mathbf{u}(\mathbf{v}), \mathbf{M}_t \rangle$ is a 1D $(\mathcal{F}_t^X)$-martingale on $\{\mathbf{V} = \mathbf{v}\}$, so
  $$
  \mathbb{E}\left[\max_{0 \le t \le n} \|\mathbf{X}_t - \mathbf{M}_t\|_E \;\middle|\; \mathbf{V} = \mathbf{v}\right]
  \ge \mathbb{E}\left[\max_{0 \le t \le n} \big|\|\mathbf{v}\|_E X_t - M_t^{(\mathbf{v})}\big| \;\middle|\; \mathbf{V} = \mathbf{v}\right]
  \ge \|\mathbf{v}\|_E\, d_{\infty, 1}(X, \mathcal{M}_n(\mathbb{R})).
  $$
  Averaging over $\mathbf{V}$ gives $d_{\infty, 1, E}(\mathbf{X}, \mathcal{M}_n(E)) \ge \mathbb{E}[\|\mathbf{V}\|_E]\, d_{\infty, 1}(X, \mathcal{M}_n(\mathbb{R}))$. Taking the supremum over $\mathbf{V}$ and letting $X$ approach the Phase 3 caterpillar limit $d_{\infty, 1}(X)/\mathrm{Osc}(X) \uparrow \alpha_n$ (Theorem P3-1) yields $\Phi_E^{\mathrm{gen}}(n) \ge \alpha_n\,\pi_1(\mathrm{id}_E)$.

**Trivial $\mathcal{F}_0$ ($n \ge 2$)**: Symmetrize $\widetilde{\mathbf{V}} := \sigma \mathbf{V}$ ($\sigma \sim \mathrm{Unif}\{\pm 1\}$ independent of $\mathbf{V}$ and $X$), let $X = (X_0, \dots, X_{n-1})$ be a horizon-$(n-1)$ 1D process independent of $\widetilde{\mathbf{V}}$, and set $\mathbf{X}_0 := \mathbf{0}$ and $\mathbf{X}_t := X_{t-1} \cdot \widetilde{\mathbf{V}}$ for $t = 1, \dots, n$, with $\mathcal{G}_0 = \{\emptyset, \Omega\}$ and $\mathcal{G}_t = \sigma(\widetilde{\mathbf{V}}) \vee \mathcal{F}_{t-1}^X$ ($t \ge 1$).
- For every $u \in B_{E^*}$, conditioned on $\widetilde{\mathbf{V}} = \mathbf{v}$ at $t = 1$, the upper Snell value of $\langle u, \mathbf{X} \rangle$ is $\langle u, \mathbf{v} \rangle_+ U_0(X) + \langle u, \mathbf{v} \rangle_- (-L_0(X))$. By symmetry of $\widetilde{\mathbf{V}}$, $\mathbb{E}[\langle u, \widetilde{\mathbf{V}} \rangle_+] = \mathbb{E}[\langle u, \widetilde{\mathbf{V}} \rangle_-] = \frac{1}{2}\mathbb{E}[|\langle u, \mathbf{V} \rangle|]$, so $\mathbb{E}[U_1(u)] = \frac{1}{2}\mathbb{E}[|\langle u, \mathbf{V} \rangle|]\,\mathrm{Osc}(X) \ge 0$. Hence $U_0(u) = \max(0, \mathbb{E}[U_1(u)]) = \frac{1}{2}\mathbb{E}[|\langle u, \mathbf{V} \rangle|]\,\mathrm{Osc}(X)$, and by symmetry $L_0(u) = -U_0(u)$, giving $\mathrm{Osc}_E^{\mathrm{weak}}(\mathbf{X}) = \big(\sup_{u \in B_{E^*}} \mathbb{E}[|\langle u, \mathbf{V} \rangle|]\big)\,\mathrm{Osc}(X)$.
- Restricting any $\mathbf{M} \in \mathcal{M}_n(E)$ to times $\{1, \dots, n\}$ and conditioning on $\widetilde{\mathbf{V}} = \mathbf{v} \in \mathcal{G}_1$ gives, via the same norming-functional projection $\mathbf{u}(\mathbf{v})$, $d_{\infty, 1, E}(\mathbf{X}, \mathcal{M}_n(E)) \ge \mathbb{E}[\|\mathbf{V}\|_E]\, d_{\infty, 1}(X, \mathcal{M}_{n-1}(\mathbb{R}))$. Letting $X$ approach $\alpha_{n-1}$ gives $\Phi_E^{\mathrm{triv}}(n) \ge \alpha_{n-1}\,\pi_1(\mathrm{id}_E)$.

(3) Choosing $\mathbf{M}^* \in \mathcal{M}_n(E)$ minimizing $\sup_{T \in \mathcal{T}_n} \mathbb{E}[\|\mathbf{X}_T - \mathbf{M}_T\|_E]$ (or a minimizing sequence) and using $\max_{0 \le t \le n} \|\mathbf{X}_t - \mathbf{M}_t^*\|_E \le \sum_{t=0}^n \|\mathbf{X}_t - \mathbf{M}_t^*\|_E$ yields
$$
d_{\infty, 1, E}(\mathbf{X}, \mathcal{M}_n(E))
\le \sum_{t=0}^n \mathbb{E}\big[\|\mathbf{X}_t - \mathbf{M}_t^*\|_E\big]
\le (n + 1)\, d_{\mathrm{opt}, E}(\mathbf{X}, \mathcal{M}_n(E))
\le (n + 1)\,\Psi_E^{\mathrm{gen}}(n)\,\mathrm{Osc}_E^{\mathrm{weak}}(\mathbf{X}),
$$
and Theorems P5-B2 and P5-B3 give the stated constants at $n = 2, 3$ and general $n$.

(4) For $E = \ell_\infty^d$, apply the Phase 3 optimal 1D pathwise martingale $M^{*(i)} \in \mathcal{M}_n(\mathbb{R})$ (attaining $d_{\infty, 1}(X^{(i)}, \mathcal{M}_n(\mathbb{R})) \le \alpha_n\,\mathrm{Osc}(X^{(i)})$ by Theorem P3-1) to each coordinate $i = 1, \dots, d$, forming $\mathbf{M}^* = (M^{*(1)}, \dots, M^{*(d)}) \in \mathcal{M}_n(\mathbb{R}^d)$. Then
$$
\mathbb{E}\left[\max_{0 \le t \le n} \|\mathbf{X}_t - \mathbf{M}_t^*\|_\infty\right]
\le \sum_{i=1}^d \mathbb{E}\left[\max_{0 \le t \le n} |X_t^{(i)} - M_t^{*(i)}|\right]
\le \sum_{i=1}^d \alpha_n\,\mathrm{Osc}(X^{(i)})
\le d\,\alpha_n\,\mathrm{Osc}_{\ell_\infty^d}^{\mathrm{weak}}(\mathbf{X}),
$$
matching the lower bound $\Phi_{\ell_\infty^d}^{\mathrm{gen}}(n) \ge \alpha_n\,\pi_1(\mathrm{id}_{\ell_\infty^d}) = d\,\alpha_n$ from (2) with exact equality! $\square$

---

## 6. Exact Rational Verification Catalog (For Python & Lean 4)

| ID | Theorem | Scope / Lean 4 Target | Exact Specification | Target Verified Property |
| :--- | :--- | :--- | :--- | :--- |
| **P5-B1** | Thm. P5-B1 | Finite trees, any $E$ (`[Python]`, `[Lean 4]`) | $\mathbf{H}_t = -\sum_{s<t} \mathbf{W}_s$, $\mathrm{TV}_{E^*}(\mathbf{H}) \le 1$ | Exact primal-dual equality $d_{\mathrm{opt}, E} = \sup_{\mathrm{TV}_{E^*}(\mathbf{H}) \le 1} \mathbb{E}[(\mathbf{H}\bullet\mathbf{X})_n]$ |
| **P5-B2a** | Thm. P5-B2(1)–(2) | All $E$, $n = 2$ (`[Python]`, `[Lean 4]`) | Exact $n = 2$ lift $h_2 = \frac{1}{2} h_1 + r$, $|r| \le \frac{C - |h_1|}{2}$ | Exact $\Psi_E^{\mathrm{triv}}(2) = \Psi_E^{\mathrm{gen}}(2) = \frac{1}{2}\pi_1(\mathrm{id}_E)$; $|g_0|+|g_1|+|g_2| \le C$ |
| **P5-B2b** | Thm. P5-B2(3) | All $E$, det. all $n \ge 1$ (`[Python]`, `[Lean 4]`) | Barycenter $\mathbf{m} = \sum p_s \mathbf{x}_s$ + $\mathbb{E}[|Y - Y'|] \le \frac{1}{2}(b - a)$ | Exact deterministic integral bound $r_E(K) \le \frac{\pi_1(\mathrm{id}_E)}{2}\int w_K(u)\,d\mu(u)$ |
| **P5-B3** | Thm. P5-B3(1)–(2) | All $E$, all $n \ge 2$ (`[Python]`, `[Lean 4]`) | Greedy lift ($2C$) & balanced $n=3$ lift ($\frac{3}{2}C$) | $\frac{1}{2}\pi_1(\mathrm{id}_E) \le \Psi_E(n) \le \pi_1(\mathrm{id}_E)$ ($\forall n \ge 2$); $\Psi_E(3) \le \frac{3}{4}\pi_1(\mathrm{id}_E)$ |
| **P5-B4** | Thm. P5-B4(3)–(4) | $\ell_1^d$ & $\ell_2^d$, all $d \ge 1$ (`[Python]`, `[Lean 4]`) | $S_d$-convexity + telescoping $K_d$ | Exact $\pi_1(\mathrm{id}_{\ell_1^d}) = \frac{2^{2\lfloor d/2 \rfloor}}{\binom{2\lfloor d/2 \rfloor}{\lfloor d/2 \rfloor}}$; odd-dim $\pi_1(\ell_2^{2m+1}) = \pi_1(\ell_1^{2m+1})$ |
| **P5-B5** | Thm. P5-B5 | $H_5 \subset \ell_1^6$, $n = 3$, 2 atoms (`[Python]`, `[Lean 4]`) | Integer process $\mathbf{Z} \in H_5$, signs $U_{k,t} \in \{\pm 1\}$, $p = (\frac{2}{5},\frac{1}{5},\frac{1}{5},\frac{1}{5})$ | Exact $\sum Z^{(k)} = 0$, $\mathrm{Osc}(Z^{(k)}) = 1$, $d_{\mathrm{opt}, H_5} \ge \frac{16}{5} > 3$ ($\kappa_3 \ge \frac{16}{15} > 1$); every linear $\mathcal{L}$ suffers $\ge \frac{8}{15} > \frac{1}{2}$ |
| **P5-B6** | Thm. P5-B6 | All $E$ & $\ell_\infty^d$, all $n \ge 1$ (`[Python]`, `[Lean 4]`) | Tensor caterpillar $X^{(n,\epsilon)} \cdot \mathbf{V}$ & coordwise $\ell_\infty^d$ | Exact $\Phi_{\ell_\infty^d}^{\mathrm{gen}}(n) = d\,\alpha_n$; universal $\alpha_n\,\pi_1(\mathrm{id}_E) \le \Phi_E^{\mathrm{gen}}(n) \le (n+1)\,\pi_1(\mathrm{id}_E)$ |
