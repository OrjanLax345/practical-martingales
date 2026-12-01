# Positive Theory of Martingales for Practical Purposes (MPP)

This note develops a rigorous, publication-grade mathematical framework for David Aldous's open problem:

> *Give a mathematically useful definition of a discrete-time process $X_0, \dots, X_n$ being a "martingale for practical purposes" (MPP), so that failure means it is practical (efficiently computable) to find a stopping time $T$ with $\mathbb{E}[X_T] \neq \mathbb{E}[X_0]$. Can a natural polynomial-size collection of stopping-time constraints define a tractable such class?*

Every theorem below is proved in full with exact constants, explicit hypotheses, and clean handling of both two-sided optional-stopping gaps $|\mathbb{E}[X_T] - \mathbb{E}[X_0]|$ and one-sided Snell gaps. Section 5 flags the exact statements targeted for Lean 4 formalization and Python verification.

---

## 0. Standing Notation and Setup

Let $(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t=0}^n, \mathbb{P})$ be a discrete-time filtered probability space with finite horizon $n \in \mathbb{N}_{\ge 1}$. Let $X = (X_t)_{t=0}^n$ be an $(\mathcal{F}_t)$-adapted integrable real-valued process ($X_t \in L^1(\mathbb{P})$ and $X_t$ is $\mathcal{F}_t$-measurable for every $t \in \{0, \dots, n\}$).

- **Increments and predictable drift**: For each $t \in \{0, \dots, n-1\}$, define
  $$\Delta_t := X_{t+1} - X_t, \qquad \mu_t := \mathbb{E}[\Delta_t \mid \mathcal{F}_t].$$
  When boundedness is assumed, we write $X_t \in [a, b]$ a.s. with range $R := b - a > 0$ (e.g., $R = 1$ for $[0, 1]$ and $R = 2$ for $[-1, 1]$), so $|\Delta_t| \le R$ and $|\mu_t| \le R$ a.s.
- **Stopping times**: Let $\mathcal{T}_n = \mathcal{T}_n(\mathcal{F})$ denote the set of all (deterministic) $(\mathcal{F}_t)$-stopping times $T : \Omega \to \{0, 1, \dots, n\}$, i.e., maps satisfying $\{T \le t\} \in \mathcal{F}_t$ for all $t \in \{0, \dots, n\}$ (equivalently $\{T > t\} \in \mathcal{F}_t$ for all $t \in \{0, \dots, n-1\}$, with $\{T > n\} = \emptyset$). For $0 \le s \le n$, let $\mathcal{T}_{s, n} := \{T \in \mathcal{T}_n : T \ge s \text{ a.s.}\}$, and let $\mathrm{const}_t \in \mathcal{T}_n$ denote the constant stopping time $T(\omega) \equiv t$.
- **Martingales**: Let $\mathcal{M}_n = \mathcal{M}_n(\mathcal{F})$ be the set of all integrable $(\mathcal{F}_t)$-martingales $M = (M_t)_{t=0}^n$, and let $\mathcal{M}_n(X_0) := \{M \in \mathcal{M}_n : M_0 = X_0 \text{ a.s.}\}$.
- **Doob decomposition**: Every integrable adapted process $X$ admits a unique (up to a.s. equality) decomposition $X_t = M_t^{\mathrm{Doob}} + A_t$ with $M^{\mathrm{Doob}} \in \mathcal{M}_n(X_0)$ and predictable compensator $A_0 = 0$, $A_t = \sum_{s=0}^{t-1} \mu_s$ ($A_{t+1}$ is $\mathcal{F}_t$-measurable).

---

## 1. Rigorous MPP Definitions and Fundamental Identities

### 1.1 Exact Telescoping Identity

**Theorem 1.1 (Exact Telescoping / Discrete Optional Stopping Identity)** `[Lean 4]`  
For any $(\mathcal{F}_t)$-adapted integrable process $X = (X_t)_{t=0}^n$ and any stopping time $T \in \mathcal{T}_n$:
$$X_T - X_0 = \sum_{t=0}^{n-1} \mathbf{1}_{\{T > t\}} (X_{t+1} - X_t) \quad \text{pointwise on } \Omega,$$
and consequently
$$\mathbb{E}[X_T] - \mathbb{E}[X_0] = \sum_{t=0}^{n-1} \mathbb{E}\big[\mathbf{1}_{\{T > t\}} \Delta_t\big] = \sum_{t=0}^{n-1} \mathbb{E}\big[\mathbf{1}_{\{T > t\}} \mu_t\big].$$

*Proof.* Fix $\omega \in \Omega$ and set $k := T(\omega) \in \{0, \dots, n\}$. Then $\mathbf{1}_{\{T > t\}}(\omega) = 1$ for $0 \le t \le k-1$ and $0$ for $k \le t \le n-1$. Hence
$$\sum_{t=0}^{n-1} \mathbf{1}_{\{T > t\}}(\omega)\big(X_{t+1}(\omega) - X_t(\omega)\big) = \sum_{t=0}^{k-1} \big(X_{t+1}(\omega) - X_t(\omega)\big) = X_k(\omega) - X_0(\omega) = X_T(\omega) - X_0(\omega),$$
where the empty sum for $k = 0$ equals $0 = X_0(\omega) - X_0(\omega)$. Since $X_t \in L^1(\mathbb{P})$ for all $t$, each summand is integrable. Taking expectations yields the first expectation identity; since $\{T > t\} \in \mathcal{F}_t$, the tower property of conditional expectation gives $\mathbb{E}[\mathbf{1}_{\{T > t\}} \Delta_t] = \mathbb{E}[\mathbf{1}_{\{T > t\}} \mathbb{E}[\Delta_t \mid \mathcal{F}_t]] = \mathbb{E}[\mathbf{1}_{\{T > t\}} \mu_t]$. $\square$

### 1.2 $(\mathcal{S}, \varepsilon)$-Practical Martingales and One-Sided vs. Two-Sided Gaps

**Definition 1.2 ($(\mathcal{S}, \varepsilon)$-MPP and Snell Gaps)**  
Let $\mathcal{S} \subseteq \mathcal{T}_n$ be a nonempty class of stopping times and let $\varepsilon \ge 0$. Define:
1. **Two-sided optional-stopping gap**:
   $$\Gamma_{\mathcal{S}}(X) := \sup_{T \in \mathcal{S}} \big|\mathbb{E}[X_T] - \mathbb{E}[X_0]\big|.$$
   We say $X$ is an **$({\mathcal{S}}, \varepsilon)$-martingale for practical purposes** (written **$({\mathcal{S}}, \varepsilon)$-MPP**) if $\Gamma_{\mathcal{S}}(X) \le \varepsilon$.
2. **One-sided (upper and lower) Snell gaps**:
   $$\Gamma_{\mathcal{S}}^+(X) := \sup_{T \in \mathcal{S}} \big(\mathbb{E}[X_T] - \mathbb{E}[X_0]\big), \qquad \Gamma_{\mathcal{S}}^-(X) := \sup_{T \in \mathcal{S}} \big(\mathbb{E}[X_0] - \mathbb{E}[X_T]\big) = \Gamma_{\mathcal{S}}^+(-X).$$
   We say $X$ is an $(\mathcal{S}, \varepsilon)$-practical *supermartingale* if $\Gamma_{\mathcal{S}}^+(X) \le \varepsilon$, and an $(\mathcal{S}, \varepsilon)$-practical *submartingale* if $\Gamma_{\mathcal{S}}^-(X) \le \varepsilon$.
3. **Total Snell oscillation (spread)**:
   $$\mathrm{Osc}_{\mathcal{S}}(X) := \Gamma_{\mathcal{S}}^+(X) + \Gamma_{\mathcal{S}}^-(X) = \sup_{T_1, T_2 \in \mathcal{S}} \big(\mathbb{E}[X_{T_1}] - \mathbb{E}[X_{T_2}]\big).$$

When $\mathcal{S} = \mathcal{T}_n$, we omit the subscript and write $\Gamma(X), \Gamma^+(X), \Gamma^-(X), \mathrm{Osc}(X)$.

**Remark 1.3 (Exact One-Sided / Two-Sided Relations and the Role of $\mathrm{const}_0 \in \mathcal{S}$)**  
For any nonempty $\mathcal{S} \subseteq \mathcal{T}_n$:
- $\Gamma_{\mathcal{S}}(X) = \max\big(\Gamma_{\mathcal{S}}^+(X), \Gamma_{\mathcal{S}}^-(X)\big)$ always holds (since $|a| = \max(a, -a)$ and $\sup$ commutes with binary $\max$).
- If $\mathrm{const}_0 \in \mathcal{S}$, then $\Gamma_{\mathcal{S}}^+(X) \ge 0$ and $\Gamma_{\mathcal{S}}^-(X) \ge 0$, whence
  $$\Gamma_{\mathcal{S}}(X) \le \mathrm{Osc}_{\mathcal{S}}(X) \le 2\,\Gamma_{\mathcal{S}}(X).$$
  If $\mathrm{const}_0 \notin \mathcal{S}$, one of $\Gamma_{\mathcal{S}}^+(X), \Gamma_{\mathcal{S}}^-(X)$ can be negative and $\mathrm{Osc}_{\mathcal{S}}(X)$ can vanish even when $\Gamma_{\mathcal{S}}(X) > 0$ (e.g., $\mathcal{S} = \{\mathrm{const}_n\}$ with $\mathbb{E}[X_n] = \mathbb{E}[X_0] + 1$ has $\Gamma_{\mathcal{S}}^+ = 1$, $\Gamma_{\mathcal{S}}^- = -1$, $\mathrm{Osc}_{\mathcal{S}} = 0$, $\Gamma_{\mathcal{S}} = 1$). Every checklist and stopping class in this paper either explicitly contains $\mathrm{const}_0$ or tracks $c_0 = \mathbb{E}[X_0 - X_0] = 0$ directly.

### 1.3 Randomized Stopping Times and Layer-Cake Equivalence

A **randomized $(\mathcal{F}_t)$-stopping time** is represented by an $(\mathcal{F}_t)$-adapted survival/continuation process $C = (C_t)_{t=0}^{n-1}$ satisfying $1 \ge C_0 \ge C_1 \ge \dots \ge C_{n-1} \ge 0$ a.s., with value $\mathbb{E}[X_C - X_0] := \sum_{t=0}^{n-1} \mathbb{E}[C_t \Delta_t]$ (realized via $T = \inf\{t < n : U > C_t\} \wedge n$ for $U \sim \mathrm{Unif}[0,1]$ independent of $\mathcal{F}_n$). Denote the set of randomized $(\mathcal{F}_t)$-stopping times by $\mathcal{T}_n^{\mathrm{rand}}(\mathcal{F})$.

**Proposition 1.4 (Layer-Cake Equivalence of Randomized and Deterministic Stopping Times)** `[Lean 4]`  
For any adapted integrable process $X$ and any $C \in \mathcal{T}_n^{\mathrm{rand}}(\mathcal{F})$:
$$\sum_{t=0}^{n-1} \mathbb{E}[C_t \Delta_t] = \int_0^1 \mathbb{E}[X_{T_u} - X_0]\,du,$$
where for each $u \in (0, 1]$, $T_u := \inf\{t \in \{0, \dots, n-1\} : C_t < u\} \wedge n \in \mathcal{T}_n(\mathcal{F})$ is a deterministic stopping time. Consequently, for any sub-filtration $\mathcal{G} = (\mathcal{G}_t)_{t=0}^n$ of $\mathcal{F}$,
$$\Gamma_{\mathcal{T}_n^{\mathrm{rand}}(\mathcal{G})}^+(X) = \Gamma_{\mathcal{T}_n(\mathcal{G})}^+(X), \qquad \Gamma_{\mathcal{T}_n^{\mathrm{rand}}(\mathcal{G})}^-(X) = \Gamma_{\mathcal{T}_n(\mathcal{G})}^-(X), \qquad \Gamma_{\mathcal{T}_n^{\mathrm{rand}}(\mathcal{G})}(X) = \Gamma_{\mathcal{T}_n(\mathcal{G})}(X).$$

*Proof.* Fix $u \in (0, 1]$ and $t \in \{0, \dots, n-1\}$. Everywhere on $\Omega$, $T_u(\omega) > t \iff \min_{0 \le s \le t} C_s(\omega) \ge u$, so $\{T_u > t\} = \{\min_{0 \le s \le t} C_s \ge u\} \in \mathcal{G}_t$ (hence $T_u \in \mathcal{T}_n(\mathcal{G})$). Because $1 \ge C_0 \ge C_1 \ge \dots \ge C_{n-1} \ge 0$ a.s., we have $\min_{0 \le s \le t} C_s = C_t$ a.s., whence $\{T_u > t\} = \{C_t \ge u\}$ a.s. and $\int_0^1 \mathbf{1}_{\{T_u > t\}}\,du = \int_0^1 \mathbf{1}_{\{u \le \min_{0 \le s \le t} C_s\}}\,du = \min_{0 \le s \le t} C_s = C_t$ a.s. Since $\sum_{t=0}^{n-1} \mathbb{E}[|\Delta_t|] < \infty$, Fubini's theorem and Theorem 1.1 yield
$$\int_0^1 \mathbb{E}[X_{T_u} - X_0]\,du = \sum_{t=0}^{n-1} \mathbb{E}\left[\Delta_t \int_0^1 \mathbf{1}_{\{T_u > t\}}\,du\right] = \sum_{t=0}^{n-1} \mathbb{E}[C_t \Delta_t].$$
Taking suprema over $C$ (and noting $\mathcal{T}_n(\mathcal{G}) \subseteq \mathcal{T}_n^{\mathrm{rand}}(\mathcal{G})$) gives all three equalities. $\square$

*(Remark: For any arbitrary finite or non-filtration class $\mathcal{S} \subseteq \mathcal{T}_n$, taking convex mixtures of stopping times in $\mathcal{S}$ also preserves $\Gamma^+, \Gamma^-, \Gamma$ by linearity of $T \mapsto \mathbb{E}[X_T - X_0]$.)*

### 1.4 Stopping-Time Unpredictability vs. $\mathcal{H}$-Multicalibrated Increment Unpredictability

Let $\mathcal{H} = (\mathcal{H}_t)_{t=0}^{n-1}$ be a sequence of families of $\mathcal{F}_t$-measurable test functions $h : \Omega \to [0, 1]$ (in the Boolean case $\mathcal{C} = (\mathcal{C}_t)_{t=0}^{n-1}$ with $\mathcal{C}_t \subseteq \mathcal{F}_t$, we identify $A \in \mathcal{C}_t$ with $\mathbf{1}_A$). Define the **$\mathcal{H}$-increment unpredictability** (or **$\mathcal{H}$-multicalibrated drift**):
$$\mathrm{Drift}_{\mathcal{H}}(X) := \sup_{0 \le t < n} \sup_{h \in \mathcal{H}_t} \big|\mathbb{E}[h \cdot \Delta_t]\big|, \qquad \mathrm{Drift}_{\mathcal{H}}^{\mathrm{sum}}(X) := \sum_{t=0}^{n-1} \sup_{h \in \mathcal{H}_t} \big|\mathbb{E}[h \cdot \Delta_t]\big|.$$

Compare $\mathrm{Drift}_{\mathcal{H}}$ with $\Gamma_{\mathcal{S}}(X)$ via Theorem 1.1:
1. **Monotonicity constraint**: A stopping time $T$ induces continuation indicators $c_t = \mathbf{1}_{\{T > t\}}$ constrained to the **monotone cone**
   $$1 \ge c_0 \ge c_1 \ge \dots \ge c_{n-1} \ge 0.$$
   Increment unpredictability $\mathrm{Drift}_{\mathcal{H}}$ allows testing an arbitrary event $h \in \mathcal{H}_t$ at step $t$ independently of earlier steps, whereas a stopping time that stops on an event at step $s < t$ cannot re-enter at step $t$.
2. **Two distinct stopping-time classes induced by $\mathcal{C} = (\mathcal{C}_t)_{t=0}^{n-1}$**:
   - **Continuation-measurable class** (and its $\Lambda$-$\ell_1$-hull):
     $$\mathcal{T}_{\mathrm{cont}}(\mathcal{C}) := \big\{T \in \mathcal{T}_n : \{T > t\} \in \mathcal{C}_t \text{ for all } 0 \le t < n\big\}.$$
     (When $\mathcal{P}_t$ is a partition, we write $\mathcal{T}_{\mathrm{cont}}(\sigma(\mathcal{P}))$ for stopping times with $\{T > t\} \in \sigma(\mathcal{P}_t)$ for all $t$. For a function family $\mathcal{H} = (\mathcal{H}_t)_{t=0}^{n-1}$ and $\Lambda \ge 1$, we write $\mathcal{T}_{\mathrm{cont}}(\mathcal{H}, \Lambda)$ for the class of all $T \in \mathcal{T}_n$ such that for each $t$, $\mathbf{1}_{\{T > t\}} = \sum_{h \in \mathcal{H}_t} \alpha_{t, h} h$ a.s. for some finitely supported scalars with $\sum_{h} |\alpha_{t, h}| \le \Lambda$.)
   - **Hitting-time (exit-rule) class**:
     $$\mathcal{T}_{\mathrm{hit}}(\mathcal{C}) := \Big\{T = \inf\{t < n : \omega \in E_t\} \wedge n \;:\; E_t \in \mathcal{C}_t \text{ for all } 0 \le t < n\Big\}.$$
     For $T \in \mathcal{T}_{\mathrm{hit}}(\mathcal{C})$, the continuation event is $\{T > t\} = \bigcap_{s=0}^{t} E_s^c$, which lies in the **intersection closure** $\bigcap_{s=0}^t \mathcal{C}_s^c$, NOT generally in $\mathcal{C}_t$!
   - **When do they coincide?** Whenever $\mathcal{C}_t$ is a **filtration** ($\sigma$-algebras with $\mathcal{C}_0 \subseteq \mathcal{C}_1 \subseteq \dots \subseteq \mathcal{C}_{n-1}$, e.g. generated by a refining partition hierarchy), $\bigcap_{s=0}^t E_s^c \in \mathcal{C}_t$ automatically, so $\mathcal{T}_{\mathrm{hit}}(\mathcal{C}) = \mathcal{T}_{\mathrm{cont}}(\mathcal{C})$. When $\mathcal{C}_t = \sigma(X_t)$ is NOT nested (and $X$ is non-Markov), $\mathcal{T}_{\mathrm{hit}}(\mathcal{C})$ can strictly exceed what $\mathrm{Drift}_{\mathcal{C}}(X)$ controls (Example 2.4 below).

### 1.5 Computational and Oracle-Efficient MPP Models

To formalize "failure means it is practical (efficiently computable) to find a stopping time $T$ with $\mathbb{E}[X_T] \neq \mathbb{E}[X_0]$", we work in two standard computational models:

**Definition 1.5 (Computational MPP Models)**  
Let $\mathcal{S} \subseteq \mathcal{T}_n$ be a structured stopping class and $X_t \in [a, b]$ ($R = b - a$).
1. **Explicit Finite-State / Markov Model**: The process is specified explicitly by finite state spaces $(\mathcal{X}_t)_{t=0}^n$ ($|\mathcal{X}_t| \le M$), payoff maps $f_t : \mathcal{X}_t \to [a, b]$, initial law $\pi_0$, and transition kernels $P_t(s' \mid s)$. An algorithm is *efficient* if it runs in $\mathrm{poly}(n, M, 1/\varepsilon)$ time.
2. **Sample-Access and Weak-Learning-Oracle Model**: The process $X$ is accessible only via (i) i.i.d. trajectory draws $(H_0, X_0, \dots, H_n, X_n) \sim \mathbb{P}$ (where $H_t$ encodes the $\mathcal{F}_t$-measurable observable history), and optionally (ii) a **$\mathcal{H}$-Drift Auditing Oracle** $\mathcal{O}_{\mathrm{aud}}(\mathcal{H}, \gamma, \alpha)$ (with approximation factor $\alpha \in (0, 1]$, e.g., $\alpha = 1/2$): given $t \in \{0, \dots, n-1\}$ and $\gamma > 0$ (and a residual $\mathcal{F}_{t+1}$-measurable increment $r_t$), if $\sup_{h \in \mathcal{H}_t} |\mathbb{E}[h \cdot r_t]| > \gamma$, the oracle returns $h^* \in \mathcal{H}_t$ with $|\mathbb{E}[h^* \cdot r_t]| \ge \alpha \gamma$; otherwise it returns `PASS` (certifying $\sup_{h \in \mathcal{H}_t} |\mathbb{E}[h \cdot r_t]| \le \gamma$). An algorithm is *oracle-efficient* if it uses $\mathrm{poly}(n, R, 1/\varepsilon, \ln(1/\delta))$ samples, oracle calls, and runtime.

A class $\mathcal{S}$ satisfies **constructive MPP equivalence** if there is an efficient algorithm that, given $(\varepsilon, \delta)$ and access to $X$, with probability $\ge 1 - \delta$ either certifies that $X$ is $(\mathcal{S}, \varepsilon)$-MPP or outputs an explicit stopping time $T \in \mathcal{S}$ with $|\mathbb{E}[X_T] - \mathbb{E}[X_0]| \ge \varepsilon / \mathrm{poly}(n)$.

---

## 2. Exact Positive Characterization via Polynomial-Size Certifying Checklists

The engine behind all our polynomial-size checklists is a deceptively simple stopping time that isolates a single step $t$ and a single $\mathcal{F}_t$-measurable event $A$.

### 2.1 The One-Step Probe Lemma

**Lemma 2.1 (One-Step Probe Stopping Time and Increment Extraction)** `[Lean 4]`  
For any $t \in \{0, \dots, n-1\}$ and any event $A \in \mathcal{F}_t$, define the **one-step probe** $\tau_{t, A} : \Omega \to \{0, \dots, n\}$ by
$$\tau_{t, A}(\omega) := \begin{cases} t + 1 & \text{if } \omega \in A, \\ t & \text{if } \omega \notin A. \end{cases}$$
Then:
1. $\tau_{t, A} \in \mathcal{T}_n(\mathcal{F})$ is a valid $(\mathcal{F}_t)$-stopping time.
2. Pointwise on $\Omega$, $X_{\tau_{t, A}} - X_t = \mathbf{1}_A (X_{t+1} - X_t)$, and therefore
   $$\mathbb{E}[\mathbf{1}_A \Delta_t] = \mathbb{E}[X_{\tau_{t, A}} - X_0] - \mathbb{E}[X_t - X_0].$$
3. Consequently, for any family $\mathcal{C} = (\mathcal{C}_t)_{t=0}^{n-1}$ with $\mathcal{C}_t \subseteq \mathcal{F}_t$, define the **one-step probe checklist**:
   $$\mathcal{K}(\mathcal{C}) := \{\mathrm{const}_t : 1 \le t \le n\} \cup \{\tau_{t, A} : 0 \le t < n,\; A \in \mathcal{C}_t\},$$
   of cardinality $|\mathcal{K}(\mathcal{C})| \le n + \sum_{t=0}^{n-1} |\mathcal{C}_t|$. If $X$ is $(\mathcal{K}(\mathcal{C}), \varepsilon_0)$-MPP, then:
   $$\sup_{A \in \mathcal{C}_0} \big|\mathbb{E}[\mathbf{1}_A \Delta_0]\big| \le \varepsilon_0, \qquad \sup_{A \in \mathcal{C}_t} \big|\mathbb{E}[\mathbf{1}_A \Delta_t]\big| \le 2\varepsilon_0 \quad (1 \le t \le n-1).$$

*Proof.*
1. For $s < t$, $\{\tau_{t, A} = s\} = \emptyset \in \mathcal{F}_s$; $\{\tau_{t, A} = t\} = A^c \in \mathcal{F}_t$; $\{\tau_{t, A} = t+1\} = A \in \mathcal{F}_t \subseteq \mathcal{F}_{t+1}$; and for $s > t+1$, $\{\tau_{t, A} = s\} = \emptyset \in \mathcal{F}_s$. Thus $\tau_{t, A} \in \mathcal{T}_n(\mathcal{F})$.
2. If $\omega \in A$, then $X_{\tau_{t, A}}(\omega) - X_t(\omega) = X_{t+1}(\omega) - X_t(\omega) = 1 \cdot \Delta_t(\omega)$. If $\omega \notin A$, then $X_{\tau_{t, A}}(\omega) - X_t(\omega) = X_t(\omega) - X_t(\omega) = 0 = 0 \cdot \Delta_t(\omega)$. Taking expectations and subtracting/adding $\mathbb{E}[X_0]$ gives the identity.
3. For $t = 0$, $\mathbb{E}[X_0 - X_0] = 0$, so $|\mathbb{E}[\mathbf{1}_A \Delta_0]| = |\mathbb{E}[X_{\tau_{0, A}} - X_0]| \le \varepsilon_0$. For $1 \le t \le n-1$, the triangle inequality gives $|\mathbb{E}[\mathbf{1}_A \Delta_t]| \le |\mathbb{E}[X_{\tau_{t, A}} - X_0]| + |\mathbb{E}[X_t - X_0]| \le 2\varepsilon_0$. $\square$

### 2.2 Sharp Partition Checklist Theorem (Improving the Naive Bound by ~4×)

Applying Lemma 2.1(3) naively to each atom of a partition $\mathcal{P}_t$ of size $M_t$ yields $|\mathbb{E}[X_T - X_0]| \le 2 \varepsilon_0 \sum_t M_t$. However, the common offset $c_t = \mathbb{E}[X_t - X_0]$ shifts all probes at time $t$ in the *same* direction, and the net drifts telescope across $t$. Exploiting this cancellation tightens the constant by a factor of nearly $4$, down to the exact optimal constant.

**Lemma 2.2 (Sharp Partition-Sum Lemma)** `[Lean 4]`  
Let $\varepsilon_0 \ge 0$, $M \ge 2$, and let $c, c', y_1, \dots, y_M \in [-\varepsilon_0, \varepsilon_0]$. Set $d_j := y_j - c$ for $j = 1, \dots, M$, and suppose $\sum_{j=1}^M d_j = c' - c$. Then
$$\sum_{j=1}^M |d_j| \le M \varepsilon_0,$$
and this bound is tight for every $M \ge 2$. (For $M = 1$, $|d_1| = |c' - c| \le 2\varepsilon_0$, and $|d_1| \le \varepsilon_0$ if $c = 0$.)

*Proof.* Partition $\{1, \dots, M\}$ into $I_+ := \{j : d_j \ge 0\}$ of size $k$ and $I_- := \{j : d_j < 0\}$ of size $m$, so $k + m = M$. Define $P := \sum_{j \in I_+} d_j \ge 0$ and $N := \sum_{j \in I_-} (-d_j) \ge 0$. Then $\sum_{j=1}^M |d_j| = P + N$ and $P - N = c' - c$. Because $y_j \in [-\varepsilon_0, \varepsilon_0]$, we have $d_j \le \varepsilon_0 - c$ for all $j \in I_+$ and $-d_j \le \varepsilon_0 + c$ for all $j \in I_-$, hence
$$P \le k(\varepsilon_0 - c), \qquad N \le m(\varepsilon_0 + c). \tag{1}$$
Because $c' \in [-\varepsilon_0, \varepsilon_0]$, we also have
$$P = N + c' - c \le N + (\varepsilon_0 - c), \qquad N = P + c - c' \le P + (\varepsilon_0 + c). \tag{2}$$
We consider four exhaustive cases:
- **Case 1 ($k = 0$)**: $P = 0$, so by (2), $P + N = N \le \varepsilon_0 + c \le 2\varepsilon_0 \le M\varepsilon_0$ since $M \ge 2$.
- **Case 2 ($m = 0$)**: $N = 0$, so by (2), $P + N = P \le \varepsilon_0 - c \le 2\varepsilon_0 \le M\varepsilon_0$ since $M \ge 2$.
- **Case 3 ($k \ge 1, m \ge 1, (m - k)c \le 0$)**: Adding the two inequalities in (1) gives
  $$P + N \le (k + m)\varepsilon_0 + (m - k)c = M\varepsilon_0 + (m - k)c \le M\varepsilon_0.$$
- **Case 4 ($k \ge 1, m \ge 1, (m - k)c > 0$)**:
  - Subcase 4a ($m > k$ and $c > 0$): Since $k, m$ are integers with $m \ge k + 1$, we have $2k + 1 \le k + m = M$. Also $2k - 1 \ge 1 > 0$. Using (2) then (1):
    $$P + N \le 2P + (\varepsilon_0 + c) \le 2k(\varepsilon_0 - c) + (\varepsilon_0 + c) = (2k + 1)\varepsilon_0 - (2k - 1)c < (2k + 1)\varepsilon_0 \le M\varepsilon_0.$$
  - Subcase 4b ($k > m$ and $c < 0$): Symmetrically, $2m + 1 \le M$, $2m - 1 \ge 1 > 0$, and $-c > 0$. Using (2) then (1):
    $$P + N \le 2N + (\varepsilon_0 - c) \le 2m(\varepsilon_0 + c) + (\varepsilon_0 - c) = (2m + 1)\varepsilon_0 + (2m - 1)c < (2m + 1)\varepsilon_0 \le M\varepsilon_0.$$

Tightness for any $M \ge 2$: set $c = 0$, $y_1 = \dots = y_{\lceil M/2 \rceil} = +\varepsilon_0$, $y_{\lceil M/2 \rceil + 1} = \dots = y_M = -\varepsilon_0$, and $c' = (2\lceil M/2 \rceil - M)\varepsilon_0 \in \{0, \varepsilon_0\}$; then $\sum_{j=1}^M |d_j| = M\varepsilon_0$. $\square$

**Theorem 2.3 (Sharp Partition Checklist Certification Theorem)** `[Lean 4]` `[Python]`  
Let $\mathcal{P} = (\mathcal{P}_t)_{t=0}^{n-1}$ be a sequence of finite $\mathcal{F}_t$-measurable partitions of $\Omega$ with $|\mathcal{P}_t| = M_t \ge 1$. Define
$$\widetilde{M}_t := \begin{cases} 1 & \text{if } t = 0 \text{ and } M_0 = 1, \\ 2 & \text{if } t \ge 1 \text{ and } M_t = 1, \\ M_t & \text{if } M_t \ge 2. \end{cases}$$
Let $\mathcal{K}(\mathcal{P})$ be the one-step probe checklist of Lemma 2.1, of size $|\mathcal{K}(\mathcal{P})| \le n + \sum_{t=0}^{n-1} M_t$. If $X$ is $(\mathcal{K}(\mathcal{P}), \varepsilon_0)$-MPP, then:

1. **(Total Partition Drift)**
   $$\sum_{t=0}^{n-1} \sum_{A \in \mathcal{P}_t} \big|\mathbb{E}[\mathbf{1}_A \Delta_t]\big| \le \left(\sum_{t=0}^{n-1} \widetilde{M}_t\right) \varepsilon_0.$$
2. **(Certification of All Continuation-Measurable Stopping Times)** For every $T \in \mathcal{T}_{\mathrm{cont}}(\sigma(\mathcal{P}))$ (i.e., every $T \in \mathcal{T}_n$ with $\{T > t\} \in \sigma(\mathcal{P}_t)$ for all $0 \le t < n$):
   $$\big|\mathbb{E}[X_T] - \mathbb{E}[X_0]\big| \le \frac{1 + \sum_{t=0}^{n-1} \widetilde{M}_t}{2}\,\varepsilon_0, \qquad \mathrm{Osc}_{\mathcal{T}_{\mathrm{cont}}(\sigma(\mathcal{P}))}(X) \le \left(\sum_{t=0}^{n-1} \widetilde{M}_t\right) \varepsilon_0.$$
   In particular, when $M_t \equiv M \ge 2$ for all $t$, a checklist of size $\le n(M + 1)$ certifies:
   $$\Gamma_{\mathcal{T}_{\mathrm{cont}}(\sigma(\mathcal{P}))}(X) \le \frac{nM + 1}{2}\,\varepsilon_0, \qquad \mathrm{Osc}_{\mathcal{T}_{\mathrm{cont}}(\sigma(\mathcal{P}))}(X) \le nM\,\varepsilon_0.$$
3. **(Corollary — Refining Partition Hierarchy)** If $\mathcal{P}_{t+1}$ refines $\mathcal{P}_t$ for all $0 \le t \le n-2$, then $\mathcal{G}_t := \sigma(\mathcal{P}_t)$ is a sub-filtration of $\mathcal{F}$, and **every** $(\mathcal{G}_t)$-stopping time $T \in \mathcal{T}_n(\mathcal{G})$ (including all hitting times in $\mathcal{T}_{\mathrm{hit}}(\sigma(\mathcal{P}))$, of which there can be super-exponentially many in $n$) satisfies the bounds of part (2).
4. **(Corollary — Finite-State Markov / Sufficient-Statistic Processes)** Suppose there exist $\mathcal{F}_t$-measurable maps $S_t : \Omega \to \mathcal{X}_t$ with $|\mathcal{X}_t| = M_t$ such that $\mathbb{E}[\Delta_t \mid \mathcal{F}_t] = \mathbb{E}[\Delta_t \mid S_t]$ a.s. (e.g., $X$ is a Markov chain with $S_t = X_t$, or a $k$-Markov chain with $S_t = (X_{(t-k+1)_+}, \dots, X_t)$), and $\mathcal{P}_t = \{\{S_t = x\} : x \in \mathcal{X}_t\}$. Then the total predictable $L^1$ drift satisfies
   $$D_1(X) := \sum_{t=0}^{n-1} \mathbb{E}[|\mu_t|] = \sum_{t=0}^{n-1} \sum_{A \in \mathcal{P}_t} \big|\mathbb{E}[\mathbf{1}_A \Delta_t]\big| \le \left(\sum_{t=0}^{n-1} \widetilde{M}_t\right) \varepsilon_0,$$
   and **every** $(\mathcal{F}_t)$-stopping time $T \in \mathcal{T}_n(\mathcal{F})$ — including arbitrary path-dependent stopping times — satisfies
   $$\big|\mathbb{E}[X_T] - \mathbb{E}[X_0]\big| \le \frac{1 + \sum_{t=0}^{n-1} \widetilde{M}_t}{2}\,\varepsilon_0, \qquad \mathrm{Osc}(X) \le \left(\sum_{t=0}^{n-1} \widetilde{M}_t\right) \varepsilon_0.$$
5. **(Exact Tightness)**
   - For every $n \ge 1$ and every even $M = 2k \ge 2$, there exists a bounded refining-partition (and Markov) process passing $\mathcal{K}(\mathcal{P})$ with error $\varepsilon_0$ that achieves $\mathrm{Osc}(X) = n M \varepsilon_0$ (exact equality) and $\Gamma(X) = \frac{nM}{2}\varepsilon_0$ (matching the upper bound to within $\frac{1}{2}\varepsilon_0$).
   - For $n = 1$ and every odd $M = 2k+1 \ge 3$, there exists a process passing $\mathcal{K}(\mathcal{P})$ with error $\varepsilon_0$ that achieves $\Gamma(X) = \frac{M + 1}{2}\varepsilon_0 = \frac{nM + 1}{2}\varepsilon_0$ (exact equality).

*Proof.* For each $t \in \{0, \dots, n\}$, set $c_t := \mathbb{E}[X_t - X_0]$, so $c_0 = 0$ and $|c_t| \le \varepsilon_0$ for all $t$ (since $\mathrm{const}_t \in \mathcal{K}(\mathcal{P})$ for $t \ge 1$). For each $t \in \{0, \dots, n-1\}$ and $A \in \mathcal{P}_t$, set $y_{t, A} := \mathbb{E}[X_{\tau_{t, A}} - X_0] \in [-\varepsilon_0, \varepsilon_0]$ and $d_{t, A} := \mathbb{E}[\mathbf{1}_A \Delta_t]$. By Lemma 2.1(2), $d_{t, A} = y_{t, A} - c_t$, and since $\mathcal{P}_t$ partitions $\Omega$,
$$\sum_{A \in \mathcal{P}_t} d_{t, A} = \mathbb{E}[\Delta_t] = c_{t+1} - c_t.$$
Define $P_t := \sum_{A \in \mathcal{P}_t : d_{t, A} \ge 0} d_{t, A}$ and $N_t := \sum_{A \in \mathcal{P}_t : d_{t, A} < 0} (-d_{t, A})$, so that
$$P_t + N_t = \sum_{A \in \mathcal{P}_t} |d_{t, A}|, \qquad P_t - N_t = \sum_{A \in \mathcal{P}_t} d_{t, A} = c_{t+1} - c_t.$$

1. By Lemma 2.2 applied at each $t \in \{0, \dots, n-1\}$, $P_t + N_t \le \widetilde{M}_t \varepsilon_0$. Summing over $t = 0, \dots, n-1$ gives part (1).
2. Let $T \in \mathcal{T}_{\mathrm{cont}}(\sigma(\mathcal{P}))$. For each $t$, $\{T > t\} = \bigcup_{A \in \mathcal{J}_t} A$ for some subcollection $\mathcal{J}_t \subseteq \mathcal{P}_t$, so
   $$-N_t \le \mathbb{E}[\mathbf{1}_{\{T > t\}} \Delta_t] = \sum_{A \in \mathcal{J}_t} d_{t, A} \le P_t.$$
   Summing over $t = 0, \dots, n-1$ and applying Theorem 1.1 yields
   $$-\sum_{t=0}^{n-1} N_t \le \mathbb{E}[X_T - X_0] \le \sum_{t=0}^{n-1} P_t.$$
   In particular, $\mathrm{Osc}_{\mathcal{T}_{\mathrm{cont}}(\sigma(\mathcal{P}))}(X) \le \sum_{t=0}^{n-1} (P_t + N_t) \le \big(\sum_{t=0}^{n-1} \widetilde{M}_t\big)\varepsilon_0$. Moreover, telescoping $P_t - N_t = c_{t+1} - c_t$ gives
   $$\sum_{t=0}^{n-1} (P_t - N_t) = c_n - c_0 = c_n \in [-\varepsilon_0, \varepsilon_0].$$
   Therefore:
   $$\sum_{t=0}^{n-1} P_t = \frac{1}{2}\sum_{t=0}^{n-1}(P_t + N_t) + \frac{1}{2} c_n \le \frac{1 + \sum_{t=0}^{n-1} \widetilde{M}_t}{2}\,\varepsilon_0,$$
   $$\sum_{t=0}^{n-1} N_t = \frac{1}{2}\sum_{t=0}^{n-1}(P_t + N_t) - \frac{1}{2} c_n \le \frac{1 + \sum_{t=0}^{n-1} \widetilde{M}_t}{2}\,\varepsilon_0,$$
   establishing part (2).
3. If $\mathcal{P}_{t+1}$ refines $\mathcal{P}_t$ for all $t$, then $\mathcal{G}_0 \subseteq \mathcal{G}_1 \subseteq \dots \subseteq \mathcal{G}_{n-1}$, so every $T \in \mathcal{T}_n(\mathcal{G})$ satisfies $\{T > t\} \in \mathcal{G}_t = \sigma(\mathcal{P}_t)$ by definition of a $(\mathcal{G}_t)$-stopping time.
4. Under $\mu_t = \mathbb{E}[\Delta_t \mid S_t]$, $\mu_t$ is constant on each atom $A = \{S_t = x\} \in \mathcal{P}_t$ (with value $\mu_t(x)$). Thus $\mathbb{E}[\mathbf{1}_A |\mu_t|] = \mathbb{P}(A)|\mu_t(x)| = |\mathbb{E}[\mathbf{1}_A \mu_t]| = |\mathbb{E}[\mathbf{1}_A \Delta_t]| = |d_{t, A}|$, proving the identity for $D_1(X)$. Furthermore, for **any** $T \in \mathcal{T}_n(\mathcal{F})$:
   $$\mathbb{E}[\mathbf{1}_{\{T > t\}} \Delta_t] = \mathbb{E}[\mathbf{1}_{\{T > t\}} \mu_t(S_t)] = \sum_{x \in \mathcal{X}_t} \mathbb{P}(T > t, S_t = x)\,\mu_t(x).$$
   Since $0 \le \mathbb{P}(T > t, S_t = x) \le \mathbb{P}(S_t = x)$, each term satisfies $\min(0, d_{t, \{S_t=x\}}) \le \mathbb{P}(T > t, S_t = x)\,\mu_t(x) \le \max(0, d_{t, \{S_t=x\}})$, so $-N_t \le \mathbb{E}[\mathbf{1}_{\{T > t\}} \Delta_t] \le P_t$. Summing over $t$ yields the exact same bounds as part (2) for ALL $T \in \mathcal{T}_n(\mathcal{F})$!
5. **Tightness constructions**:
   - *Even $M = 2k \ge 2$, any $n \ge 1$*: Let $Z \sim \mathrm{Unif}(\{1, \dots, M\})$ be $\mathcal{F}_0$-measurable and choose $\varepsilon_0 \in (0, 1/(nM)]$. Define $X_0 := 0$ and for $t = 0, \dots, n-1$, $X_{t+1} := X_t + M\varepsilon_0$ if $Z \le k$ and $X_{t+1} := X_t - M\varepsilon_0$ if $Z > k$ (so $X_t \in [-1, 1]$). Take $\mathcal{P}_t := \{\{Z = j\} : 1 \le j \le M\}$ (constant/refining, and Markov with $S_t = Z$). Then $\mathbb{E}[X_t - X_0] = 0$ for all $t$, and $\mathbb{E}[X_{\tau_{t, \{Z=j\}}} - X_0] = \pm \frac{1}{M}(M\varepsilon_0) = \pm \varepsilon_0$, so $X$ is $(\mathcal{K}(\mathcal{P}), \varepsilon_0)$-MPP. Yet $T^+ := n\,\mathbf{1}_{\{Z \le k\}}$ achieves $\mathbb{E}[X_{T^+} - X_0] = k \cdot \frac{1}{M} \cdot n M\varepsilon_0 = \frac{nM}{2}\varepsilon_0$, and $T^- := n\,\mathbf{1}_{\{Z > k\}}$ achieves $\mathbb{E}[X_0 - X_{T^-}] = \frac{nM}{2}\varepsilon_0$, giving $\mathrm{Osc}(X) = nM\varepsilon_0$.
   - *Odd $M = 2k+1 \ge 3$, $n = 1$*: Let $Z \sim \mathrm{Unif}(\{1, \dots, M\})$, $X_0 := 0$, $X_1 := +M\varepsilon_0$ if $Z \le k+1$ and $X_1 := -M\varepsilon_0$ if $Z > k+1$. Then $c_1 = \mathbb{E}[X_1] = \frac{(k+1)-k}{M} M\varepsilon_0 = \varepsilon_0$, every one-step probe gives $\pm\varepsilon_0$, and $T^+ := \mathbf{1}_{\{Z \le k+1\}}$ achieves $\mathbb{E}[X_{T^+} - X_0] = (k+1)\varepsilon_0 = \frac{M+1}{2}\varepsilon_0$. $\square$

### 2.3 Crucial Boundary Warning: The Non-Markov Closure Trap

Why does Theorem 2.3 require *either* (a) $\{T > t\} \in \sigma(\mathcal{P}_t)$ (e.g., refining partitions), *or* (b) the Markov property $\mathbb{E}[\Delta_t \mid \mathcal{F}_t] = \mathbb{E}[\Delta_t \mid S_t]$? The following 3-step example proves that without one of these hypotheses, **zero** error on all one-step probes over $\sigma(X_t)$ does NOT certify even space-time Markov hitting times $T = \inf\{t : (t, X_t) \in A\} \wedge n$.

**Example 2.4 (Non-Markov Closure Trap for Space-Time Hitting Times)** `[Python]`  
Let $n = 3$ with canonical filtration $\mathcal{F}_t = \sigma(X_0, \dots, X_t)$, and define $X$ on 4 equiprobable paths (each of probability $1/4$):
- Path 1: $(0, +1, +2, +2)$
- Path 2: $(0, +1, 0, +1)$
- Path 3: $(0, -1, 0, -1)$
- Path 4: $(0, -1, -2, -2)$

1. **Every one-step probe on $\mathcal{P}_t = \sigma(X_t)$ has expectation identically $0$**:
   - $t = 0$: $\mathbb{E}[X_1 - X_0 \mid X_0 = 0] = 0$.
   - $t = 1$: $\mathbb{E}[X_2 - X_1 \mid X_1 = +1] = \frac{1}{2}(+1) + \frac{1}{2}(-1) = 0$; similarly for $X_1 = -1$.
   - $t = 2$: $\mathbb{E}[X_3 - X_2 \mid X_2 = \pm 2] = 0$, and $\mathbb{E}[X_3 - X_2 \mid X_2 = 0] = \frac{1}{2}(+1) + \frac{1}{2}(-1) = 0$.
   Hence $\Gamma_{\mathcal{K}(\sigma(X))}(X) = 0$!
2. **Yet a space-time hitting time of $(t, X_t)$ achieves gap $1/4$**:
   Let $T := \inf\{t : (t, X_t) \in \{(1, -1)\}\} \wedge 3 \in \mathcal{T}_{\mathrm{hit}}(\sigma(X))$ (stop at $t = 1$ if $X_1 = -1$; else stop at $t = 3$). Then $X_T$ takes values $+2, +1, -1, -1$ on Paths 1–4 respectively, so
   $$\mathbb{E}[X_T - X_0] = \frac{2 + 1 - 1 - 1}{4} = \frac{1}{4} > 0.$$
   *Mechanism*: $\{T > 2\} = \{X_1 \neq -1\} = \{X_1 = +1\} \notin \sigma(X_2)$ because $\sigma(X_t)$ is not refining, and $X$ is non-Markov at $(t=2, X_2=0)$ where $\mathbb{E}[\Delta_2 \mid X_1 = +1, X_2 = 0] = +1 \neq 0 = \mathbb{E}[\Delta_2 \mid X_2 = 0]$.

### 2.4 Continuous-State Value-Bin Discretization for Smooth Markov Processes

For continuous-valued processes $X_t \in [0, 1]$ (or $[a, b]$ by rescaling $L$ by $R = b - a$), finite value-bin probes certify *all* stopping times whenever the predictable drift is smooth and approximately Markov.

**Theorem 2.5 (Value-Bin Checklist for Lipschitz Approximately-Markov Processes)**  
Let $X = (X_t)_{t=0}^n$ take values in $[0, 1]$, and suppose there exist $L$-Lipschitz functions $\bar{g}_t : [0, 1] \to \mathbb{R}$ ($|\bar{g}_t(x) - \bar{g}_t(y)| \le L |x - y|$) such that
$$\delta_{\mathrm{M}} := \sum_{t=0}^{n-1} \mathbb{E}\big[|\mu_t - \bar{g}_t(X_t)|\big] < \infty$$
(with $\delta_{\mathrm{M}} = 0$ for an exact Markov process whose drift $\mu_t(x) = \mathbb{E}[\Delta_t \mid X_t = x]$ is $L$-Lipschitz). For any integer $M \ge 2$, partition $[0, 1]$ into $M$ equal bins $B_1 = [0, 1/M], B_j = ((j-1)/M, j/M]$ ($2 \le j \le M$), and let $\mathcal{K}_{\mathrm{bin}}(M) := \mathcal{K}(\mathcal{P})$ for $\mathcal{P}_t = \{\{X_t \in B_j\}\}_{j=1}^M$, of size $n(M+1)$. If $X$ is $(\mathcal{K}_{\mathrm{bin}}(M), \varepsilon_0)$-MPP, then:
$$D_1(X) \le nM\varepsilon_0 + \frac{nL}{2M} + 2\delta_{\mathrm{M}},$$
and for **every** $T \in \mathcal{T}_n(\mathcal{F})$:
$$\big|\mathbb{E}[X_T] - \mathbb{E}[X_0]\big| \le \frac{nM + 1}{2}\,\varepsilon_0 + \frac{nL}{2M} + 2\delta_{\mathrm{M}}.$$
In particular, for an exact $L$-Lipschitz Markov process ($\delta_{\mathrm{M}} = 0$), choosing $M = \max\big(2, \lceil nL / \varepsilon \rceil\big)$ and $\varepsilon_0 = \frac{\varepsilon}{nM + 1}$ yields an explicit checklist $\mathcal{K}_{\mathrm{bin}}(M)$ of size
$$|\mathcal{K}_{\mathrm{bin}}(M)| = n(M + 1) = O\!\left(\frac{n^2 L}{\varepsilon} + n\right)$$
that certifies $X$ is $(\mathcal{T}_n(\mathcal{F}), \varepsilon)$-MPP.

*Proof.* Fix $t \in \{0, \dots, n-1\}$ and bin $B_j$ with $p_{t,j} := \mathbb{P}(X_t \in B_j) > 0$. Define the bin-averaged drift
$$\bar{\mu}_{t,j} := \mathbb{E}[\bar{g}_t(X_t) \mid X_t \in B_j].$$
Because $\mathrm{diam}(B_j) \le 1/M$ and $\bar{g}_t$ is $L$-Lipschitz, the random variable $Z := \bar{g}_t(X_t)$ conditioned on $\{X_t \in B_j\}$ lies in an interval $[\alpha, \beta]$ of length $\beta - \alpha \le L/M$. Letting $m := (\alpha + \beta)/2$, we have $|Z - m| \le L/(2M)$, so
$$\mathbb{E}\big[|\bar{g}_t(X_t) - \bar{\mu}_{t,j}| \;\big|\; X_t \in B_j\big] \le \sqrt{\mathrm{Var}(Z)} \le \sqrt{\mathbb{E}[(Z - m)^2]} \le \frac{L}{2M}.$$
Multiplying by $p_{t,j}$ and summing over $j = 1, \dots, M$ gives
$$\sum_{j=1}^M \mathbb{E}\big[\mathbf{1}_{\{X_t \in B_j\}} |\bar{g}_t(X_t) - \bar{\mu}_{t,j}|\big] \le \frac{L}{2M}. \tag{3}$$
Now set $d_{t,j} := \mathbb{E}[\mathbf{1}_{\{X_t \in B_j\}} \Delta_t] = \mathbb{E}[\mathbf{1}_{\{X_t \in B_j\}} \mu_t]$ and $e_{t,j} := p_{t,j}\bar{\mu}_{t,j} - d_{t,j} = \mathbb{E}[\mathbf{1}_{\{X_t \in B_j\}} (\bar{g}_t(X_t) - \mu_t)]$, so that $\sum_{t=0}^{n-1} \sum_{j=1}^M |e_{t,j}| \le \delta_{\mathrm{M}}$.
- **Bound on $D_1(X)$**:
  $$\mathbb{E}[|\mu_t|] \le \mathbb{E}[|\mu_t - \bar{g}_t(X_t)|] + \sum_{j=1}^M \mathbb{E}\big[\mathbf{1}_{\{X_t \in B_j\}} |\bar{g}_t(X_t) - \bar{\mu}_{t,j}|\big] + \sum_{j=1}^M |p_{t,j}\bar{\mu}_{t,j}|.$$
  Since $|p_{t,j}\bar{\mu}_{t,j}| \le |d_{t,j}| + |e_{t,j}|$, summing over $t = 0, \dots, n-1$ and applying Theorem 2.3(1) and (3) yields $D_1(X) \le nM\varepsilon_0 + \frac{nL}{2M} + 2\delta_{\mathrm{M}}$.
- **Bound on $|\mathbb{E}[X_T - X_0]|$**: For any $T \in \mathcal{T}_n(\mathcal{F})$, write
  $$\mathbb{E}[\mathbf{1}_{\{T > t\}} \mu_t] = \mathbb{E}[\mathbf{1}_{\{T > t\}}(\mu_t - \bar{g}_t(X_t))] + \sum_{j=1}^M \mathbb{E}[\mathbf{1}_{\{T > t\} \cap \{X_t \in B_j\}}(\bar{g}_t(X_t) - \bar{\mu}_{t,j})] + \sum_{j : p_{t,j} > 0} \frac{\mathbb{P}(T > t, X_t \in B_j)}{p_{t,j}} (d_{t,j} + e_{t,j}).$$
  Since $\frac{\mathbb{P}(T > t, X_t \in B_j)}{p_{t,j}} \in [0, 1]$, the $d_{t,j}$ sum lies in $[-N_t, P_t]$ (notation of Theorem 2.3), while the $e_{t,j}$ sum has magnitude $\le \sum_{j=1}^M |e_{t,j}|$. Summing over $t = 0, \dots, n-1$ and applying the telescoping bound of Theorem 2.3(2) plus (3) gives
  $$\big|\mathbb{E}[X_T - X_0]\big| \le \frac{nM + 1}{2}\,\varepsilon_0 + \frac{nL}{2M} + 2\delta_{\mathrm{M}}.$$
  Setting $\delta_{\mathrm{M}} = 0$, $M = \max(2, \lceil nL/\varepsilon \rceil)$, and $\varepsilon_0 = \varepsilon/(nM+1)$ yields $|\mathbb{E}[X_T - X_0]| \le \frac{\varepsilon}{2} + \frac{\varepsilon}{2} = \varepsilon$. $\square$

### 2.5 General $\mathcal{H}$-Span Certification and Distribution-Free Barrier Checklists

Without any partition or Markov structure, one-step probes over a family $\mathcal{C} = (\mathcal{C}_t)_{t=0}^{n-1}$ certify every stopping time whose continuation indicators are well approximated in $L^1$ by $\ell_1$-bounded linear combinations from $\mathcal{C}_t$.

**Theorem 2.6 ($\ell_1$-Span / Multicalibrated Stopping-Time Certification)**  
Let $X$ satisfy $|\Delta_t| \le R$ a.s., and let $\mathcal{C} = (\mathcal{C}_t)_{t=0}^{n-1}$ ($\mathcal{C}_t \subseteq \mathcal{F}_t$) be a family of events. Suppose $X$ is $(\mathcal{K}(\mathcal{C}), \varepsilon_0)$-MPP. Let $T \in \mathcal{T}_n(\mathcal{F})$ be any stopping time such that for each $t \in \{0, \dots, n-1\}$, there exist scalars $(\alpha_{t, A})_{A \in \mathcal{C}_t}$ with $\sum_{A \in \mathcal{C}_t} |\alpha_{t, A}| \le \Lambda_t$ and
$$\mathbb{E}\left[\left|\mathbf{1}_{\{T > t\}} - \sum_{A \in \mathcal{C}_t} \alpha_{t, A} \mathbf{1}_A\right|\right] \le \eta_t.$$
Then:
$$\big|\mathbb{E}[X_T] - \mathbb{E}[X_0]\big| \le \Lambda_0 \varepsilon_0 + 2\varepsilon_0 \sum_{t=1}^{n-1} \Lambda_t + R \sum_{t=0}^{n-1} \eta_t.$$

*Proof.* By Theorem 1.1, triangle inequality, and Lemma 2.1(3):
$$\begin{aligned}
\big|\mathbb{E}[X_T - X_0]\big| &\le \sum_{t=0}^{n-1} \left|\mathbb{E}\left[\left(\mathbf{1}_{\{T > t\}} - \sum_{A \in \mathcal{C}_t} \alpha_{t, A}\mathbf{1}_A\right)\Delta_t\right]\right| + \sum_{t=0}^{n-1} \sum_{A \in \mathcal{C}_t} |\alpha_{t, A}|\,\big|\mathbb{E}[\mathbf{1}_A \Delta_t]\big| \\
&\le \sum_{t=0}^{n-1} R \eta_t + \Lambda_0 \varepsilon_0 + \sum_{t=1}^{n-1} \Lambda_t (2\varepsilon_0). \quad \square
\end{aligned}$$

**Corollary 2.7 (Polynomial-Size Checklist for All Two-Sided Barrier Hitting Times — Non-Markov, Distribution-Free)**  
Let $X$ be **any** adapted bounded process with $|\Delta_t| \le R$ a.s. (no Markov or continuity assumptions). Consider the uncountable class $\mathcal{S}_{\mathrm{bar}}$ of all two-sided barrier hitting times:
$$T_{a, b} := \inf\{t \in \{0, \dots, n-1\} : X_t < a \text{ or } X_t > b\} \wedge n, \qquad a, b \in \mathbb{R},$$
(and similarly with strict/non-strict inequalities). Let $m_t := \min_{0 \le s \le t} X_s$ and $M_t := \max_{0 \le s \le t} X_s$. For any integer $M \ge 2$, let $q_{t, i}^{-} := \inf\{y : \mathbb{P}(m_t \le y) \ge i/M\}$ and $q_{t, i}^{+} := \inf\{y : \mathbb{P}(M_t \le y) \ge i/M\}$ ($1 \le i \le M-1$) be the $1/M$-quantiles of $m_t$ and $M_t$, and form the rectangle family
$$\mathcal{C}_t^{\mathrm{bar}}(M) := \big\{E_1 \cap E_2 : E_1 \in \mathcal{Q}_{m_t},\; E_2 \in \mathcal{Q}'_{M_t}\big\},$$
where $\mathcal{Q}_{m_t} := \{\emptyset, \Omega\} \cup \{\{m_t \ge q_{t,i}^-\}, \{m_t > q_{t,i}^-\}\}_{i=1}^{M-1}$ and $\mathcal{Q}'_{M_t} := \{\emptyset, \Omega\} \cup \{\{M_t \le q_{t,i}^+\}, \{M_t < q_{t,i}^+\}\}_{i=1}^{M-1}$. Then $|\mathcal{K}(\mathcal{C}^{\mathrm{bar}}(M))| \le n(4M^2 + 1)$, and if $X$ is $(\mathcal{K}(\mathcal{C}^{\mathrm{bar}}(M)), \varepsilon_0)$-MPP, then
$$\sup_{T \in \mathcal{S}_{\mathrm{bar}}} \big|\mathbb{E}[X_T] - \mathbb{E}[X_0]\big| \le (2n - 1)\varepsilon_0 + \frac{2nR}{M}.$$
Setting $M = \max(2, \lceil 4nR/\varepsilon \rceil)$ and $\varepsilon_0 = \frac{\varepsilon}{2(2n - 1)}$ certifies **all** uncountably many two-sided barrier hitting times to within $\varepsilon$ using an instance-quantile checklist of size $O(n^3 R^2 / \varepsilon^2)$ (whose quantiles are estimable from $O(M^2 \ln(n/\delta))$ trajectories by the DKW inequality).

*Proof.* For any real random variable $Y$ with CDF $F_Y(y) = \mathbb{P}(Y \le y)$ and quantiles $q_0 = -\infty$, $q_i = \inf\{y : F_Y(y) \ge i/M\}$ ($1 \le i \le M-1$), $q_M = +\infty$: whenever $q_i < q_{i+1}$, right-continuity gives $F_Y(q_i) \ge i/M$ and $F_Y(q_{i+1}^-) = \mathbb{P}(Y < q_{i+1}) \le (i+1)/M$, so $\mathbb{P}(q_i < Y < q_{i+1}) \le 1/M$ (which holds trivially when $q_i = q_{i+1}$). Thus for any $a \in \mathbb{R}$, either $a = q_i$ (so $\{Y \ge a\} \in \mathcal{Q}_Y$ exactly) or $q_i < a < q_{i+1}$ (so $\{Y > q_i\} \in \mathcal{Q}_Y$ satisfies $\{Y > q_i\} \triangle \{Y \ge a\} = \{q_i < Y < a\}$ with probability $\le 1/M$). The symmetric argument holds for $\{Y \le b\}$ using $\mathcal{Q}'_Y$, and similarly for strict inequalities. Since $\{T_{a, b} > t\} = \{m_t \ge a\} \cap \{M_t \le b\}$, choosing $A_1 \in \mathcal{Q}_{m_t}$ and $A_2 \in \mathcal{Q}'_{M_t}$ yields $A_1 \cap A_2 \in \mathcal{C}_t^{\mathrm{bar}}(M)$ with
$$\mathbb{P}\big(\{T_{a, b} > t\} \triangle (A_1 \cap A_2)\big) \le \mathbb{P}(\{m_t \ge a\} \triangle A_1) + \mathbb{P}(\{M_t \le b\} \triangle A_2) \le \frac{2}{M}.$$
Applying Theorem 2.6 with $\Lambda_t = 1$ and $\eta_t = 2/M$ completes the proof. $\square$

*(Remark: Notice why Corollary 2.7 avoids the non-Markov closure trap of Example 2.4: the continuation event $\{T_{a,b} > t\} = \{m_t \ge a, M_t \le b\}$ is a 2-dimensional function of the running extrema $(m_t, M_t)$, NOT just $X_t$, so $\mathcal{C}_t^{\mathrm{bar}}(M)$ directly contains an $L^1$-approximant of $\{T_{a,b} > t\}$ itself!)*

---

## 3. Constructive Algorithmic Equivalence & Exact Snell-Gap / Martingale-Distance Duality

We now establish both halves of Aldous's program: (i) explicit polynomial-time algorithms proving "failure $\iff$ practical to find an exploiting stopping time $T$", and (ii) sharp quantitative duality between stopping-time gaps, predictable $L^1$ drift, and distance to the set of true martingales.

### 3.1 Exact and Sample-Efficient Fitted Snell Envelope Dynamic Programming

Consider a finite-state Markov process $(S_t)_{t=0}^n$ on state spaces $\mathcal{X}_t$ ($|\mathcal{X}_t| \le M$) with payoffs $X_t = f_t(S_t) \in [a, b]$ ($R = b - a$). *(The exact same algorithm and bounds apply verbatim to any refining partition filtration $(\mathcal{P}_t)$ with $|\mathcal{P}_t| \le M$ whenever $X_t$ is $\sigma(\mathcal{P}_t)$-measurable, i.e., $X_t = f_t(S_t)$, treating atoms as states.)*

**Algorithm 1 (Sample-Split Fitted Two-Sided Snell DP)**  
Input: $N = 2 n m + m_{\mathrm{val}}$ i.i.d. trajectories $(S_0^{(i)}, X_0^{(i)}, \dots, S_n^{(i)}, X_n^{(i)})_{i=1}^N$.
1. Partition the trajectories into $2n + 1$ **disjoint** batches: $\mathcal{D}_0^+, \dots, \mathcal{D}_{n-1}^+$ (size $m$ each), $\mathcal{D}_0^-, \dots, \mathcal{D}_{n-1}^-$ (size $m$ each), and $\mathcal{D}_{\mathrm{val}}$ (size $m_{\mathrm{val}}$).
2. **Upper Snell DP** (for $X$): Initialize $\hat{U}_n(s) := f_n(s)$ for all $s \in \mathcal{X}_n$. For $t = n-1, n-2, \dots, 0$, using ONLY batch $\mathcal{D}_t^+$: for each $s \in \mathcal{X}_t$, let $N_t^+(s) := \sum_{i \in \mathcal{D}_t^+} \mathbf{1}_{\{S_t^{(i)} = s\}}$ and set
   $$\hat{Q}_t^+(s) := \begin{cases} \frac{1}{N_t^+(s)} \sum_{i \in \mathcal{D}_t^+} \mathbf{1}_{\{S_t^{(i)} = s\}} \hat{U}_{t+1}(S_{t+1}^{(i)}) & \text{if } N_t^+(s) > 0, \\ f_t(s) & \text{if } N_t^+(s) = 0, \end{cases} \qquad \hat{U}_t(s) := \max\big(f_t(s), \hat{Q}_t^+(s)\big).$$
   Define the greedy stopping time $\hat{T}^+ := \inf\{t < n : f_t(S_t) \ge \hat{Q}_t^+(S_t)\} \wedge n$.
3. **Lower Snell DP** (for $-X$): Run Step 2 on $-X$ using batches $\mathcal{D}_0^-, \dots, \mathcal{D}_{n-1}^-$ to obtain $\hat{T}^-$.
4. **Validation selection**: Using $\mathcal{D}_{\mathrm{val}}$, compute $\hat{v}^+ := \frac{1}{m_{\mathrm{val}}} \sum_{i \in \mathcal{D}_{\mathrm{val}}} (X_{\hat{T}^+}^{(i)} - X_0^{(i)})$ and $\hat{v}^- := \frac{1}{m_{\mathrm{val}}} \sum_{i \in \mathcal{D}_{\mathrm{val}}} (X_0^{(i)} - X_{\hat{T}^-}^{(i)})$. Output $\hat{T}^* := \hat{T}^+$ if $\hat{v}^+ \ge \hat{v}^-$ and $\hat{T}^* := \hat{T}^-$ otherwise.

**Theorem 3.1 (Exact & Sample-Efficient Snell DP Guarantees)** `[Python]`  
Let $(S_t, X_t)_{t=0}^n$ be a Markov process with $|\mathcal{X}_t| \le M$ and $X_t = f_t(S_t) \in [a, b]$ ($R = b - a$).
1. **(Explicit Model)** Given transition kernels $(P_t)$ and initial law $\pi_0$, exact backward induction $U_t(s) = \max(f_t(s), \sum_{s'} P_t(s' \mid s) U_{t+1}(s'))$ (and analogously $L_t$) runs in $O(n M^2)$ time and outputs $T^* \in \mathcal{T}_n$ achieving $|\mathbb{E}[X_{T^*} - X_0]| = \Gamma(X)$ exactly.
2. **(Black-Box Sample Access)** For any $\varepsilon \in (0, R]$ and $\delta \in (0, 1)$, run Algorithm 1 with
   $$m := \left\lceil \frac{64\, n^2 M R^2 \ln(12 n M / \delta)}{\varepsilon^2} \right\rceil, \qquad m_{\mathrm{val}} := \left\lceil \frac{32 R^2 \ln(12 / \delta)}{\varepsilon^2} \right\rceil$$
   (total trajectories $N = 2nm + m_{\mathrm{val}} = O\!\left(\frac{n^3 M R^2 \ln(nM/\delta)}{\varepsilon^2}\right)$, runtime $O(n N)$). Then with probability at least $1 - \delta$, the output stopping time $\hat{T}^*$ satisfies
   $$\big|\mathbb{E}[X_{\hat{T}^*}] - \mathbb{E}[X_0]\big| \ge \Gamma(X) - \varepsilon,$$
   and moreover $\Gamma(X) - \frac{3}{4}\varepsilon \le \max(\hat{v}^+, \hat{v}^-) \le \Gamma(X) + \frac{1}{4}\varepsilon$. (For $\varepsilon > R$, $\Gamma(X) \le R < \varepsilon$ holds trivially and $\mathrm{const}_0$ already achieves the bound.)

*Proof.* Part (1) is standard discrete Snell-envelope optimality ($U_t(S_t) = \operatorname*{ess\,sup}_{T \in \mathcal{T}_{t,n}} \mathbb{E}[X_T \mid \mathcal{F}_t]$, achieved by $T^+ = \inf\{t : U_t(S_t) = f_t(S_t)\}$, and symmetrically for $L_t$).

For part (2), we analyze the upper DP with failure budget $\delta_1 := \delta/3$; by symmetry the lower DP obeys the same bound with probability $\ge 1 - \delta/3$.

**Step A (Per-step weighted Bellman error without data leakage).** Fix $t \in \{0, \dots, n-1\}$. Because $\mathcal{D}_t^+$ is disjoint from $\mathcal{D}_{t+1}^+, \dots, \mathcal{D}_{n-1}^+$, the function $\hat{U}_{t+1} : \mathcal{X}_{t+1} \to [a, b]$ is **independent** of $\mathcal{D}_t^+$. Condition on $\mathcal{D}_{t+1}^+, \dots, \mathcal{D}_{n-1}^+$ so $\hat{U}_{t+1}$ is deterministic, and let $Q_t^*(s) := \mathbb{E}[\hat{U}_{t+1}(S_{t+1}) \mid S_t = s]$ and $p_t(s) := \mathbb{P}(S_t = s)$. Define the weighted Bellman error
$$\epsilon_t := \mathbb{E}\big[\big|\hat{Q}_t^+(S_t) - Q_t^*(S_t)\big|\big] = \sum_{s \in \mathcal{X}_t} p_t(s)\,\big|\hat{Q}_t^+(s) - Q_t^*(s)\big|.$$
Fix $s \in \mathcal{X}_t$ with $p := p_t(s) > 0$, and let $L_0 := \ln(4 n M / \delta_1) = \ln(12 n M / \delta)$.
- If $p < \frac{8 L_0}{m}$: since $\hat{Q}_t^+(s), Q_t^*(s) \in [a, b]$, trivially $p |\hat{Q}_t^+(s) - Q_t^*(s)| \le p R < \frac{8 R L_0}{m}$.
- If $p \ge \frac{8 L_0}{m}$: since $N_t^+(s) \sim \mathrm{Bin}(m, p)$, the multiplicative Chernoff bound gives
  $$\mathbb{P}\!\left(N_t^+(s) < \frac{1}{2} m p\right) \le \exp\!\left(-\frac{m p}{8}\right) \le \exp(-L_0) = \frac{\delta_1}{4 n M} \le \frac{\delta_1}{2 n M}.$$
  Conditioned on the indicators $(\mathbf{1}_{\{S_t^{(i)} = s\}})_{i \in \mathcal{D}_t^+}$ with $N_t^+(s) = k \ge 1$, the values $\hat{U}_{t+1}(S_{t+1}^{(i)})$ for $\{i : S_t^{(i)} = s\}$ are i.i.d. draws in $[a, b]$ with mean $Q_t^*(s)$. By Hoeffding's inequality,
  $$\mathbb{P}\!\left(\big|\hat{Q}_t^+(s) - Q_t^*(s)\big| > R\sqrt{\frac{L_0}{2 k}} \;\middle|\; N_t^+(s) = k\right) \le 2\exp(-L_0) = \frac{\delta_1}{2 n M}.$$
  On the intersection of $N_t^+(s) \ge \frac{1}{2} m p$ and the Hoeffding event (failing with prob $\le \frac{\delta_1}{n M}$),
  $$p\big|\hat{Q}_t^+(s) - Q_t^*(s)\big| \le p R \sqrt{\frac{L_0}{m p}} = R \sqrt{\frac{p L_0}{m}}.$$

Taking a union bound over all $s \in \mathcal{X}_t$ ($|\mathcal{X}_t| \le M$) and $t \in \{0, \dots, n-1\}$, with probability $\ge 1 - \delta_1$, simultaneously for every $t$:
$$\epsilon_t \le \sum_{s \in \mathcal{X}_t} R \sqrt{\frac{p_t(s) L_0}{m}} + \sum_{s \in \mathcal{X}_t} \frac{8 R L_0}{m} \le R \sqrt{\frac{M L_0}{m}} + \frac{8 M R L_0}{m},$$
where we used Cauchy–Schwarz: $\sum_{s \in \mathcal{X}_t} \sqrt{p_t(s)} \le \sqrt{M \sum_s p_t(s)} = \sqrt{M}$.

**Step B (Snell performance-difference bound without distribution shift).** Let $U_t$ be the true upper Snell envelope. Define the policy value functions $V_t : \mathcal{X}_t \to [a, b]$ of the greedy policy $\hat{T}^+$ directly by backward induction (avoiding conditioning on zero-probability events):
$$V_n(s) := f_n(s), \qquad V_t(s) := \begin{cases} f_t(s) & \text{if } f_t(s) \ge \hat{Q}_t^+(s), \\ \mathbb{E}[V_{t+1}(S_{t+1}) \mid S_t = s] & \text{if } f_t(s) < \hat{Q}_t^+(s). \end{cases}$$
By backward induction using the Markov property, $\mathbb{E}[X_{\hat{T}^+} \mathbf{1}_{\{\hat{T}^+ \ge t\}} \mid \mathcal{F}_t] = V_t(S_t)\mathbf{1}_{\{\hat{T}^+ \ge t\}}$ a.s. for all $t$, and at $t = 0$ (where $\{\hat{T}^+ \ge 0\} = \Omega$) this yields $\mathbb{E}[V_0(S_0)] = \mathbb{E}[X_{\hat{T}^+}]$.
1. *Value-function error*: Since $|\max(a, b) - \max(a, c)| \le |b - c|$, for every $s \in \mathcal{X}_t$,
   $$|U_t(s) - \hat{U}_t(s)| \le \big|\mathbb{E}[U_{t+1}(S_{t+1}) - \hat{U}_{t+1}(S_{t+1}) \mid S_t = s]\big| + \big|Q_t^*(s) - \hat{Q}_t^+(s)\big|.$$
   Taking expectation over $S_t$ and applying Jensen's inequality gives $\mathbb{E}[|U_t(S_t) - \hat{U}_t(S_t)|] \le \mathbb{E}[|U_{t+1}(S_{t+1}) - \hat{U}_{t+1}(S_{t+1})|] + \epsilon_t$. By backward induction,
   $$\mathbb{E}\big[|U_0(S_0) - \hat{U}_0(S_0)|\big] \le \sum_{t=0}^{n-1} \epsilon_t.$$
2. *Policy-evaluation error*: Set $e_t(s) := |\hat{U}_t(s) - V_t(s)|$. If $\hat{T}^+$ stops at $(t, s)$ (i.e., $f_t(s) \ge \hat{Q}_t^+(s)$), then $\hat{U}_t(s) = f_t(s) = V_t(s)$, so $e_t(s) = 0$. If $\hat{T}^+$ continues at $(t, s)$, then $\hat{U}_t(s) = \hat{Q}_t^+(s)$ and $V_t(s) = \mathbb{E}[V_{t+1}(S_{t+1}) \mid S_t = s]$, so
   $$e_t(s) = \big|\hat{Q}_t^+(s) - \mathbb{E}[V_{t+1}(S_{t+1}) \mid S_t = s]\big| \le \big|\hat{Q}_t^+(s) - Q_t^*(s)\big| + \mathbb{E}[e_{t+1}(S_{t+1}) \mid S_t = s].$$
   Since both terms on the RHS are nonnegative, this inequality holds for *all* $s \in \mathcal{X}_t$. Taking unconditional expectation over $S_t$ yields $\mathbb{E}[e_t(S_t)] \le \epsilon_t + \mathbb{E}[e_{t+1}(S_{t+1})]$ (with no distribution-shift factor!). By backward induction, $\mathbb{E}[|\hat{U}_0(S_0) - V_0(S_0)|] \le \sum_{t=0}^{n-1} \epsilon_t$.

Combining (1) and (2):
$$0 \le \Gamma^+(X) - \mathbb{E}[X_{\hat{T}^+} - X_0] = \mathbb{E}[U_0(S_0) - V_0(S_0)] \le 2\sum_{t=0}^{n-1} \epsilon_t \le 2nR\sqrt{\frac{M L_0}{m}} + \frac{16 n M R L_0}{m}.$$
For our choice $m \ge \frac{64 n^2 M R^2 L_0}{\varepsilon^2}$:
- The first term is $\le 2 n R \cdot \frac{\varepsilon}{8 n R} = \frac{\varepsilon}{4}$.
- Since $\varepsilon \le R$, we have $\frac{16 n M R L_0}{m} \le \frac{16 n M R L_0 \cdot \varepsilon^2}{64 n^2 M R^2 L_0} = \frac{\varepsilon^2}{4 n R} \le \frac{\varepsilon}{4}$.
Hence $\mathbb{E}[X_{\hat{T}^+} - X_0] \ge \Gamma^+(X) - \frac{\varepsilon}{2}$ (and symmetrically $\mathbb{E}[X_0 - X_{\hat{T}^-}] \ge \Gamma^-(X) - \frac{\varepsilon}{2}$ on the lower-DP event).

**Step C (Validation step).** Conditioned on $\hat{T}^+, \hat{T}^-$, the validation batch $\mathcal{D}_{\mathrm{val}}$ is independent, and each variable $X_{\hat{T}^+}^{(i)} - X_0^{(i)} \in [-R, R]$ has range $2R$. By Hoeffding's inequality and a union bound over the two estimates,
$$\mathbb{P}\!\left(\max\Big(|\hat{v}^+ - \mathbb{E}[X_{\hat{T}^+} - X_0]|,\; |\hat{v}^- - \mathbb{E}[X_0 - X_{\hat{T}^-}]|\Big) > \frac{\varepsilon}{4}\right) \le 4\exp\!\left(-\frac{2 m_{\mathrm{val}}(\varepsilon/4)^2}{(2R)^2}\right) = 4\exp\!\left(-\frac{m_{\mathrm{val}}\varepsilon^2}{32 R^2}\right) \le \frac{\delta}{3}.$$
On the joint good event (probability $\ge 1 - \delta$):
- If $\hat{v}^+ \ge \hat{v}^-$, then $\mathbb{E}[X_{\hat{T}^+} - X_0] \ge \hat{v}^+ - \frac{\varepsilon}{4} \ge \max(\hat{v}^+, \hat{v}^-) - \frac{\varepsilon}{4} \ge \max(\mathbb{E}[X_{\hat{T}^+} - X_0], \mathbb{E}[X_0 - X_{\hat{T}^-}]) - \frac{\varepsilon}{2} \ge \Gamma(X) - \varepsilon$.
- Symmetrically if $\hat{v}^- > \hat{v}^+$, then $\mathbb{E}[X_0 - X_{\hat{T}^-}] \ge \Gamma(X) - \varepsilon$.
- Moreover, $\Gamma(X) - \frac{3}{4}\varepsilon \le \max(\hat{v}^+, \hat{v}^-) \le \Gamma(X) + \frac{1}{4}\varepsilon$. $\square$

*(Sample-complexity comparison: Directly testing the $O(nM)$ one-step probe checklist $\mathcal{K}(\mathcal{P})$ to tolerance $\varepsilon_0 = \varepsilon/(nM+1)$ by Hoeffding + union bound requires $O\!\left(\frac{n^2 M^2 R^2 \ln(nM/\delta)}{\varepsilon^2}\right)$ trajectories—saving a factor of $n$ when $n \gg M$, whereas Fitted Snell DP saves a factor of $M$ when $M \gg n$ and achieves the full optimal Snell gap $\Gamma(X) - \varepsilon$ rather than the $O(nM)$ checklist approximation.)*

### 3.2 Oracle-Efficient Equivalence with $\mathcal{H}$-Multicalibration / Weak Learning

When the history space is exponentially large and structured by a rich predicate class $\mathcal{H} = (\mathcal{H}_t)_{t=0}^{n-1}$ (e.g., halfspaces, decision trees, or bounded-depth circuits), stopping-time exploitation is polynomial-time equivalent to auditing $\mathcal{H}$-conditional increment drift.

**Theorem 3.2 (Bidirectional Oracle Equivalence: Stopping Exploitation $\iff$ $\mathcal{H}$-Drift Auditing $\iff$ Weighted ERM)**  
Let $\mathcal{H} = (\mathcal{H}_t)_{t=0}^{n-1}$ be a sequence of families of $\mathcal{F}_t$-measurable Boolean predicates $h : \Omega \to \{0, 1\}$ such that the constant predicates $\mathbf{0}, \mathbf{1} \in \mathcal{H}_t$ for all $t \in \{0, \dots, n-1\}$. Let $\mathcal{T}_{\mathrm{cont}}(\mathcal{H}) := \{T \in \mathcal{T}_n : \mathbf{1}_{\{T > t\}} \in \mathcal{H}_t \text{ for all } 0 \le t < n\}$.

1. **($\mathcal{H}$-Drift Auditing $\implies$ Stopping-Time Exploitation)**  
   Given an $\mathcal{H}$-drift auditing oracle $\mathcal{O}_{\mathrm{aud}}(\mathcal{H}, \gamma, \alpha)$ ($\alpha \in (0, 1]$), call it for each $t = 0, \dots, n-1$ with threshold $\gamma := \varepsilon / n$ on $\Delta_t$.
   - If all $n$ calls return `PASS`, then $X$ is certified to be $(\mathcal{T}_{\mathrm{cont}}(\mathcal{H}), \varepsilon)$-MPP (and in fact $(\mathcal{T}_{\mathrm{cont}}(\mathcal{H}, \Lambda), \Lambda \varepsilon)$-MPP for $\ell_1$-hull norm $\Lambda$).
   - If some call at step $t$ returns $h^* \in \mathcal{H}_t$ with $|\mathbb{E}[h^* \Delta_t]| \ge \alpha \varepsilon / n$, then **both** $T_1 := \tau_{t, \{h^* = 1\}}$ and $T_2 := \mathrm{const}_t$ belong to $\mathcal{T}_{\mathrm{cont}}(\mathcal{H})$, and
     $$\max\Big(\big|\mathbb{E}[X_{T_1} - X_0]\big|,\; \big|\mathbb{E}[X_{T_2} - X_0]\big|\Big) \ge \frac{\alpha \varepsilon}{2n}$$
     (with $|\mathbb{E}[X_{T_1} - X_0]| \ge \alpha \varepsilon / n$ when $t = 0$). Using $O\!\left(\frac{n^2 R^2 \ln(1/\delta)}{\alpha^2 \varepsilon^2}\right)$ fresh trajectories to select between $T_1$ and $T_2$ yields with prob $\ge 1 - \delta$ an explicit $T \in \mathcal{T}_{\mathrm{cont}}(\mathcal{H})$ with $|\mathbb{E}[X_T - X_0]| \ge \frac{\alpha \varepsilon}{4n}$.

2. **(Stopping-Time Exploitation $\implies$ $\mathcal{H}$-Drift Auditing)**  
   Conversely, suppose $\mathcal{O}_{\mathrm{stop}}(\mathcal{T}_{\mathrm{cont}}(\mathcal{H}), \gamma, \alpha)$ is any oracle that, given any adapted process $Y$, returns `PASS` if $\Gamma_{\mathcal{T}_{\mathrm{cont}}(\mathcal{H})}(Y) \le \gamma$, and if $\Gamma_{\mathcal{T}_{\mathrm{cont}}(\mathcal{H})}(Y) > \gamma$ returns $T \in \mathcal{T}_{\mathrm{cont}}(\mathcal{H})$ with $|\mathbb{E}[Y_T - Y_0]| \ge \alpha \gamma$. For any fixed $t \in \{0, \dots, n-1\}$, define the **isolated-step process**
   $$Y^{(t)}_s := \begin{cases} 0 & \text{if } s \le t, \\ X_{t+1} - X_t & \text{if } s \ge t + 1. \end{cases}$$
   Then $Y^{(t)}$ is $(\mathcal{F}_s)$-adapted, satisfies $\Gamma_{\mathcal{T}_{\mathrm{cont}}(\mathcal{H})}(Y^{(t)}) = \sup_{h \in \mathcal{H}_t} |\mathbb{E}[h \Delta_t]|$, and a single call to $\mathcal{O}_{\mathrm{stop}}$ on $Y^{(t)}$ implements $\mathcal{O}_{\mathrm{aud}}(\mathcal{H}_t, \gamma, \alpha)$ with zero loss in $(\gamma, \alpha)$ by returning $h^* := \mathbf{1}_{\{T > t\}} \in \mathcal{H}_t$.

3. **(Exact Reduction of $\mathcal{H}$-Drift Auditing to Weighted Agnostic Binary Classification / ERM)**  
   For any $h : \Omega \to \{0, 1\}$, set $g := 2h - 1 \in \{-1, +1\}$, $W_t := |\Delta_t| \ge 0$, and $Y_t := +1$ if $\Delta_t \ge 0$ else $-1$. Then
   $$\mathbb{E}[h \cdot \Delta_t] = \frac{1}{2}\mathbb{E}[\Delta_t] + \frac{1}{2}\mathbb{E}[W_t]\Big(1 - 2\,\mathbb{P}_{W_t}(g \neq Y_t)\Big),$$
   where $\mathbb{P}_{W_t}(E) := \mathbb{E}[W_t \mathbf{1}_E] / \mathbb{E}[W_t]$ (when $\mathbb{E}[W_t] > 0$). Thus maximizing $+\mathbb{E}[h \Delta_t]$ (resp. $-\mathbb{E}[h \Delta_t]$) over $h \in \mathcal{H}_t$ is **exact** weighted ERM on labels $Y_t$ (resp. $-Y_t$) under $\mathbb{P}_{W_t}$.

*Proof.*
1. If all $n$ calls return `PASS`, then for any $T \in \mathcal{T}_{\mathrm{cont}}(\mathcal{H})$, Theorem 1.1 yields $|\mathbb{E}[X_T - X_0]| \le \sum_{t=0}^{n-1} |\mathbb{E}[\mathbf{1}_{\{T > t\}} \Delta_t]| \le \sum_{t=0}^{n-1} (\varepsilon/n) = \varepsilon$. If call $t$ returns $h^* \in \mathcal{H}_t$ with $|\mathbb{E}[h^* \Delta_t]| \ge \alpha\varepsilon/n$, note that for $T_1 = \tau_{t, \{h^*=1\}}$ we have $\mathbf{1}_{\{T_1 > s\}} = \mathbf{1}$ for $s < t$, $h^*$ for $s = t$, and $\mathbf{0}$ for $s > t$ (all in $\mathcal{H}_s$), and for $T_2 = \mathrm{const}_t$ we have $\mathbf{1}_{\{T_2 > s\}} \in \{\mathbf{0}, \mathbf{1}\} \subseteq \mathcal{H}_s$. By Lemma 2.1(2), $\mathbb{E}[X_{T_1} - X_0] - \mathbb{E}[X_{T_2} - X_0] = \mathbb{E}[h^* \Delta_t]$, so $\max(|\mathbb{E}[X_{T_1} - X_0]|, |\mathbb{E}[X_{T_2} - X_0]|) \ge \frac{1}{2}|\mathbb{E}[h^* \Delta_t]| \ge \frac{\alpha\varepsilon}{2n}$. Evaluating both on $m_{\mathrm{sel}} = \lceil \frac{128 n^2 R^2 \ln(4/\delta)}{\alpha^2 \varepsilon^2} \rceil$ fresh trajectories estimates each to within $\frac{\alpha\varepsilon}{8n}$ w.p. $\ge 1 - \delta$, so picking the larger empirical magnitude loses at most $\frac{\alpha\varepsilon}{4n}$, yielding $|\mathbb{E}[X_T - X_0]| \ge \frac{\alpha\varepsilon}{4n}$.
2. Since $X_{t+1} - X_t$ is $\mathcal{F}_{t+1}$-measurable, $Y^{(t)}$ is $(\mathcal{F}_s)$-adapted, with increments $\Delta_s(Y^{(t)}) = \mathbf{1}_{\{s = t\}} \Delta_t$. By Theorem 1.1, $\mathbb{E}[Y^{(t)}_T - Y^{(t)}_0] = \mathbb{E}[\mathbf{1}_{\{T > t\}} \Delta_t]$ for every $T \in \mathcal{T}_n$. Because $\mathbf{0}, \mathbf{1} \in \mathcal{H}_s$, every $h \in \mathcal{H}_t$ is realized as $\mathbf{1}_{\{\tau_{t, \{h=1\}} > t\}}$ with $\tau_{t, \{h=1\}} \in \mathcal{T}_{\mathrm{cont}}(\mathcal{H})$. Hence $\Gamma_{\mathcal{T}_{\mathrm{cont}}(\mathcal{H})}(Y^{(t)}) = \sup_{h \in \mathcal{H}_t} |\mathbb{E}[h \Delta_t]|$, and any $T$ returned by $\mathcal{O}_{\mathrm{stop}}$ satisfies $|\mathbb{E}[\mathbf{1}_{\{T > t\}} \Delta_t]| = |\mathbb{E}[Y^{(t)}_T - Y^{(t)}_0]| \ge \alpha \gamma$.
3. Since $h = \frac{1 + g}{2}$ and $\Delta_t = W_t Y_t$, we have $h \Delta_t = \frac{1}{2}\Delta_t + \frac{1}{2} W_t g Y_t = \frac{1}{2}\Delta_t + \frac{1}{2} W_t (1 - 2\mathbf{1}_{\{g \neq Y_t\}})$. Taking expectations gives the exact identity. $\square$

### 3.3 Exact Sharp Inequalities: Snell Gap vs. Predictable $L^1$ Drift vs. True Martingale Distance

Recall the total predictable $L^1$ drift (total variation of the Doob compensator $A_t = \sum_{s=0}^{t-1} \mu_s$):
$$D_1(X) := \sum_{t=0}^{n-1} \mathbb{E}\big[|\mu_t|\big] = D_1^+(X) + D_1^-(X), \qquad D_1^\pm(X) := \sum_{t=0}^{n-1} \mathbb{E}\big[\mu_t^\pm\big],$$
and let $\mathcal{T}_{\text{1-step}} := \{\tau_{t, A} : 0 \le t < n,\; A \in \mathcal{F}_t\}$ denote the class of all one-step probe stopping times (note $\mathrm{const}_t = \tau_{t, \emptyset} \in \mathcal{T}_{\text{1-step}}$ for $t < n$, and $\mathrm{const}_n = \tau_{n-1, \Omega} \in \mathcal{T}_{\text{1-step}}$).

**Theorem 3.3 (Exact Sharp Drift-vs-Stopping-Gap Inequalities)** `[Lean 4]` `[Python]`  
For any adapted integrable process $X = (X_t)_{t=0}^n$ on $(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t=0}^n, \mathbb{P})$:

1. **(General $\mathcal{F}_0$ — Sharp Chain)**
   $$\Gamma(X) \le \mathrm{Osc}(X) \le D_1(X) \le n\,\mathrm{Osc}_{\mathcal{T}_{\text{1-step}}}(X) \le n\,\mathrm{Osc}(X) \le 2n\,\Gamma(X),$$
   and moreover $D_1(X) \le 2n\,\Gamma_{\mathcal{T}_{\text{1-step}}}(X)$. Every factor ($1, 1, n, 2n$) is **exactly tight** for every $n \ge 1$.
2. **(Trivial $\mathcal{F}_0 = \{\emptyset, \Omega\}$ — Sharp $(2n-1)$ Tightening)**  
   If $\mathcal{F}_0$ is trivial (so $\mu_0$ is a.s. constant), then
   $$D_1(X) \le \Gamma_{\mathcal{T}_{\text{1-step}}}(X) + (n - 1)\,\mathrm{Osc}_{\mathcal{T}_{\text{1-step}}}(X) \le (2n - 1)\,\Gamma_{\mathcal{T}_{\text{1-step}}}(X) \le (2n - 1)\,\Gamma(X),$$
   and $D_1(X) = (2n - 1)\,\Gamma(X)$ is **exactly tight** for every $n \ge 1$.
3. **(Exact Reduction from Arbitrary Stopping Times to One-Step Probes)**  
   $$\Gamma_{\mathcal{T}_{\text{1-step}}}(X) \le \Gamma(X) \le \max\!\big(D_1^+(X), D_1^-(X)\big) \le n\,\Gamma_{\mathcal{T}_{\text{1-step}}}(X),$$
   and $\Gamma(X) = n\,\Gamma_{\mathcal{T}_{\text{1-step}}}(X)$ is **exactly tight** for every $n \ge 1$.

*Proof.*
- **Lower bounds ($\Gamma \le \mathrm{Osc} \le D_1$)**: Since $\mathrm{const}_0 \in \mathcal{T}_n$, $\Gamma^+(X), \Gamma^-(X) \ge 0$, so $\Gamma(X) = \max(\Gamma^+(X), \Gamma^-(X)) \le \Gamma^+(X) + \Gamma^-(X) = \mathrm{Osc}(X)$. By Theorem 1.1, for any $T \in \mathcal{T}_n$,
  $$\mathbb{E}[X_T - X_0] = \sum_{t=0}^{n-1} \mathbb{E}[\mathbf{1}_{\{T > t\}} \mu_t] \le \sum_{t=0}^{n-1} \mathbb{E}[\mu_t^+] = D_1^+(X),$$
  and symmetrically $\mathbb{E}[X_0 - X_T] \le D_1^-(X)$. Hence $\Gamma^+(X) \le D_1^+(X)$, $\Gamma^-(X) \le D_1^-(X)$, $\Gamma(X) \le \max(D_1^+(X), D_1^-(X))$, and $\mathrm{Osc}(X) \le D_1^+(X) + D_1^-(X) = D_1(X)$.

- **Upper bound ($D_1 \le n\,\mathrm{Osc}_{\mathcal{T}_{\text{1-step}}}$)**: For each $t \in \{0, \dots, n-1\}$, set $E_t^+ := \{\mu_t > 0\} \in \mathcal{F}_t$ and $E_t^- := \{\mu_t < 0\} \in \mathcal{F}_t$. By Lemma 2.1(2):
  $$\mathbb{E}[\mu_t^+] = \mathbb{E}[X_{\tau_{t, E_t^+}} - X_t], \qquad \mathbb{E}[\mu_t^-] = \mathbb{E}[X_t - X_{\tau_{t, E_t^-}}].$$
  Adding the two equations cancels $\mathbb{E}[X_t]$ identically:
  $$\mathbb{E}[|\mu_t|] = \mathbb{E}[\mu_t^+] + \mathbb{E}[\mu_t^-] = \mathbb{E}[X_{\tau_{t, E_t^+}}] - \mathbb{E}[X_{\tau_{t, E_t^-}}] \le \mathrm{Osc}_{\mathcal{T}_{\text{1-step}}}(X) \le 2\,\Gamma_{\mathcal{T}_{\text{1-step}}}(X).$$
  Summing over $t = 0, \dots, n-1$ gives $D_1(X) \le n\,\mathrm{Osc}_{\mathcal{T}_{\text{1-step}}}(X) \le 2n\,\Gamma_{\mathcal{T}_{\text{1-step}}}(X) \le 2n\,\Gamma(X)$.

- **Trivial $\mathcal{F}_0$ tightening (part 2)**: When $\mathcal{F}_0$ is trivial, $\mu_0$ is a.s. constant, so either $\mu_0 \ge 0$ a.s. (giving $\mathbb{E}[|\mu_0|] = \mathbb{E}[X_1 - X_0] \le \Gamma_{\mathcal{T}_{\text{1-step}}}(X)$) or $\mu_0 < 0$ a.s. (giving $\mathbb{E}[|\mu_0|] = \mathbb{E}[X_0 - X_1] \le \Gamma_{\mathcal{T}_{\text{1-step}}}(X)$). Combining this at $t = 0$ with $\mathbb{E}[|\mu_t|] \le \mathrm{Osc}_{\mathcal{T}_{\text{1-step}}}(X) \le 2\Gamma_{\mathcal{T}_{\text{1-step}}}(X)$ for $t = 1, \dots, n-1$ yields $D_1(X) \le \Gamma_{\mathcal{T}_{\text{1-step}}}(X) + (n - 1)\mathrm{Osc}_{\mathcal{T}_{\text{1-step}}}(X) \le (2n - 1)\Gamma_{\mathcal{T}_{\text{1-step}}}(X)$.

- **Exact factor-$n$ bound $\max(D_1^+, D_1^-) \le n\,\Gamma_{\mathcal{T}_{\text{1-step}}}$ (part 3)**: Let $\varepsilon_1 := \Gamma_{\mathcal{T}_{\text{1-step}}}(X)$, $c_t := \mathbb{E}[X_t - X_0] \in [-\varepsilon_1, \varepsilon_1]$ (with $c_0 = 0$), $p_t := \mathbb{E}[\mu_t^+]$, and $q_t := \mathbb{E}[\mu_t^-]$. Using Lemma 2.1(2) on $\tau_{t, E_t^+}$ and $\tau_{t, E_t^-}$, we have for every $t \in \{0, \dots, n-1\}$:
  $$p_t = \mathbb{E}[X_{\tau_{t, E_t^+}} - X_0] - c_t \le \varepsilon_1 - c_t, \qquad q_t = c_t - \mathbb{E}[X_{\tau_{t, E_t^-}} - X_0] \le \varepsilon_1 + c_t.$$
  Because $p_t - q_t = \mathbb{E}[\mu_t] = c_{t+1} - c_t$, the second inequality yields a second upper bound on $p_t$:
  $$p_t = q_t + c_{t+1} - c_t \le (\varepsilon_1 + c_t) + c_{t+1} - c_t = \varepsilon_1 + c_{t+1}.$$
  Therefore, for every adjacent pair $(t, t+1)$, $c_{t+1}$ cancels:
  $$p_t + p_{t+1} \le (\varepsilon_1 + c_{t+1}) + (\varepsilon_1 - c_{t+1}) = 2\varepsilon_1.$$
  - If $n = 2k$ is even: $D_1^+(X) = \sum_{j=0}^{k-1}(p_{2j} + p_{2j+1}) \le 2k\varepsilon_1 = n\varepsilon_1$.
  - If $n = 2k+1$ is odd: since $c_0 = 0$, $p_0 \le \varepsilon_1 - c_0 = \varepsilon_1$, and $D_1^+(X) = p_0 + \sum_{j=1}^k (p_{2j-1} + p_{2j}) \le (2k+1)\varepsilon_1 = n\varepsilon_1$.
  Applying the same argument to $-X$ gives $D_1^-(X) \le n\varepsilon_1$, proving part (3).

- **Exact tightness constructions (for every $n \ge 1$)**:
  1. *Part 1 ($D_1 = n\,\mathrm{Osc} = 2n\,\Gamma$)*: Let $Z \in \{-1, +1\}$ be uniform and $\mathcal{F}_0$-measurable. Define $X_t := 2 Z \cdot (t \bmod 2)$ (i.e., $(0, 2, 0, 2, \dots)$ on $Z = +1$ and $(0, -2, 0, -2, \dots)$ on $Z = -1$). Then $|\mu_t| = 2$ identically so $D_1(X) = 2n$, while $\Gamma^+(X) = \frac{1}{2}(2) + \frac{1}{2}(0) = 1$, $\Gamma^-(X) = \frac{1}{2}(0) + \frac{1}{2}(2) = 1$, so $\Gamma(X) = 1$ and $\mathrm{Osc}(X) = 2$.
  2. *Part 2 ($D_1 = (2n - 1)\,\Gamma$, trivial $\mathcal{F}_0$)*: Deterministic process $X_0 := 0$ and $X_t := (-1)^{t-1}$ for $t = 1, \dots, n$. Then $|\mu_0| = 1$ and $|\mu_t| = 2$ for $1 \le t \le n-1$, so $D_1(X) = 2n - 1$, while $\Gamma(X) = 1$.
  3. *Part 3 ($\Gamma = n\,\Gamma_{\mathcal{T}_{\text{1-step}}}$)*: Let $Z \in \{-1, +1\}$ be uniform and $\mathcal{F}_0$-measurable, and set $X_t := t Z$. Then $\mathbb{E}[X_t - X_0] = 0$ for all $t$, $\Gamma_{\mathcal{T}_{\text{1-step}}}(X) = \sup_A |\mathbb{E}[\mathbf{1}_A Z]| = \frac{1}{2}$, while $T = n\,\mathbf{1}_{\{Z = +1\}}$ achieves $\mathbb{E}[X_T - X_0] = \frac{n}{2} = n\,\Gamma_{\mathcal{T}_{\text{1-step}}}(X)$. $\square$

We now turn to the **distance to the set of true martingales**. Consider two natural metrics from $X$ to $\mathcal{M}_n$:
- **Optimal-stopping $L^1$ distance**: $d_{\mathrm{opt}}(X, \mathcal{M}_n) := \inf_{M \in \mathcal{M}_n} \sup_{T \in \mathcal{T}_n} \mathbb{E}\big[|X_T - M_T|\big]$ (and $d_{\mathrm{opt}}(X, \mathcal{M}_n(X_0))$ when requiring $M_0 = X_0$).
- **Pathwise-uniform $L^1$ distance**: $d_\infty(X, \mathcal{M}_n) := \inf_{M \in \mathcal{M}_n} \mathbb{E}\big[\max_{0 \le t \le n} |X_t - M_t|\big]$.

Remarkably, the optimal-stopping distance equals **exactly** $\frac{1}{2}\mathrm{Osc}(X)$ with zero dependence on $n$, attained explicitly by the midpoint of the Doob martingales of the upper and lower Snell envelopes!

**Theorem 3.4 (Exact Snell-Midpoint Martingale Distance Identity and Pathwise Bounds)** `[Lean 4]` `[Python]`  
Let $X = (X_t)_{t=0}^n$ be an adapted integrable process. Let $U_t := \operatorname*{ess\,sup}_{T \in \mathcal{T}_{t,n}} \mathbb{E}[X_T \mid \mathcal{F}_t]$ and $L_t := \operatorname*{ess\,inf}_{T \in \mathcal{T}_{t,n}} \mathbb{E}[X_T \mid \mathcal{F}_t]$ be its upper and lower Snell envelopes, with Doob decompositions $U_t = M_t^U - A_t^U$ and $L_t = M_t^L + A_t^L$ (where $M^U, M^L \in \mathcal{M}_n$ with $M_0^U = U_0$, $M_0^L = L_0$, and $A^U, A^L$ are predictable, nondecreasing, $A_0^U = A_0^L = 0$). Define the **Snell-midpoint martingale**
$$M^*_t := \frac{1}{2}\big(M_t^U + M_t^L\big) \in \mathcal{M}_n.$$
Then:
1. **(Exact Identity — Unconstrained $M_0$)** $M^*$ attains the exact infimum:
   $$d_{\mathrm{opt}}(X, \mathcal{M}_n) = \sup_{T \in \mathcal{T}_n} \mathbb{E}\big[|X_T - M^*_T|\big] = \frac{1}{2}\,\mathrm{Osc}(X) = \frac{1}{2}\big(\Gamma^+(X) + \Gamma^-(X)\big).$$
2. **(Pinned Initial Value $M_0 = X_0$)** Setting $M^\dagger_t := M^*_t - (M^*_0 - X_0) \in \mathcal{M}_n(X_0)$ yields:
   $$\Gamma(X) \le d_{\mathrm{opt}}\big(X, \mathcal{M}_n(X_0)\big) \le \sup_{T \in \mathcal{T}_n} \mathbb{E}\big[|X_T - M^\dagger_T|\big] \le \mathrm{Osc}(X) \le 2\,\Gamma(X).$$
3. **(Pathwise-Uniform $L^1$ Distance Chain)**
   $$\frac{1}{2}\Gamma(X) \le \frac{1}{2}\mathrm{Osc}(X) = d_{\mathrm{opt}}(X, \mathcal{M}_n) \le d_\infty(X, \mathcal{M}_n) \le d_\infty\big(X, \mathcal{M}_n(X_0)\big) \le D_1(X) \le n\,\mathrm{Osc}(X) \le 2n\,\Gamma(X),$$
   with exact equality $\frac{1}{2}\mathrm{Osc}(X) = d_\infty(X, \mathcal{M}_n)$ for $n = 1$, $X = (0, 2)$ (closest martingale $M \equiv 1$).

*Proof.*
1. Because $U$ is an $(\mathcal{F}_t)$-supermartingale dominating $X$ with $\mathbb{E}[U_0] = \sup_{T \in \mathcal{T}_n} \mathbb{E}[X_T]$, its Doob compensator $A^U$ is nonnegative, so $M_t^U = U_t + A_t^U \ge U_t \ge X_t$ a.s. for every $t \in \{0, \dots, n\}$. Symmetrically, $L$ is a submartingale below $X$ with $\mathbb{E}[L_0] = \inf_{T \in \mathcal{T}_n} \mathbb{E}[X_T]$ and $A^L \ge 0$, so $M_t^L = L_t - A_t^L \le L_t \le X_t$ a.s. for every $t$. Hence for every $t \in \{0, \dots, n\}$,
   $$|X_t - M^*_t| = \left|X_t - \frac{M_t^U + M_t^L}{2}\right| \le \frac{M_t^U - M_t^L}{2} \quad \text{a.s.}$$
   For any stopping time $T \in \mathcal{T}_n$, evaluating at $t = T$, taking expectations, and applying the Optional Stopping Theorem to the true martingale $M^U - M^L$ gives
   $$\mathbb{E}\big[|X_T - M^*_T|\big] \le \frac{1}{2}\mathbb{E}\big[M_T^U - M_T^L\big] = \frac{1}{2}\mathbb{E}\big[M_0^U - M_0^L\big] = \frac{1}{2}\mathbb{E}[U_0 - L_0] = \frac{1}{2}\,\mathrm{Osc}(X).$$
   Conversely, for any $M \in \mathcal{M}_n$ and any $T_1, T_2 \in \mathcal{T}_n$, optional stopping gives $\mathbb{E}[M_{T_1}] = \mathbb{E}[M_0] = \mathbb{E}[M_{T_2}]$, so
   $$\mathbb{E}[X_{T_1}] - \mathbb{E}[X_{T_2}] = \mathbb{E}[X_{T_1} - M_{T_1}] + \mathbb{E}[M_{T_2} - X_{T_2}] \le \mathbb{E}[|X_{T_1} - M_{T_1}|] + \mathbb{E}[|X_{T_2} - M_{T_2}|] \le 2\sup_{T \in \mathcal{T}_n} \mathbb{E}[|X_T - M_T|].$$
   Taking the supremum over $T_1, T_2 \in \mathcal{T}_n$ and dividing by $2$ yields $\frac{1}{2}\mathrm{Osc}(X) \le d_{\mathrm{opt}}(X, \mathcal{M}_n)$. Combining both bounds proves part (1).
2. For any $M \in \mathcal{M}_n(X_0)$ and $T \in \mathcal{T}_n$, $|\mathbb{E}[X_T - X_0]| = |\mathbb{E}[X_T - M_T]| \le \mathbb{E}[|X_T - M_T|]$, giving $\Gamma(X) \le d_{\mathrm{opt}}(X, \mathcal{M}_n(X_0))$. For the upper bound, since $M^*_0 - X_0 = \frac{1}{2}(U_0 + L_0) - X_0$ is $\mathcal{F}_0$-measurable, $M^\dagger \in \mathcal{M}_n(X_0)$. Because $L_0 \le X_0 \le U_0$ a.s., $|M^*_0 - X_0| \le \frac{1}{2}(U_0 - L_0)$ a.s., so for every $T \in \mathcal{T}_n$:
   $$\mathbb{E}\big[|X_T - M^\dagger_T|\big] \le \mathbb{E}\big[|X_T - M^*_T|\big] + \mathbb{E}\big[|M^*_0 - X_0|\big] \le \frac{1}{2}\mathrm{Osc}(X) + \frac{1}{2}\mathbb{E}[U_0 - L_0] = \mathrm{Osc}(X) \le 2\,\Gamma(X).$$
3. Clearly $d_{\mathrm{opt}}(X, \mathcal{M}_n) \le d_\infty(X, \mathcal{M}_n) \le d_\infty(X, \mathcal{M}_n(X_0))$ since $|X_T - M_T| \le \max_{0 \le t \le n} |X_t - M_t|$ pointwise. Using the Doob martingale $M^{\mathrm{Doob}} \in \mathcal{M}_n(X_0)$ ($X_t - M_t^{\mathrm{Doob}} = A_t = \sum_{s=0}^{t-1} \mu_s$), we have $\max_{0 \le t \le n} |A_t| \le \sum_{s=0}^{n-1} |\mu_s|$ pointwise, so taking expectations yields $d_\infty(X, \mathcal{M}_n(X_0)) \le D_1(X)$. The remaining inequalities follow from Theorem 3.3(1). $\square$

---

## 4. Martingale Patching / Practical Projection (Clipped $L^2$ Boosting)

Suppose $X$ fails to be $(\mathcal{T}_{\mathrm{cont}}(\mathcal{H}), \varepsilon)$-MPP. Can we iteratively subtract simple $\mathcal{H}$-measurable predictable corrections—using only the $\mathcal{H}$-drift auditing oracle $\mathcal{O}_{\mathrm{aud}}$—to project $X$ onto an $(\mathcal{T}_{\mathrm{cont}}(\mathcal{H}), \varepsilon)$-MPP in $\mathrm{poly}(n, R, 1/\varepsilon)$ rounds?

Yes! Moreover, by decomposing the $L^2$ potential into the irreducible martingale variance plus the drift approximation error, and applying **non-expansive $[-R, R]$-clipping** at every step, we obtain an oracle-efficient algorithm that strictly moves closer to the true Doob martingale at every iteration while preserving adaptedness and exact increment/compensator boundedness.

**Algorithm 2 (Clipped $L^2$ Martingale Patching)**  
Input: Adapted bounded process $X$ with $X_t \in [a, b]$ ($R = b - a$, so $|\Delta_t| \le R$), predicate family $\mathcal{H} = (\mathcal{H}_t)_{t=0}^{n-1}$ ($\mathcal{F}_t$-measurable $h : \Omega \to [0, 1]$), tolerance $\varepsilon > 0$, auditing oracle $\mathcal{O}_{\mathrm{aud}}(\mathcal{H}, \gamma, \alpha)$ with $\gamma := \varepsilon / n$ and $\alpha \in (0, 1]$. Let $\Pi_{[-R, R]}(z) := \max(-R, \min(R, z))$.
- For each $t = 0, 1, \dots, n-1$ independently:
  1. Initialize $\hat{\mu}_t^{(0)} \equiv 0$, $k \leftarrow 0$.
  2. Query $\mathcal{O}_{\mathrm{aud}}(\mathcal{H}_t, \gamma, \alpha)$ on the residual increment $r_t^{(k)} := \Delta_t - \hat{\mu}_t^{(k)}$.
  3. If it returns `PASS`, set $\hat{\mu}_t := \hat{\mu}_t^{(k)}$ and proceed to $t + 1$.
  4. Otherwise, let $h_{t, k} \in \mathcal{H}_t$ be the returned predicate satisfying $|\mathbb{E}[h_{t, k}\, r_t^{(k)}]| \ge \alpha \gamma$. Let $\eta_{t, k}$ be either the exact correlation $\eta_{t, k}^* := \mathbb{E}[h_{t, k}\, r_t^{(k)}]$ or any empirical estimate $\hat{\eta}_{t, k}$ satisfying $|\hat{\eta}_{t, k} - \eta_{t, k}^*| \le \frac{1}{2}|\eta_{t, k}^*|$ (e.g., error $\le \frac{\alpha\gamma}{2}$). Update
     $$\hat{\mu}_t^{(k+1)} := \Pi_{[-R, R]}\!\Big(\hat{\mu}_t^{(k)} + \eta_{t, k}\, h_{t, k}\Big), \qquad k \leftarrow k + 1,$$
     and go to Step 2.
- Output the predictable compensator $A_0 := 0$, $A_t := \sum_{s=0}^{t-1} \hat{\mu}_s$, and the patched process $\widetilde{X}_t := X_t - A_t$.

**Theorem 4.1 (Convergence, Adaptedness, Boundedness, and Monotone Doob-Approximation of Clipped Patching)** `[Lean 4]` `[Python]`  
Let $X$ satisfy $X_t \in [a, b]$ a.s. ($R = b - a$), and suppose $\eta_{t, k}$ satisfies $|\eta_{t, k} - \eta_{t, k}^*| \le \beta |\eta_{t, k}^*|$ for some $\beta \in [0, 1)$ (with $\beta = 0$ for exact $\eta_{t, k} = \eta_{t, k}^*$, and $\beta = 1/2$ for empirical estimation to accuracy $\frac{\alpha\gamma}{2}$). Then Algorithm 2 satisfies:
1. **(Orthogonal $L^2$-Potential Descent & Iteration Bound)** At every iteration $k$ of step $t$, the $L^2$ drift error $\Psi_t(\hat{\mu}_t^{(k)}) := \mathbb{E}[(\mu_t - \hat{\mu}_t^{(k)})^2]$ strictly decreases:
   $$\Psi_t(\hat{\mu}_t^{(k)}) - \Psi_t(\hat{\mu}_t^{(k+1)}) \ge (1 - \beta^2)\,(\eta_{t, k}^*)^2 \ge (1 - \beta^2)\,\alpha^2 \gamma^2.$$
   Consequently, step $t$ performs at most
   $$K_t \le \left\lfloor \frac{\mathbb{E}[\mu_t^2]}{(1 - \beta^2)\,\alpha^2 \gamma^2} \right\rfloor \le \left\lfloor \frac{n^2 R^2}{(1 - \beta^2)\,\alpha^2 \varepsilon^2} \right\rfloor$$
   updates (and at most $K_t + 1$ auditing calls, including the terminal `PASS` call), so across all $n$ steps the total number of updates is at most
   $$K_{\mathrm{total}} = \sum_{t=0}^{n-1} K_t \le \frac{n^2 \sum_{t=0}^{n-1} \mathbb{E}[\mu_t^2]}{(1 - \beta^2)\,\alpha^2 \varepsilon^2} \le \frac{n^3 R^2}{(1 - \beta^2)\,\alpha^2 \varepsilon^2},$$
   and the total number of auditing oracle calls is $n + K_{\mathrm{total}} \le n + \frac{n^3 R^2}{(1 - \beta^2)\,\alpha^2 \varepsilon^2}$.
2. **(MPP Certification)** The output process $\widetilde{X}$ satisfies $\mathrm{Drift}_{\mathcal{H}}(\widetilde{X}) \le \varepsilon / n$, hence $\widetilde{X}$ is $(\mathcal{T}_{\mathrm{cont}}(\mathcal{H}), \varepsilon)$-MPP (and $(\mathcal{T}_{\mathrm{cont}}(\mathcal{H}, \Lambda), \Lambda\varepsilon)$-MPP for $\ell_1$-hull norm $\Lambda$).
3. **(Adaptedness & Pointwise / $L^2$ Boundedness)** Each $\hat{\mu}_t$ is $\mathcal{F}_t$-measurable, $A$ is predictable with $A_0 = 0$, and $\widetilde{X} = X - A$ is $(\mathcal{F}_t)$-adapted with $\widetilde{X}_0 = X_0$. Pointwise a.s.:
   $$|\hat{\mu}_t| \le R, \qquad |\widetilde{X}_{t+1} - \widetilde{X}_t| \le 2R, \qquad |\widetilde{X}_t - X_t| = |A_t| \le t R, \qquad \widetilde{X}_t \in [a - tR, \, b + tR].$$
   In $L^2$, the patched increments move monotonically closer to the true Doob martingale increments $\Delta_t - \mu_t$:
   $$\mathbb{E}\big[(\widetilde{\Delta}_t - (\Delta_t - \mu_t))^2\big] = \mathbb{E}\big[(\mu_t - \hat{\mu}_t)^2\big] \le \mathbb{E}[\mu_t^2], \qquad \|\hat{\mu}_t\|_{L^2} \le 2\|\mu_t\|_{L^2}.$$
4. **(Sample-Based Step-Size Complexity)** In the sample-access model with $\beta = 1/2$, set $K_{\max} := \left\lfloor \frac{4 n^3 R^2}{3 \alpha^2 \varepsilon^2} \right\rfloor$ and pre-sample $K_{\max}$ independent batches of size $m_{\mathrm{step}} = O\!\left(\frac{n^2 R^2 \ln(\max(1, K_{\max})/\delta)}{\alpha^2 \varepsilon^2}\right)$ each (independent of $|\mathcal{H}_t|$), consuming the $j$-th batch on the $j$-th update. Because $|h_{t, k} r_t^{(k)}| \le 2R$ a.s. (guaranteed by clipping!), with probability $\ge 1 - \delta$ every update satisfies $|\hat{\eta}_{t, k} - \eta_{t, k}^*| \le \frac{\alpha\gamma}{2} \le \frac{1}{2}|\eta_{t, k}^*|$ and Algorithm 2 terminates within $\le K_{\max}$ updates using at most $\widetilde{O}\!\left(\frac{n^5 R^4}{\alpha^4 \varepsilon^4}\right)$ total trajectories.

*Proof.*
1. Fix $t$ and iteration $k$. First observe the orthogonal decomposition: for any $\mathcal{F}_t$-measurable $f \in L^2(\mathbb{P})$, since $\mathbb{E}[\Delta_t - \mu_t \mid \mathcal{F}_t] = 0$, the cross-term $\mathbb{E}[(\Delta_t - \mu_t)(\mu_t - f)] = 0$, so
   $$\Phi_t(f) := \mathbb{E}\big[(\Delta_t - f)^2\big] = \underbrace{\mathbb{E}\big[(\Delta_t - \mu_t)^2\big]}_{=: \sigma_t^2} + \underbrace{\mathbb{E}\big[(\mu_t - f)^2\big]}_{= \Psi_t(f)}.$$
   Because $\sigma_t^2$ does not depend on $f$, $\Psi_t(f_1) - \Psi_t(f_2) = \Phi_t(f_1) - \Phi_t(f_2)$ for all $\mathcal{F}_t$-measurable $f_1, f_2$.
   Let $g := \hat{\mu}_t^{(k)} + \eta_{t, k} h_{t, k}$ be the unclipped update. Since $0 \le h_{t, k} \le 1$, we have $\mathbb{E}[h_{t, k}^2] \le 1$, so:
   $$\begin{aligned}
   \Phi_t(\hat{\mu}_t^{(k)}) - \Phi_t(g) &= \mathbb{E}\big[(r_t^{(k)})^2 - (r_t^{(k)} - \eta_{t, k} h_{t, k})^2\big] \\
   &= 2\eta_{t, k}\mathbb{E}[h_{t, k} r_t^{(k)}] - \eta_{t, k}^2 \mathbb{E}[h_{t, k}^2] \\
   &\ge 2\eta_{t, k} \eta_{t, k}^* - \eta_{t, k}^2 = (\eta_{t, k}^*)^2 - (\eta_{t, k} - \eta_{t, k}^*)^2 \\
   &\ge (1 - \beta^2)\,(\eta_{t, k}^*)^2 \ge (1 - \beta^2)\,\alpha^2 \gamma^2.
   \end{aligned}$$
   Next, because $|\Delta_t| \le R$ a.s., the conditional expectation satisfies $\mu_t = \mathbb{E}[\Delta_t \mid \mathcal{F}_t] \in [-R, R]$ a.s. Since $\Pi_{[-R, R]}$ is the Euclidean projection onto the closed convex interval $[-R, R]$, it is non-expansive toward every point in $[-R, R]$: pointwise a.s.,
   $$\big|\mu_t - \Pi_{[-R, R]}(g)\big| \le |\mu_t - g|.$$
   Squaring and taking expectations gives $\Psi_t(\hat{\mu}_t^{(k+1)}) = \Psi_t(\Pi_{[-R, R]}(g)) \le \Psi_t(g)$, and therefore
   $$\Psi_t(\hat{\mu}_t^{(k)}) - \Psi_t(\hat{\mu}_t^{(k+1)}) \ge \Psi_t(\hat{\mu}_t^{(k)}) - \Psi_t(g) = \Phi_t(\hat{\mu}_t^{(k)}) - \Phi_t(g) \ge (1 - \beta^2)\,\alpha^2 \gamma^2.$$
   Since $\Psi_t(\hat{\mu}_t^{(0)}) = \mathbb{E}[\mu_t^2] \le R^2$ and $\Psi_t \ge 0$, at most $\lfloor \mathbb{E}[\mu_t^2] / ((1-\beta^2)\alpha^2\gamma^2) \rfloor$ updates can occur before $\mathcal{O}_{\mathrm{aud}}$ returns `PASS` (which adds 1 terminal call per step). Summing over $t = 0, \dots, n-1$ gives the bounds on $K_{\mathrm{total}}$ and total auditing calls $n + K_{\mathrm{total}}$.
2. Upon termination at step $t$, `PASS` certifies $\sup_{h \in \mathcal{H}_t} |\mathbb{E}[h(\Delta_t - \hat{\mu}_t)]| \le \gamma = \varepsilon/n$. Since $\widetilde{X}_{t+1} - \widetilde{X}_t = \Delta_t - \hat{\mu}_t$, Theorem 1.1 yields $|\mathbb{E}[\widetilde{X}_T - \widetilde{X}_0]| \le \sum_{t=0}^{n-1} \gamma = \varepsilon$ for every $T \in \mathcal{T}_{\mathrm{cont}}(\mathcal{H})$ (and $\le \Lambda\varepsilon$ for $T \in \mathcal{T}_{\mathrm{cont}}(\mathcal{H}, \Lambda)$).
3. By induction on $k$, each $\hat{\mu}_t^{(k)}$ is $\mathcal{F}_t$-measurable (as a continuous clipping of a linear combination of $\mathcal{F}_t$-measurable functions) and takes values in $[-R, R]$. Hence $A_t = \sum_{s=0}^{t-1} \hat{\mu}_s$ is $\mathcal{F}_{t-1}$-measurable (predictable) with $|A_t| \le tR$, $\widetilde{X}_t = X_t - A_t$ is $\mathcal{F}_t$-adapted with $\widetilde{X}_0 = X_0$ and $|\widetilde{\Delta}_t| = |\Delta_t - \hat{\mu}_t| \le 2R$. By monotonicity of $\Psi_t$, $\mathbb{E}[(\mu_t - \hat{\mu}_t)^2] \le \mathbb{E}[\mu_t^2]$, and by the triangle inequality $\|\hat{\mu}_t\|_{L^2} \le \|\mu_t\|_{L^2} + \|\mu_t - \hat{\mu}_t\|_{L^2} \le 2\|\mu_t\|_{L^2}$.
4. Pre-sample $K_{\max} := \lfloor \frac{4 n^3 R^2}{3\alpha^2 \varepsilon^2} \rfloor$ independent batches $\mathcal{B}_1, \dots, \mathcal{B}_{K_{\max}}$, each of size $m_{\mathrm{step}} = \lceil \frac{32 R^2 \ln(2 \max(1, K_{\max}) / \delta)}{\alpha^2 \gamma^2} \rceil$, and assign $\mathcal{B}_j$ to the $j$-th update (if one occurs). For each $j \in \{1, \dots, K_{\max}\}$, conditioned on $\mathcal{B}_1, \dots, \mathcal{B}_{j-1}$, the event that a $j$-th update occurs and its pair $(h_{t, k}, r_t^{(k)})$ are completely determined and independent of $\mathcal{B}_j$, with $h_{t, k} r_t^{(k)} \in [-2R, 2R]$ (range $4R$). By Hoeffding's inequality, the bad event $E_j := \{\text{update } j \text{ occurs and } |\hat{\eta}_j - \eta_j^*| > \frac{\alpha\gamma}{2}\}$ satisfies $\mathbb{P}(E_j) \le \delta / \max(1, K_{\max})$. By a union bound over $j = 1, \dots, K_{\max}$, $\mathbb{P}(\bigcup_{j=1}^{K_{\max}} E_j) \le \delta$. On the complementary good event (prob $\ge 1 - \delta$), every update $j \le K_{\max}$ satisfies $|\hat{\eta}_j - \eta_j^*| \le \frac{\alpha\gamma}{2} \le \frac{1}{2}|\eta_j^*|$ and hence reduces $\sum_t \Psi_t$ by $\ge \frac{3}{4}\alpha^2\gamma^2$, so by part (1) at most $K_{\max}$ updates can occur before termination. $\square$

**Remark 4.2 (Why Strict Range Preservation $\widetilde{X}_t \in [a, b]$ Is Impossible in General)**  
One cannot in general demand that a predictable compensation $\widetilde{X} = X - A$ (or *any* martingale $M$ with $M_0 = X_0$) remain strictly inside the original interval $[a, b]$: for $n = 1$, $X_0 \equiv 0$, $X_1 \sim \mathrm{Bernoulli}(1/2)$ in $[0, 1]$, the unique martingale $M$ with $M_0 = 0$ and $M_1 = X_1 - A_1$ is $M_1 = X_1 - 1/2 \in \{-1/2, +1/2\} \not\subseteq [0, 1]$ (indeed, the only $[0, 1]$-valued martingale starting at $0$ is identically $0$). Thus the clipped guarantee $|\hat{\mu}_t| \le R$, $|\widetilde{\Delta}_t| \le 2R$, $\widetilde{X}_t \in [a - tR, b + tR]$ is the sharpest range control achievable by predictable compensation—matching the exact Doob martingale $M^{\mathrm{Doob}}$.

*(Bonus variant: If instead one uses exact line-search step $\eta_{t,k} = \mathbb{E}[h_{t,k} r_t^{(k)}] / \mathbb{E}[h_{t,k}^2]$ when $h_{t,k} \in \{0, 1\}$, the per-round drop improves to $(\eta_{t,k}^*)^2 / \mathbb{P}(h_{t,k} = 1) \ge \alpha^2 \gamma^2$, accelerating convergence on rare events; Algorithm 2 uses the denominator-free step $\eta_{t,k} = \mathbb{E}[h_{t,k} r_t^{(k)}]$ to avoid statistical blowup when $\mathbb{P}(h_{t,k} = 1)$ is small.)*

---

## 5. Summary Map for Lean 4 Formalization and Python Verification

| Result | Exact Statement / Constant | Lean 4 Target | Python Lab Target |
| :--- | :--- | :---: | :---: |
| **Theorem 1.1** | $X_T - X_0 = \sum_{t=0}^{n-1} \mathbf{1}_{\{T > t\}}(X_{t+1} - X_t)$ | Yes (`OptionalStopping.lean`) | Already tested |
| **Proposition 1.4** | Layer-cake equivalence $\Gamma_{\mathcal{T}_n^{\mathrm{rand}}} = \Gamma_{\mathcal{T}_n}$ | Yes (`OptionalStopping.lean`) | Optional LP check |
| **Lemma 2.1** | $\tau_{t, A} \in \mathcal{T}_n$ and $\mathbb{E}[\mathbf{1}_A \Delta_t] = \mathbb{E}[X_{\tau_{t,A}} - X_t]$ | Yes (`Checklist.lean`) | Yes (exact `Fraction`) |
| **Lemma 2.2** | Sharp Partition-Sum Lemma: $\sum_{j=1}^M |d_j| \le M\varepsilon_0$ ($M \ge 2$) | Yes (`Checklist.lean`) | Yes (LP / extremal check) |
| **Theorem 2.3** | Partition checklist (size $\le n + \sum M_t$) certifies $\Gamma \le \frac{1 + \sum \widetilde{M}_t}{2}\varepsilon_0$ and $\mathrm{Osc} \le (\sum \widetilde{M}_t)\varepsilon_0$ (tight!) | Yes (`Checklist.lean`) | Yes (exact tightness for even/odd $M$) |
| **Example 2.4** | Non-Markov 3-step closure trap: $\Gamma_{\mathcal{K}(\sigma(X))} = 0$, space-time hitting time gap $= 1/4$ | Optional (`Separations.lean`) | Yes (exact `Fraction`) |
| **Theorem 2.5** | $L$-Lipschitz Markov value-bin checklist of size $O(n^2 L/\varepsilon)$ with Popoviciu $\frac{nL}{2M}$ bound | — | Yes (`FastMarkovGridProcess` scaling) |
| **Theorem 3.1** | Sample-split Fitted Snell DP: $N = O(n^3 M R^2 \ln(nM/\delta)/\varepsilon^2)$, zero distribution-shift blowup | — | Yes (empirical scaling & convergence) |
| **Theorem 3.2** | Bidirectional oracle equivalence: Stopping $\iff$ $\mathcal{H}$-Auditing $\iff$ Weighted ERM | — | Yes (oracle demo) |
| **Theorem 3.3** | Sharp chain $\Gamma \le \mathrm{Osc} \le D_1 \le n\,\mathrm{Osc} \le 2n\,\Gamma$; trivial $\mathcal{F}_0$: $(2n-1)\Gamma$; $\Gamma \le n\,\Gamma_{\mathcal{T}_{\text{1-step}}}$ | Yes (`Checklist.lean` / `Doob.lean`) | Yes (exact tightness for all 3 bounds) |
| **Theorem 3.4** | Exact Snell-midpoint identity $d_{\mathrm{opt}}(X, \mathcal{M}_n) = \frac{1}{2}\mathrm{Osc}(X)$ and $d_\infty \le D_1$ | Yes (`Snell.lean`) | Yes (exact LP vs midpoint verification) |
| **Theorem 4.1** | Clipped $L^2$ patching: $\Psi_t$ drops by $\ge (1-\beta^2)\alpha^2\gamma^2$/update; updates $K_{\mathrm{total}} \le \frac{n^3 R^2}{(1-\beta^2)\alpha^2\varepsilon^2}$, auditing calls $\le n + K_{\mathrm{total}}$ | Yes (pure $L^2$ descent lemma) | Yes (patching trajectory demo) |
