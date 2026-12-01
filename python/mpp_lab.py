"""Exact and fast computational lab for David Aldous's
"Martingale, for practical purposes" (MPP) problem.

Provides:
- Exact finite filtered probability-tree representation using `fractions.Fraction`
  (zero floating-point error for counterexample and theorem verification).
- Exact global Snell envelope solver (upper & lower, optimal stopping times T+, T-).
- Exhaustive stopping-time class evaluators:
  * Upper/lower threshold hitting times and two-sided interval exit times (over ALL R / R^2).
  * One-step Markov probes and space-time / stationary Markov hitting times.
  * k-step memory stopping times (both hitting-time and one-step probe variants).
  * General partition / checklist evaluators.
- Exact Doob decomposition (M_t, A_t) and predictable L1 drift D_1(X).
- LP solvers (via SciPy HiGHS + dual verification) for distance to the set of
  true martingales under L1-sup, L1-sum, L1-max, and L_inf metrics.
- Fast NumPy / Markov-grid engine for scaling, sample-complexity, and
  patching/projection benchmarks.
"""

from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
import itertools
import math
from typing import (
    Any,
    Callable,
    Dict,
    Hashable,
    Iterable,
    List,
    Optional,
    Sequence,
    Set,
    Tuple,
    Union,
)

import numpy as np
from scipy.optimize import linprog

NumberLike = Union[int, Fraction, str, float]


def to_frac(x: NumberLike, allow_float: bool = True) -> Fraction:
    """Convert an exact-friendly number to Fraction."""
    if isinstance(x, Fraction):
        return x
    if isinstance(x, int):
        return Fraction(x, 1)
    if isinstance(x, str):
        return Fraction(x)
    if isinstance(x, float):
        if not allow_float:
            raise TypeError(
                f"Floating-point input {x!r} rejected in strict exact mode."
            )
        return Fraction(x).limit_denominator(10**12)
    raise TypeError(f"Unsupported numeric type for exact Fraction: {type(x)}")


@dataclass(frozen=True)
class StoppingResult:
    """Result of evaluating a stopping time or optimizing over a stopping class."""

    expected_value: Fraction
    gap: Fraction  # E[X_T] - E[X_0]
    abs_gap: Fraction  # |E[X_T] - E[X_0]|
    stopping_time: Tuple[int, ...]  # T(omega_i) for each outcome i
    label: str = ""


@dataclass(frozen=True)
class SnellResult:
    """Exact global Snell envelope solution (both upper and lower)."""

    e_x0: Fraction
    sup_val: Fraction
    inf_val: Fraction
    sup_gap: Fraction  # sup_T E[X_T] - E[X_0] >= 0
    inf_gap: Fraction  # E[X_0] - inf_T E[X_T] >= 0
    max_abs_gap: Fraction  # sup_T |E[X_T] - E[X_0]|
    t_plus: Tuple[int, ...]
    t_minus: Tuple[int, ...]
    upper_envelope: List[Dict[Tuple[Hashable, ...], Fraction]]
    lower_envelope: List[Dict[Tuple[Hashable, ...], Fraction]]


@dataclass(frozen=True)
class DoobResult:
    """Exact Doob decomposition X_t = M_t + A_t."""

    m_values: List[List[Fraction]]  # [omega][t]
    a_values: List[List[Fraction]]  # [omega][t]
    conditional_drifts: List[Dict[Tuple[Hashable, ...], Fraction]]  # t -> {atom: E[Delta_t | F_t]}
    predictable_l1_drift: Fraction  # D_1(X) = sum_{t=0}^{n-1} E[|E[Delta_t | F_t]|]
    expected_sup_abs_a: Fraction  # E[max_t |A_t|]
    max_t_expected_abs_a: Fraction  # max_t E[|A_t|]


class DiscreteProcess:
    """Exact finite filtered discrete-time process X_0, ..., X_n.

    Each outcome omega_i (i = 0, ..., N-1) has:
    - exact probability weights[i] > 0 (summing to 1),
    - exact values[i][t] = X_t(omega_i) for t = 0, ..., n,
    - filtration observations obs[i][t] for t = 0, ..., n; by default obs == values
      so F_t = sigma(X_0, ..., X_t) is the natural filtration.
    """

    def __init__(
        self,
        weights: Sequence[NumberLike],
        values: Sequence[Sequence[NumberLike]],
        obs: Optional[Sequence[Sequence[Hashable]]] = None,
        name: str = "",
        strict_exact: bool = False,
    ) -> None:
        if len(weights) == 0:
            raise ValueError("Process must have at least one outcome.")
        if len(weights) != len(values):
            raise ValueError("weights and values must have the same length.")

        raw_weights = [to_frac(w, allow_float=not strict_exact) for w in weights]
        if any(w < 0 for w in raw_weights):
            raise ValueError("Probabilities must be non-negative.")

        # Filter zero-probability paths while keeping exact sum == 1.
        kept_indices = [i for i, w in enumerate(raw_weights) if w > 0]
        if not kept_indices:
            raise ValueError("Total probability must be positive.")

        self.weights: List[Fraction] = [raw_weights[i] for i in kept_indices]
        total_w = sum(self.weights, Fraction(0))
        if total_w != Fraction(1):
            raise ValueError(f"Probabilities must sum to 1, got {total_w}.")

        self.values: List[List[Fraction]] = [
            [to_frac(x, allow_float=not strict_exact) for x in values[i]]
            for i in kept_indices
        ]
        n_plus_1 = len(self.values[0])
        if n_plus_1 < 1:
            raise ValueError("Process must have at least time t=0.")
        if any(len(row) != n_plus_1 for row in self.values):
            raise ValueError("All paths must have the same horizon.")

        self.horizon: int = n_plus_1 - 1
        self.num_outcomes: int = len(self.weights)
        self.name: str = name

        if obs is None:
            self.obs: List[List[Hashable]] = [list(row) for row in self.values]
        else:
            if len(obs) != len(values):
                raise ValueError("obs and values must have the same length.")
            self.obs = [list(obs[i]) for i in kept_indices]
            if any(len(row) != n_plus_1 for row in self.obs):
                raise ValueError("All obs paths must have the same horizon.")

        # Build filtration atoms: atom at time t is prefix tuple (obs[i][0], ..., obs[i][t]).
        self.atoms: List[Dict[Tuple[Hashable, ...], List[int]]] = []
        self.atom_probs: List[Dict[Tuple[Hashable, ...], Fraction]] = []
        self.atom_x: List[Dict[Tuple[Hashable, ...], Fraction]] = []
        self.children: List[Dict[Tuple[Hashable, ...], List[Tuple[Hashable, ...]]]] = []
        self.outcome_atoms: List[List[Tuple[Hashable, ...]]] = [
            [] for _ in range(self.num_outcomes)
        ]

        for t in range(self.horizon + 1):
            atom_map: Dict[Tuple[Hashable, ...], List[int]] = defaultdict(list)
            for i in range(self.num_outcomes):
                key = tuple(self.obs[i][: t + 1])
                atom_map[key].append(i)
                self.outcome_atoms[i].append(key)

            probs_t: Dict[Tuple[Hashable, ...], Fraction] = {}
            x_t: Dict[Tuple[Hashable, ...], Fraction] = {}
            for key, idxs in atom_map.items():
                probs_t[key] = sum((self.weights[i] for i in idxs), Fraction(0))
                val0 = self.values[idxs[0]][t]
                for i in idxs[1:]:
                    if self.values[i][t] != val0:
                        raise ValueError(
                            f"X_{t} is not F_{t}-measurable on atom {key}: "
                            f"{val0} vs {self.values[i][t]}."
                        )
                x_t[key] = val0

            self.atoms.append(dict(atom_map))
            self.atom_probs.append(probs_t)
            self.atom_x.append(x_t)

        for t in range(self.horizon):
            ch_map: Dict[Tuple[Hashable, ...], List[Tuple[Hashable, ...]]] = defaultdict(list)
            for child_key in self.atoms[t + 1]:
                parent_key = child_key[:-1]
                ch_map[parent_key].append(child_key)
            self.children.append(dict(ch_map))

        self.e_x0: Fraction = self.expectation_at(0)

    @classmethod
    def from_paths(
        cls,
        paths: Sequence[Tuple],
        name: str = "",
        strict_exact: bool = False,
    ) -> "DiscreteProcess":
        """Build from list of (prob, values) or (prob, values, obs)."""
        weights = []
        values = []
        obs_list = []
        has_obs = False
        for item in paths:
            if len(item) == 2:
                w, v = item
                weights.append(w)
                values.append(v)
            elif len(item) == 3:
                has_obs = True
                w, v, o = item
                weights.append(w)
                values.append(v)
                obs_list.append(o)
            else:
                raise ValueError("Each path tuple must have length 2 or 3.")
        return cls(
            weights,
            values,
            obs=obs_list if has_obs else None,
            name=name,
            strict_exact=strict_exact,
        )

    @classmethod
    def from_tree(cls, root: Dict[str, Any], name: str = "") -> "DiscreteProcess":
        """Build from a nested tree dict:
        {'value': x, 'obs': optional_obs, 'children': [(prob, child_dict), ...]}.
        """
        paths: List[Tuple[Fraction, List[Fraction], List[Hashable]]] = []
        has_custom_obs = False

        def dfs(
            node: Dict[str, Any],
            prob: Fraction,
            vals: List[Fraction],
            obs_seq: List[Hashable],
        ) -> None:
            nonlocal has_custom_obs
            val = to_frac(node["value"])
            if "obs" in node:
                has_custom_obs = True
                ob = node["obs"]
            else:
                ob = val
            new_vals = vals + [val]
            new_obs = obs_seq + [ob]
            ch = node.get("children", [])
            if not ch:
                paths.append((prob, new_vals, new_obs))
                return
            p_sum = sum((to_frac(p) for p, _ in ch), Fraction(0))
            if p_sum != Fraction(1):
                raise ValueError(f"Child probabilities at node must sum to 1, got {p_sum}.")
            for p, child in ch:
                dfs(child, prob * to_frac(p), new_vals, new_obs)

        dfs(root, Fraction(1), [], [])
        weights = [p for p, _, _ in paths]
        values = [v for _, v, _ in paths]
        obs = [o for _, _, o in paths] if has_custom_obs else None
        return cls(weights, values, obs=obs, name=name)

    @classmethod
    def from_binary_drifts(
        cls,
        horizon: int,
        x0: NumberLike = 0,
        step_size: NumberLike = 1,
        drifts: Optional[Dict[Tuple[int, ...], NumberLike]] = None,
        use_bits_as_filtration: bool = True,
        name: str = "",
    ) -> "DiscreteProcess":
        """Construct a binary-tree process driven by i.i.d. Rademacher bits b_1, ..., b_n in {-1, +1}.

        At node prefix h = (b_1, ..., b_t) (length t, 0 <= t < n):
            X_{t+1} = X_t + drifts.get(h, 0) + step_size * b_{t+1}.
        If `use_bits_as_filtration=True`, F_t = sigma(b_1, ..., b_t) (so all 2^t nodes are distinct
        even if two paths collide in X-value).
        """
        x0_f = to_frac(x0)
        step_f = to_frac(step_size)
        drift_map = {k: to_frac(v) for k, v in (drifts or {}).items()}
        p_path = Fraction(1, 2**horizon)

        weights: List[Fraction] = []
        values: List[List[Fraction]] = []
        obs: List[List[Hashable]] = []

        for bits in itertools.product((-1, 1), repeat=horizon):
            x = x0_f
            vals = [x]
            ob_seq: List[Hashable] = [0]
            for t in range(horizon):
                prefix = bits[:t]
                d = drift_map.get(prefix, Fraction(0))
                x = x + d + step_f * bits[t]
                vals.append(x)
                ob_seq.append(bits[t])
            weights.append(p_path)
            values.append(vals)
            obs.append(ob_seq)

        return cls(
            weights,
            values,
            obs=obs if use_bits_as_filtration else None,
            name=name,
        )

    # ------------------------------------------------------------------
    # Basic expectations & stopping-time validation
    # ------------------------------------------------------------------

    def expectation_at(self, t: int) -> Fraction:
        return sum(
            (self.weights[i] * self.values[i][t] for i in range(self.num_outcomes)),
            Fraction(0),
        )

    def values_at(self, t: int) -> List[Fraction]:
        return sorted({self.values[i][t] for i in range(self.num_outcomes)})

    def all_values(self) -> List[Fraction]:
        return sorted(
            {
                self.values[i][t]
                for i in range(self.num_outcomes)
                for t in range(self.horizon + 1)
            }
        )

    def value_bounds(self) -> Tuple[Fraction, Fraction]:
        vals = self.all_values()
        return vals[0], vals[-1]

    def is_valid_stopping_time(self, tau: Sequence[int]) -> bool:
        """Check that tau is an F_t-stopping time taking values in {0, ..., n}."""
        if len(tau) != self.num_outcomes:
            return False
        for t_val in tau:
            if not isinstance(t_val, int) or t_val < 0 or t_val > self.horizon:
                return False
        for t in range(self.horizon + 1):
            for idxs in self.atoms[t].values():
                # Event {tau == t} must be F_t-measurable.
                stopped = [tau[i] == t for i in idxs]
                if any(stopped) and not all(stopped):
                    return False
        return True

    def evaluate_stopping_time(
        self,
        tau: Sequence[int],
        label: str = "",
        verify_adapted: bool = True,
        verify_telescoping: bool = False,
    ) -> StoppingResult:
        """Compute exact E[X_tau] and E[X_tau] - E[X_0]."""
        if verify_adapted and not self.is_valid_stopping_time(tau):
            raise ValueError(f"Stopping time {label or tau} is NOT F_t-adapted.")
        ex_tau = sum(
            (self.weights[i] * self.values[i][tau[i]] for i in range(self.num_outcomes)),
            Fraction(0),
        )
        gap = ex_tau - self.e_x0
        if verify_telescoping:
            tele = Fraction(0)
            for t in range(self.horizon):
                for i in range(self.num_outcomes):
                    if tau[i] > t:
                        tele += self.weights[i] * (
                            self.values[i][t + 1] - self.values[i][t]
                        )
            if tele != gap:
                raise AssertionError(f"Telescoping identity failed: {tele} != {gap}")
        return StoppingResult(
            expected_value=ex_tau,
            gap=gap,
            abs_gap=abs(gap),
            stopping_time=tuple(tau),
            label=label,
        )

    def is_true_martingale(self) -> bool:
        """Check whether E[X_{t+1} | F_t] = X_t everywhere."""
        doob = self.doob_decomposition()
        return doob.predictable_l1_drift == Fraction(0)

    def is_peacock(self) -> Dict[str, Any]:
        """Check whether the 1D marginals (mu_0, ..., mu_n) increase in convex order
        (i.e. X is a PCOC / peacock: matches all 1D marginals of some true martingale).

        By Strassen/Kellerer, for finite-support distributions this holds iff:
        1. E[X_t] = E[X_0] for all t = 0..n, AND
        2. E[(X_{t+1} - c)_+] >= E[(X_t - c)_+] for all 0 <= t < n and all c in V.
        """
        vals = self.all_values()
        means = [self.expectation_at(t) for t in range(self.horizon + 1)]
        constant_mean = all(m == means[0] for m in means)

        max_convex_violation = Fraction(0)
        witness = None
        for t in range(self.horizon):
            for c in vals:
                e_cur = sum(
                    (
                        self.weights[i] * max(Fraction(0), self.values[i][t] - c)
                        for i in range(self.num_outcomes)
                    ),
                    Fraction(0),
                )
                e_nxt = sum(
                    (
                        self.weights[i] * max(Fraction(0), self.values[i][t + 1] - c)
                        for i in range(self.num_outcomes)
                    ),
                    Fraction(0),
                )
                if e_cur > e_nxt:
                    viol = e_cur - e_nxt
                    if viol > max_convex_violation:
                        max_convex_violation = viol
                        witness = (t, c, e_cur, e_nxt)

        return {
            "is_peacock": constant_mean and (max_convex_violation == Fraction(0)),
            "constant_mean": constant_mean,
            "means": means,
            "max_convex_violation": max_convex_violation,
            "witness": witness,
        }

    # ------------------------------------------------------------------
    # Exact Snell Envelope (Upper and Lower)
    # ------------------------------------------------------------------

    def snell_envelope(self) -> SnellResult:
        """Exact backward induction for upper and lower Snell envelopes and optimal T+, T-."""
        n = self.horizon
        upper: List[Dict[Tuple[Hashable, ...], Fraction]] = [{} for _ in range(n + 1)]
        lower: List[Dict[Tuple[Hashable, ...], Fraction]] = [{} for _ in range(n + 1)]

        # Base case t = n
        for atom, xval in self.atom_x[n].items():
            upper[n][atom] = xval
            lower[n][atom] = xval

        # Backward induction
        for t in range(n - 1, -1, -1):
            for atom, xval in self.atom_x[t].items():
                p_parent = self.atom_probs[t][atom]
                cont_u = Fraction(0)
                cont_l = Fraction(0)
                for ch in self.children[t][atom]:
                    p_cond = self.atom_probs[t + 1][ch] / p_parent
                    cont_u += p_cond * upper[t + 1][ch]
                    cont_l += p_cond * lower[t + 1][ch]
                upper[t][atom] = xval if xval >= cont_u else cont_u
                lower[t][atom] = xval if xval <= cont_l else cont_l

        # Extract canonical optimal stopping times (earliest hitting of U_t == X_t / L_t == X_t)
        t_plus = []
        t_minus = []
        for i in range(self.num_outcomes):
            tp = n
            tm = n
            for t in range(n + 1):
                atom = self.outcome_atoms[i][t]
                if tp == n and upper[t][atom] == self.values[i][t]:
                    tp = t
                if tm == n and lower[t][atom] == self.values[i][t]:
                    tm = t
            t_plus.append(tp)
            t_minus.append(tm)

        sup_val = sum(
            (self.atom_probs[0][a] * upper[0][a] for a in self.atoms[0]), Fraction(0)
        )
        inf_val = sum(
            (self.atom_probs[0][a] * lower[0][a] for a in self.atoms[0]), Fraction(0)
        )

        # Cross-check with extracted stopping times
        res_p = self.evaluate_stopping_time(t_plus, label="T+", verify_adapted=True)
        res_m = self.evaluate_stopping_time(t_minus, label="T-", verify_adapted=True)
        assert res_p.expected_value == sup_val, f"{res_p.expected_value} != {sup_val}"
        assert res_m.expected_value == inf_val, f"{res_m.expected_value} != {inf_val}"

        sup_gap = sup_val - self.e_x0
        inf_gap = self.e_x0 - inf_val
        return SnellResult(
            e_x0=self.e_x0,
            sup_val=sup_val,
            inf_val=inf_val,
            sup_gap=sup_gap,
            inf_gap=inf_gap,
            max_abs_gap=max(sup_gap, inf_gap),
            t_plus=tuple(t_plus),
            t_minus=tuple(t_minus),
            upper_envelope=upper,
            lower_envelope=lower,
        )

    # ------------------------------------------------------------------
    # Exact Doob Decomposition & Predictable L1 Drift
    # ------------------------------------------------------------------

    def doob_decomposition(self) -> DoobResult:
        """Compute exact X_t = M_t + A_t with A_0 = 0 predictable and M martingale."""
        n = self.horizon
        cond_drifts: List[Dict[Tuple[Hashable, ...], Fraction]] = []
        d1 = Fraction(0)

        for t in range(n):
            drifts_t: Dict[Tuple[Hashable, ...], Fraction] = {}
            for atom, xval in self.atom_x[t].items():
                p_parent = self.atom_probs[t][atom]
                exp_next = Fraction(0)
                for ch in self.children[t][atom]:
                    p_cond = self.atom_probs[t + 1][ch] / p_parent
                    exp_next += p_cond * self.atom_x[t + 1][ch]
                drift = exp_next - xval
                drifts_t[atom] = drift
                d1 += p_parent * abs(drift)
            cond_drifts.append(drifts_t)

        a_vals: List[List[Fraction]] = []
        m_vals: List[List[Fraction]] = []
        for i in range(self.num_outcomes):
            a_row = [Fraction(0)]
            acc = Fraction(0)
            for t in range(n):
                atom = self.outcome_atoms[i][t]
                acc += cond_drifts[t][atom]
                a_row.append(acc)
            m_row = [self.values[i][t] - a_row[t] for t in range(n + 1)]
            a_vals.append(a_row)
            m_vals.append(m_row)

        exp_sup_a = sum(
            (
                self.weights[i] * max(abs(a_vals[i][t]) for t in range(n + 1))
                for i in range(self.num_outcomes)
            ),
            Fraction(0),
        )
        max_t_exp_a = max(
            sum(
                (self.weights[i] * abs(a_vals[i][t]) for i in range(self.num_outcomes)),
                Fraction(0),
            )
            for t in range(n + 1)
        )
        return DoobResult(
            m_values=m_vals,
            a_values=a_vals,
            conditional_drifts=cond_drifts,
            predictable_l1_drift=d1,
            expected_sup_abs_a=exp_sup_a,
            max_t_expected_abs_a=max_t_exp_a,
        )

    # ------------------------------------------------------------------
    # Exhaustive Stopping-Time Class Evaluators
    # ------------------------------------------------------------------

    def evaluate_threshold_hitting_times(self) -> Dict[str, Any]:
        """Exhaustively evaluate ALL real upper thresholds, lower thresholds,
        and two-sided interval exit times (across ALL real pairs (a, b) and ALL
        four boundary conventions: (a,b), [a,b], [a,b), (a,b]).
        """
        vals = self.all_values()
        n = self.horizon

        def hitting_time(pred: Callable[[Fraction], bool]) -> Tuple[int, ...]:
            tau = []
            for i in range(self.num_outcomes):
                t_hit = n
                for t in range(n + 1):
                    if pred(self.values[i][t]):
                        t_hit = t
                        break
                tau.append(t_hit)
            return tuple(tau)

        # Upper thresholds: {X_t >= u} for u in vals, plus never-hit (tau == n).
        upper_results: List[StoppingResult] = []
        seen_upper: Set[Tuple[int, ...]] = set()
        for u in vals:
            tau = hitting_time(lambda x, u=u: x >= u)
            if tau not in seen_upper:
                seen_upper.add(tau)
                upper_results.append(
                    self.evaluate_stopping_time(tau, label=f"upper(X>={u})")
                )
        tau_n = tuple([n] * self.num_outcomes)
        if tau_n not in seen_upper:
            seen_upper.add(tau_n)
            upper_results.append(self.evaluate_stopping_time(tau_n, label="const(n)"))

        # Lower thresholds: {X_t <= l} for l in vals, plus never-hit (tau == n).
        lower_results: List[StoppingResult] = []
        seen_lower: Set[Tuple[int, ...]] = set()
        for l_val in vals:
            tau = hitting_time(lambda x, lv=l_val: x <= lv)
            if tau not in seen_lower:
                seen_lower.add(tau)
                lower_results.append(
                    self.evaluate_stopping_time(tau, label=f"lower(X<={l_val})")
                )
        if tau_n not in seen_lower:
            seen_lower.add(tau_n)
            lower_results.append(self.evaluate_stopping_time(tau_n, label="const(n)"))

        # Two-sided interval exit times: stop iff (X_t <= l_cut) or (X_t >= u_cut)
        # where l_cut in {-inf} U vals and u_cut in vals U {+inf}.
        # This exhaustively covers ALL real (a, b) and ALL four boundary conventions.
        two_sided_results: List[StoppingResult] = []
        seen_two: Set[Tuple[int, ...]] = set()
        l_choices: List[Optional[Fraction]] = [None] + vals
        u_choices: List[Optional[Fraction]] = vals + [None]
        for l_cut in l_choices:
            for u_cut in u_choices:
                tau = hitting_time(
                    lambda x, lc=l_cut, uc=u_cut: (lc is not None and x <= lc)
                    or (uc is not None and x >= uc)
                )
                if tau not in seen_two:
                    seen_two.add(tau)
                    lbl = f"exit(X<={l_cut} or X>={u_cut})"
                    two_sided_results.append(
                        self.evaluate_stopping_time(tau, label=lbl)
                    )

        best_upper = max(upper_results, key=lambda r: r.abs_gap)
        best_lower = max(lower_results, key=lambda r: r.abs_gap)
        best_two = max(two_sided_results, key=lambda r: r.abs_gap)
        return {
            "upper_max_abs_gap": best_upper.abs_gap,
            "upper_best": best_upper,
            "upper_count": len(upper_results),
            "lower_max_abs_gap": best_lower.abs_gap,
            "lower_best": best_lower,
            "lower_count": len(lower_results),
            "two_sided_max_abs_gap": best_two.abs_gap,
            "two_sided_best": best_two,
            "two_sided_count": len(two_sided_results),
            "two_sided_all": two_sided_results,
        }

    def evaluate_constant_times(self) -> Dict[str, Any]:
        """Evaluate all deterministic constant stopping times T = t (0 <= t <= n)."""
        results = [
            self.evaluate_stopping_time([t] * self.num_outcomes, label=f"const({t})")
            for t in range(self.horizon + 1)
        ]
        best = max(results, key=lambda r: r.abs_gap)
        return {"max_abs_gap": best.abs_gap, "best": best, "all": results}

    def markov_conditional_drifts(self) -> Dict[Tuple[int, Fraction], Fraction]:
        """Compute E[X_{t+1} - X_t | X_t = x] for every (t, x) with P(X_t = x) > 0."""
        out: Dict[Tuple[int, Fraction], Fraction] = {}
        for t in range(self.horizon):
            groups: Dict[Fraction, List[int]] = defaultdict(list)
            for i in range(self.num_outcomes):
                groups[self.values[i][t]].append(i)
            for x, idxs in groups.items():
                p = sum((self.weights[i] for i in idxs), Fraction(0))
                num = sum(
                    (
                        self.weights[i] * (self.values[i][t + 1] - self.values[i][t])
                        for i in idxs
                    ),
                    Fraction(0),
                )
                out[(t, x)] = num / p
        return out

    def evaluate_one_step_markov_probes(self) -> Dict[str, Any]:
        """Evaluate all one-step Markov probe stopping times:
        tau_{t, A} = t+1 if X_t in A else t, for 0 <= t < n and A subset V_t,
        plus singleton probes and constant times.
        """
        n = self.horizon
        singleton_results: List[StoppingResult] = []
        # Also compute exact worst subset A subset V_t in O(|V_t|) without 2^{|V_t|} blowup:
        # E[X_{tau_{t,A}} - X_0] = (E[X_t] - E[X_0]) + sum_{x in A} E[1_{X_t=x}(X_{t+1}-X_t)].
        best_subset_res: Optional[StoppingResult] = None
        for t in range(n):
            e_xt_gap = self.expectation_at(t) - self.e_x0
            by_x: Dict[Fraction, Fraction] = defaultdict(Fraction)
            for i in range(self.num_outcomes):
                x = self.values[i][t]
                by_x[x] += self.weights[i] * (self.values[i][t + 1] - self.values[i][t])

            # Singletons
            for x in sorted(by_x):
                tau = tuple(
                    t + 1 if self.values[i][t] == x else t
                    for i in range(self.num_outcomes)
                )
                singleton_results.append(
                    self.evaluate_stopping_time(tau, label=f"probe(t={t},X={x})")
                )

            # Optimal positive & negative subsets A subset V_t
            pos_set = {x for x, c in by_x.items() if c > 0}
            neg_set = {x for x, c in by_x.items() if c < 0}
            for tag, aset in [("pos", pos_set), ("neg", neg_set)]:
                tau = tuple(
                    t + 1 if self.values[i][t] in aset else t
                    for i in range(self.num_outcomes)
                )
                res = self.evaluate_stopping_time(
                    tau, label=f"probe_subset(t={t},{tag}={sorted(aset)})"
                )
                if best_subset_res is None or res.abs_gap > best_subset_res.abs_gap:
                    best_subset_res = res

        const_res = self.evaluate_constant_times()
        if best_subset_res is None or const_res["max_abs_gap"] > best_subset_res.abs_gap:
            best_subset_res = const_res["best"]
        best_singleton = max(
            singleton_results + const_res["all"], key=lambda r: r.abs_gap
        )
        return {
            "singleton_max_abs_gap": best_singleton.abs_gap,
            "singleton_best": best_singleton,
            "subset_max_abs_gap": best_subset_res.abs_gap,
            "subset_best": best_subset_res,
            "markov_conditional_drifts": self.markov_conditional_drifts(),
        }

    def evaluate_space_time_markov_hitting_times(
        self, max_states: int = 22
    ) -> Dict[str, Any]:
        """Exhaustively evaluate ALL space-time Markov hitting times
        T_A = inf{t >= 0 : (t, X_t) in A} ^ n, over all subsets A of {(t, x) : 0 <= t < n, x in V_t}.
        """
        return self.evaluate_k_memory_hitting_times(k=1, max_states=max_states)

    def evaluate_stationary_markov_hitting_times(
        self, max_values: int = 22
    ) -> Dict[str, Any]:
        """Exhaustively evaluate ALL time-homogeneous hitting times
        T_B = inf{t >= 0 : X_t in B} ^ n, over all subsets B of V_{<n}.
        (Values only appearing at terminal time t = n never affect T_B.)
        """
        n = self.horizon
        vals = sorted(
            {
                self.values[i][t]
                for i in range(self.num_outcomes)
                for t in range(n)
            }
        )
        if len(vals) > max_values:
            raise ValueError(
                f"Too many distinct pre-terminal values ({len(vals)} > {max_values}) for exhaustive enumeration."
            )
        val_to_bit = {v: 1 << idx for idx, v in enumerate(vals)}
        path_masks = [
            [val_to_bit[self.values[i][t]] for t in range(n)]
            for i in range(self.num_outcomes)
        ]

        best_res: Optional[StoppingResult] = None
        best_pos: Optional[StoppingResult] = None
        best_neg: Optional[StoppingResult] = None

        for mask in range(1 << len(vals)):
            ex = Fraction(0)
            for i in range(self.num_outcomes):
                t_hit = n
                pm = path_masks[i]
                for t in range(n):
                    if pm[t] & mask:
                        t_hit = t
                        break
                ex += self.weights[i] * self.values[i][t_hit]
            gap = ex - self.e_x0
            if best_pos is None or gap > best_pos.gap:
                tau = self._extract_stationary_tau(mask, path_masks)
                bset = [v for idx, v in enumerate(vals) if (mask >> idx) & 1]
                best_pos = self.evaluate_stopping_time(
                    tau, label=f"stationary(B={bset})"
                )
            if best_neg is None or gap < best_neg.gap:
                tau = self._extract_stationary_tau(mask, path_masks)
                bset = [v for idx, v in enumerate(vals) if (mask >> idx) & 1]
                best_neg = self.evaluate_stopping_time(
                    tau, label=f"stationary(B={bset})"
                )

        assert best_pos is not None and best_neg is not None
        best_res = best_pos if best_pos.abs_gap >= best_neg.abs_gap else best_neg
        return {
            "max_abs_gap": best_res.abs_gap,
            "best": best_res,
            "best_pos": best_pos,
            "best_neg": best_neg,
            "num_subsets": 1 << len(vals),
        }

    def _extract_stationary_tau(
        self, mask: int, path_masks: List[List[int]]
    ) -> Tuple[int, ...]:
        n = self.horizon
        tau = []
        for i in range(self.num_outcomes):
            t_hit = n
            pm = path_masks[i]
            for t in range(n):
                if pm[t] & mask:
                    t_hit = t
                    break
            tau.append(t_hit)
        return tuple(tau)

    def evaluate_k_memory_hitting_times(
        self, k: int, max_states: int = 22
    ) -> Dict[str, Any]:
        """Exhaustively evaluate ALL k-step memory hitting times:
        T_A = inf{t >= 0 : (t, X_{max(0,t-k+1)}, ..., X_t) in A} ^ n.

        For k=1 this is the exact class of space-time Markov hitting times.
        Note: At t=0, if X_0 is deterministic, stopping at t=0 gives E[X_0] (gap 0),
        so when checking all subsets we include t=0 states as well for complete rigor.
        """
        if k < 1:
            raise ValueError("k must be >= 1.")
        n = self.horizon

        def state_at(i: int, t: int) -> Tuple[Any, ...]:
            start = max(0, t - k + 1)
            return (t,) + tuple(self.values[i][start : t + 1])

        # Collect all reachable (t, window) states for t = 0, ..., n-1
        states: List[Tuple[Any, ...]] = []
        state_to_idx: Dict[Tuple[Any, ...], int] = {}
        path_state_idx: List[List[int]] = []
        for i in range(self.num_outcomes):
            row = []
            for t in range(n):
                st = state_at(i, t)
                if st not in state_to_idx:
                    state_to_idx[st] = len(states)
                    states.append(st)
                row.append(state_to_idx[st])
            path_state_idx.append(row)

        num_states = len(states)
        if num_states > max_states:
            raise ValueError(
                f"k={k} memory has {num_states} space-time states (> max_states={max_states})."
            )

        # Bitmask speed-up with exact Fraction arithmetic
        path_bits = [[1 << idx for idx in row] for row in path_state_idx]

        # Optimization: if all paths share the same state at t=0, stopping at t=0 always yields X_0.
        best_pos_gap: Optional[Fraction] = None
        best_pos_mask = 0
        best_neg_gap: Optional[Fraction] = None
        best_neg_mask = 0

        for mask in range(1 << num_states):
            ex = Fraction(0)
            for i in range(self.num_outcomes):
                t_hit = n
                pb = path_bits[i]
                for t in range(n):
                    if pb[t] & mask:
                        t_hit = t
                        break
                ex += self.weights[i] * self.values[i][t_hit]
            gap = ex - self.e_x0
            if best_pos_gap is None or gap > best_pos_gap:
                best_pos_gap = gap
                best_pos_mask = mask
            if best_neg_gap is None or gap < best_neg_gap:
                best_neg_gap = gap
                best_neg_mask = mask

        def decode(mask: int) -> StoppingResult:
            tau = []
            for i in range(self.num_outcomes):
                t_hit = n
                pb = path_bits[i]
                for t in range(n):
                    if pb[t] & mask:
                        t_hit = t
                        break
                tau.append(t_hit)
            aset = [states[j] for j in range(num_states) if (mask >> j) & 1]
            return self.evaluate_stopping_time(
                tau, label=f"mem{k}(A_size={len(aset)},A={aset})"
            )

        best_pos = decode(best_pos_mask)
        best_neg = decode(best_neg_mask)
        best = best_pos if best_pos.abs_gap >= best_neg.abs_gap else best_neg
        return {
            "k": k,
            "num_states": num_states,
            "num_subsets": 1 << num_states,
            "max_abs_gap": best.abs_gap,
            "best": best,
            "best_pos": best_pos,
            "best_neg": best_neg,
        }

    def evaluate_k_memory_one_step_probes(self, k: int) -> Dict[str, Any]:
        """Evaluate all k-step memory one-step probes and check E[Delta_t | X_{t-k+1:t}]."""
        if k < 1:
            raise ValueError("k must be >= 1.")
        n = self.horizon
        cond_drifts: Dict[Tuple[Any, ...], Fraction] = {}
        best_subset_res: Optional[StoppingResult] = None
        for t in range(n):
            start = max(0, t - k + 1)
            groups: Dict[Tuple[Fraction, ...], List[int]] = defaultdict(list)
            for i in range(self.num_outcomes):
                key = tuple(self.values[i][start : t + 1])
                groups[key].append(i)
            contribs: Dict[Tuple[Fraction, ...], Fraction] = {}
            for key, idxs in groups.items():
                p = sum((self.weights[i] for i in idxs), Fraction(0))
                num = sum(
                    (
                        self.weights[i] * (self.values[i][t + 1] - self.values[i][t])
                        for i in idxs
                    ),
                    Fraction(0),
                )
                cond_drifts[(t,) + key] = num / p
                contribs[key] = num

            for tag, pred in [
                ("pos", lambda c: c > 0),
                ("neg", lambda c: c < 0),
            ]:
                aset = {key for key, c in contribs.items() if pred(c)}
                tau = tuple(
                    t + 1
                    if tuple(self.values[i][start : t + 1]) in aset
                    else t
                    for i in range(self.num_outcomes)
                )
                res = self.evaluate_stopping_time(
                    tau, label=f"k{k}_probe(t={t},{tag})"
                )
                if best_subset_res is None or res.abs_gap > best_subset_res.abs_gap:
                    best_subset_res = res

        const_res = self.evaluate_constant_times()
        if best_subset_res is None or const_res["max_abs_gap"] > best_subset_res.abs_gap:
            best_subset_res = const_res["best"]
        return {
            "k": k,
            "max_abs_gap": best_subset_res.abs_gap,
            "best": best_subset_res,
            "cond_drifts": cond_drifts,
        }

    def evaluate_partition_checklist(
        self,
        partitions: Sequence[Sequence[Set[int]]],
    ) -> Dict[str, Any]:
        """Evaluate the one-step probe checklist for a given sequence of F_t-measurable partitions.

        `partitions[t]` (for t = 0, ..., n-1) is a collection of subsets B subset {0, ..., N-1}
        (each B must be F_t-measurable).
        Checklist T_0 = {const_t : 0 <= t <= n} U {tau_{t, B} : 0 <= t < n, B in partitions[t]}.
        """
        if len(partitions) != self.horizon:
            raise ValueError("partitions must have length equal to horizon n.")
        checklist_results: List[StoppingResult] = []
        # Constant times
        for t in range(self.horizon + 1):
            checklist_results.append(
                self.evaluate_stopping_time([t] * self.num_outcomes, label=f"const({t})")
            )
        # One-step probes
        max_cell_drift = Fraction(0)
        for t in range(self.horizon):
            for idx_b, cell in enumerate(partitions[t]):
                tau = [
                    t + 1 if i in cell else t for i in range(self.num_outcomes)
                ]
                res = self.evaluate_stopping_time(
                    tau, label=f"probe(t={t},cell={idx_b})", verify_adapted=True
                )
                checklist_results.append(res)
                cell_drift = abs(
                    sum(
                        (
                            self.weights[i]
                            * (self.values[i][t + 1] - self.values[i][t])
                            for i in cell
                        ),
                        Fraction(0),
                    )
                )
                if cell_drift > max_cell_drift:
                    max_cell_drift = cell_drift

        best = max(checklist_results, key=lambda r: r.abs_gap)
        return {
            "checklist_size": len(checklist_results),
            "max_abs_gap": best.abs_gap,
            "best": best,
            "max_cell_drift": max_cell_drift,
            "all": checklist_results,
        }

    # ------------------------------------------------------------------
    # Distance to the Set of True Martingales (Exact LP via HiGHS)
    # ------------------------------------------------------------------

    def distance_to_martingales(
        self,
        metric: str = "l1_sup",
        fix_m0: bool = False,
    ) -> Dict[str, Any]:
        """Compute inf_{M true F-martingale} dist(X, M) on the same filtered probability space.

        Since any F-martingale M_0, ..., M_n is uniquely determined by its terminal values
        m = (M_n(a))_{a in F_n} via M_t(h) = E[M_n | F_t](h), this is an exact linear program.

        Supported metrics:
        - 'l1_sup':  inf_M E[max_{0 <= t <= n} |X_t - M_t|]
        - 'l1_sum':  inf_M sum_{t=0}^n E[|X_t - M_t|]
        - 'l1_max':  inf_M max_{0 <= t <= n} E[|X_t - M_t|]
        - 'linf':    inf_M max_{omega, t} |X_t(omega) - M_t(omega)|
        """
        n = self.horizon
        term_atoms = list(self.atoms[n].keys())
        num_term = len(term_atoms)
        term_idx = {a: j for j, a in enumerate(term_atoms)}
        term_probs = np.array([float(self.atom_probs[n][a]) for a in term_atoms])

        # Build matrix E_cond[(t, atom_key)] -> row vector r of length num_term
        # such that M_t(atom) = r @ m_terminal.
        atom_list: List[Tuple[int, Tuple[Hashable, ...]]] = []
        atom_rows: List[np.ndarray] = []
        atom_x_float: List[float] = []
        atom_p_float: List[float] = []
        atom_pos: Dict[Tuple[int, Tuple[Hashable, ...]], int] = {}

        for t in range(n + 1):
            for a_key, idxs in self.atoms[t].items():
                row = np.zeros(num_term, dtype=float)
                p_a = float(self.atom_probs[t][a_key])
                # Collect terminal atoms descending from a_key
                desc_terms = {self.outcome_atoms[i][n] for i in idxs}
                for ta in desc_terms:
                    j = term_idx[ta]
                    row[j] = term_probs[j] / p_a
                atom_pos[(t, a_key)] = len(atom_list)
                atom_list.append((t, a_key))
                atom_rows.append(row)
                atom_x_float.append(float(self.atom_x[t][a_key]))
                atom_p_float.append(p_a)

        num_atoms = len(atom_list)

        # Optional equality constraint M_0(a) = X_0(a)
        A_eq_list = []
        b_eq_list = []
        if fix_m0:
            for a_key in self.atoms[0]:
                idx = atom_pos[(0, a_key)]
                A_eq_list.append(atom_rows[idx])
                b_eq_list.append(atom_x_float[idx])

        if metric == "l1_sup":
            # Variables: [m (num_term), u (num_term)]
            # Minimize sum_j term_probs[j] * u_j
            # s.t. for each terminal atom j and each t=0..n (with ancestor atom a_t(j)):
            #      (r_{a_t} @ m) - u_j <= X_t(a_t)
            #     -(r_{a_t} @ m) - u_j <= -X_t(a_t)
            n_vars = 2 * num_term
            c = np.zeros(n_vars)
            c[num_term:] = term_probs

            A_ub = []
            b_ub = []
            for j, ta in enumerate(term_atoms):
                for t in range(n + 1):
                    anc = ta[: t + 1]
                    pos = atom_pos[(t, anc)]
                    r = atom_rows[pos]
                    xval = atom_x_float[pos]

                    row1 = np.zeros(n_vars)
                    row1[:num_term] = r
                    row1[num_term + j] = -1.0
                    A_ub.append(row1)
                    b_ub.append(xval)

                    row2 = np.zeros(n_vars)
                    row2[:num_term] = -r
                    row2[num_term + j] = -1.0
                    A_ub.append(row2)
                    b_ub.append(-xval)

            bounds = [(None, None)] * num_term + [(0.0, None)] * num_term
            A_eq = (
                np.hstack([np.array(A_eq_list), np.zeros((len(A_eq_list), num_term))])
                if A_eq_list
                else None
            )
            b_eq = np.array(b_eq_list) if b_eq_list else None

        elif metric == "l1_sum":
            # Variables: [m (num_term), d (num_atoms)]
            # Minimize sum_{a} p(a) * d_a
            # s.t. |r_a @ m - X(a)| <= d_a
            n_vars = num_term + num_atoms
            c = np.zeros(n_vars)
            c[num_term:] = np.array(atom_p_float)

            A_ub = []
            b_ub = []
            for pos in range(num_atoms):
                r = atom_rows[pos]
                xval = atom_x_float[pos]

                row1 = np.zeros(n_vars)
                row1[:num_term] = r
                row1[num_term + pos] = -1.0
                A_ub.append(row1)
                b_ub.append(xval)

                row2 = np.zeros(n_vars)
                row2[:num_term] = -r
                row2[num_term + pos] = -1.0
                A_ub.append(row2)
                b_ub.append(-xval)

            bounds = [(None, None)] * num_term + [(0.0, None)] * num_atoms
            A_eq = (
                np.hstack([np.array(A_eq_list), np.zeros((len(A_eq_list), num_atoms))])
                if A_eq_list
                else None
            )
            b_eq = np.array(b_eq_list) if b_eq_list else None

        elif metric == "l1_max":
            # Variables: [m (num_term), d (num_atoms), z (1)]
            # Minimize z s.t. |r_a @ m - X(a)| <= d_a, sum_{a at t} p(a) d_a <= z
            n_vars = num_term + num_atoms + 1
            c = np.zeros(n_vars)
            c[-1] = 1.0

            A_ub = []
            b_ub = []
            for pos in range(num_atoms):
                r = atom_rows[pos]
                xval = atom_x_float[pos]
                row1 = np.zeros(n_vars)
                row1[:num_term] = r
                row1[num_term + pos] = -1.0
                A_ub.append(row1)
                b_ub.append(xval)

                row2 = np.zeros(n_vars)
                row2[:num_term] = -r
                row2[num_term + pos] = -1.0
                A_ub.append(row2)
                b_ub.append(-xval)

            for t in range(n + 1):
                row_t = np.zeros(n_vars)
                for a_key in self.atoms[t]:
                    pos = atom_pos[(t, a_key)]
                    row_t[num_term + pos] = atom_p_float[pos]
                row_t[-1] = -1.0
                A_ub.append(row_t)
                b_ub.append(0.0)

            bounds = [(None, None)] * num_term + [(0.0, None)] * (num_atoms + 1)
            A_eq = (
                np.hstack(
                    [np.array(A_eq_list), np.zeros((len(A_eq_list), num_atoms + 1))]
                )
                if A_eq_list
                else None
            )
            b_eq = np.array(b_eq_list) if b_eq_list else None

        elif metric == "linf":
            # Variables: [m (num_term), z (1)]
            # Minimize z s.t. |r_a @ m - X(a)| <= z for all atoms a
            n_vars = num_term + 1
            c = np.zeros(n_vars)
            c[-1] = 1.0

            A_ub = []
            b_ub = []
            for pos in range(num_atoms):
                r = atom_rows[pos]
                xval = atom_x_float[pos]
                row1 = np.zeros(n_vars)
                row1[:num_term] = r
                row1[-1] = -1.0
                A_ub.append(row1)
                b_ub.append(xval)

                row2 = np.zeros(n_vars)
                row2[:num_term] = -r
                row2[-1] = -1.0
                A_ub.append(row2)
                b_ub.append(-xval)

            bounds = [(None, None)] * num_term + [(0.0, None)]
            A_eq = (
                np.hstack([np.array(A_eq_list), np.zeros((len(A_eq_list), 1))])
                if A_eq_list
                else None
            )
            b_eq = np.array(b_eq_list) if b_eq_list else None

        else:
            raise ValueError(f"Unknown metric: {metric}")

        A_ub_arr = np.array(A_ub, dtype=float)
        b_ub_arr = np.array(b_ub, dtype=float)
        res = linprog(
            c,
            A_ub=A_ub_arr,
            b_ub=b_ub_arr,
            A_eq=A_eq,
            b_eq=b_eq,
            bounds=bounds,
            method="highs",
        )
        if not res.success:
            raise RuntimeError(f"LP failed for metric {metric}: {res.message}")

        # Verify primal feasibility, strong duality, and dual feasibility
        primal_val = float(c @ res.x)
        primal_ub_viol = float(np.max(np.maximum(0.0, A_ub_arr @ res.x - b_ub_arr)))
        primal_eq_viol = (
            float(np.max(np.abs(A_eq @ res.x - b_eq))) if A_eq is not None else 0.0
        )

        y_ub = np.asarray(res.ineqlin.marginals, dtype=float)
        dual_val = float(b_ub_arr @ y_ub)
        dual_lhs = A_ub_arr.T @ y_ub
        if A_eq is not None and b_eq is not None:
            y_eq = np.asarray(res.eqlin.marginals, dtype=float)
            dual_val += float(b_eq @ y_eq)
            dual_lhs = dual_lhs + A_eq.T @ y_eq

        # Dual feasibility: y_ub <= 0, dual_lhs == c on free vars (0..num_term-1),
        # dual_lhs <= c on nonnegative vars (num_term..)
        dual_sign_viol = float(np.max(np.maximum(0.0, y_ub)))
        dual_free_viol = float(np.max(np.abs(dual_lhs[:num_term] - c[:num_term])))
        dual_nonneg_viol = (
            float(np.max(np.maximum(0.0, dual_lhs[num_term:] - c[num_term:])))
            if len(c) > num_term
            else 0.0
        )
        duality_gap = abs(primal_val - dual_val)

        m_term = res.x[:num_term]
        # Reconstruct full martingale values M_t(atom) and verify martingale property
        m_atoms: List[Dict[Tuple[Hashable, ...], float]] = [{} for _ in range(n + 1)]
        for pos, (t, a_key) in enumerate(atom_list):
            m_atoms[t][a_key] = float(atom_rows[pos] @ m_term)

        max_mart_resid = 0.0
        for t in range(n):
            for atom in self.atoms[t]:
                p_parent = float(self.atom_probs[t][atom])
                exp_next = sum(
                    (float(self.atom_probs[t + 1][ch]) / p_parent) * m_atoms[t + 1][ch]
                    for ch in self.children[t][atom]
                )
                resid = abs(exp_next - m_atoms[t][atom])
                if resid > max_mart_resid:
                    max_mart_resid = resid

        tol = 1e-8
        if (
            primal_ub_viol > tol
            or primal_eq_viol > tol
            or dual_sign_viol > tol
            or dual_free_viol > tol
            or dual_nonneg_viol > tol
            or duality_gap > tol
            or max_mart_resid > tol
        ):
            raise RuntimeError(
                f"LP verification failed for {metric}: "
                f"primal_viol=({primal_ub_viol:.2e},{primal_eq_viol:.2e}), "
                f"dual_viol=({dual_sign_viol:.2e},{dual_free_viol:.2e},{dual_nonneg_viol:.2e}), "
                f"duality_gap={duality_gap:.2e}, mart_resid={max_mart_resid:.2e}"
            )

        return {
            "metric": metric,
            "fix_m0": fix_m0,
            "distance": primal_val,
            "dual_value": dual_val,
            "duality_gap": duality_gap,
            "max_martingale_residual": max_mart_resid,
            "distance_approx_frac": Fraction(primal_val).limit_denominator(10**6),
            "m_terminal": {ta: float(m_term[j]) for j, ta in enumerate(term_atoms)},
            "m_atoms": m_atoms,
        }


# ==============================================================================
# Fast Floating-Point / NumPy Markov & Trajectory Engine (for scaling benchmarks)
# ==============================================================================


class FastMarkovGridProcess:
    """Fast NumPy representation of a discrete-time Markov chain on a finite state grid.

    Supports exact DP Snell envelope, one-step checklist verification,
    Monte Carlo trajectory sampling, empirical Snell DP, and martingale patching
    at scale (e.g., n = 10..200, M = 10..200).
    """

    def __init__(
        self,
        state_values: np.ndarray,  # shape (M,)
        init_dist: np.ndarray,  # shape (M,)
        transitions: np.ndarray,  # shape (n, M, M): transitions[t, i, j] = P(S_{t+1}=j | S_t=i)
    ) -> None:
        self.state_values = np.asarray(state_values, dtype=float)
        self.init_dist = np.asarray(init_dist, dtype=float)
        self.transitions = np.asarray(transitions, dtype=float)
        self.horizon = self.transitions.shape[0]
        self.num_states = self.state_values.shape[0]

        # Precompute marginal state distributions mu[t, s] = P(S_t = s)
        self.marginals = np.zeros((self.horizon + 1, self.num_states), dtype=float)
        self.marginals[0] = self.init_dist
        for t in range(self.horizon):
            self.marginals[t + 1] = self.marginals[t] @ self.transitions[t]
        self.e_x0 = float(self.init_dist @ self.state_values)

    def snell_dp(self) -> Dict[str, Any]:
        """Exact O(n * M^2) Snell envelope DP for both upper and lower envelopes."""
        n, M = self.horizon, self.num_states
        v = self.state_values
        U = np.zeros((n + 1, M), dtype=float)
        L = np.zeros((n + 1, M), dtype=float)
        stop_u = np.zeros((n + 1, M), dtype=bool)
        stop_l = np.zeros((n + 1, M), dtype=bool)

        U[n] = v
        L[n] = v
        stop_u[n] = True
        stop_l[n] = True

        for t in range(n - 1, -1, -1):
            cont_u = self.transitions[t] @ U[t + 1]
            cont_l = self.transitions[t] @ L[t + 1]
            stop_u[t] = v >= cont_u
            stop_l[t] = v <= cont_l
            U[t] = np.maximum(v, cont_u)
            L[t] = np.minimum(v, cont_l)

        sup_val = float(self.init_dist @ U[0])
        inf_val = float(self.init_dist @ L[0])
        return {
            "e_x0": self.e_x0,
            "sup_val": sup_val,
            "inf_val": inf_val,
            "sup_gap": sup_val - self.e_x0,
            "inf_gap": self.e_x0 - inf_val,
            "max_abs_gap": max(sup_val - self.e_x0, self.e_x0 - inf_val),
            "stop_u": stop_u,
            "stop_l": stop_l,
            "U": U,
            "L": L,
        }

    def checklist_violation(self) -> Dict[str, Any]:
        """Compute exact violation on the O(n * M) one-step state-probe checklist:
        {const_t} U {tau_{t, {s}} : 0 <= t < n, 0 <= s < M}.
        """
        n, M = self.horizon, self.num_states
        v = self.state_values
        const_gaps = np.array(
            [float(self.marginals[t] @ v) - self.e_x0 for t in range(n + 1)]
        )
        # Cell drifts: c[t, s] = P(S_t=s) * E[X_{t+1} - X_t | S_t=s]
        cell_drifts = np.zeros((n, M), dtype=float)
        probe_gaps = np.zeros((n, M), dtype=float)
        for t in range(n):
            exp_next = self.transitions[t] @ v
            drift = exp_next - v
            cell_drifts[t] = self.marginals[t] * drift
            probe_gaps[t] = const_gaps[t] + cell_drifts[t]

        max_const = float(np.max(np.abs(const_gaps)))
        max_probe = float(np.max(np.abs(probe_gaps)))
        max_checklist = max(max_const, max_probe)
        d1 = float(np.sum(np.abs(cell_drifts)))
        return {
            "checklist_size": (n + 1) + n * M,
            "max_const_gap": max_const,
            "max_probe_gap": max_probe,
            "max_checklist_gap": max_checklist,
            "predictable_l1_drift": d1,
            "cell_drifts": cell_drifts,
        }

    def sample_trajectories(
        self, num_samples: int, rng: Optional[np.random.Generator] = None
    ) -> Tuple[np.ndarray, np.ndarray]:
        """Sample (states, values) arrays of shape (num_samples, n+1)."""
        if rng is None:
            rng = np.random.default_rng(0)
        n, M = self.horizon, self.num_states
        states = np.empty((num_samples, n + 1), dtype=np.int32)
        states[:, 0] = rng.choice(M, size=num_samples, p=self.init_dist)
        for t in range(n):
            # Group by current state for fast vectorized sampling
            cur = states[:, t]
            nxt = np.empty(num_samples, dtype=np.int32)
            for s in range(M):
                mask = cur == s
                cnt = int(np.sum(mask))
                if cnt > 0:
                    nxt[mask] = rng.choice(M, size=cnt, p=self.transitions[t, s])
            states[:, t + 1] = nxt
        vals = self.state_values[states]
        return states, vals

    def evaluate_policy(self, stop_mask: np.ndarray) -> float:
        """Exact E[X_T] for a Markov stopping policy stop_mask[t, s] in {True, False}."""
        n, M = self.horizon, self.num_states
        v = self.state_values
        val = v.copy()
        for t in range(n - 1, -1, -1):
            cont = self.transitions[t] @ val
            val = np.where(stop_mask[t], v, cont)
        return float(self.init_dist @ val)


def evaluate_policy_on_trajectories(
    states: np.ndarray,
    values: np.ndarray,
    stop_mask: np.ndarray,
) -> float:
    """Out-of-sample (or sample) evaluation of a space-time stopping policy
    stop_mask[t, s] in {True, False} on trajectories (states, values) of shape (N, n+1).
    """
    num_samples, n_plus_1 = states.shape
    n = n_plus_1 - 1
    stopped_vals = values[:, n].copy()
    already_stopped = np.zeros(num_samples, dtype=bool)
    for t in range(n):
        hit = (~already_stopped) & stop_mask[t, states[:, t]]
        stopped_vals[hit] = values[hit, t]
        already_stopped |= hit
    return float(np.mean(stopped_vals))


def empirical_snell_from_trajectories(
    states: np.ndarray,
    values: np.ndarray,
    num_states: int,
) -> Dict[str, Any]:
    """Fit empirical time-indexed Markov model from sampled trajectories and run Snell DP.

    Tracks time-indexed bin means state_vals[t, s] so values may vary with time t.
    Returns upper/lower stopping masks (stop_u, stop_l) suitable for unbiased
    out-of-sample evaluation via `evaluate_policy_on_trajectories` or `FastMarkovGridProcess.evaluate_policy`.
    """
    num_samples, n_plus_1 = states.shape
    n = n_plus_1 - 1
    M = num_states

    # Estimate time-indexed state mean values V[t, s] = E_hat[X_t | S_t = s]
    state_vals = np.zeros((n + 1, M), dtype=float)
    global_state_mean = np.zeros(M, dtype=float)
    for s in range(M):
        mask_all = states == s
        if np.any(mask_all):
            global_state_mean[s] = float(np.mean(values[mask_all]))
    for t in range(n + 1):
        for s in range(M):
            mask = states[:, t] == s
            if np.any(mask):
                state_vals[t, s] = float(np.mean(values[mask, t]))
            else:
                state_vals[t, s] = global_state_mean[s]

    init_counts = np.bincount(states[:, 0], minlength=M).astype(float)
    init_dist = init_counts / num_samples

    transitions = np.zeros((n, M, M), dtype=float)
    for t in range(n):
        s_cur = states[:, t]
        s_nxt = states[:, t + 1]
        np.add.at(transitions[t], (s_cur, s_nxt), 1.0)
        row_sums = transitions[t].sum(axis=1, keepdims=True)
        zero_rows = row_sums[:, 0] == 0
        transitions[t] = np.divide(
            transitions[t],
            np.where(row_sums > 0, row_sums, 1.0),
        )
        for s in np.where(zero_rows)[0]:
            transitions[t, s, s] = 1.0

    # Time-indexed Snell DP
    U = np.zeros((n + 1, M), dtype=float)
    L = np.zeros((n + 1, M), dtype=float)
    stop_u = np.zeros((n + 1, M), dtype=bool)
    stop_l = np.zeros((n + 1, M), dtype=bool)
    U[n] = state_vals[n]
    L[n] = state_vals[n]
    stop_u[n] = True
    stop_l[n] = True
    for t in range(n - 1, -1, -1):
        cont_u = transitions[t] @ U[t + 1]
        cont_l = transitions[t] @ L[t + 1]
        stop_u[t] = state_vals[t] >= cont_u
        stop_l[t] = state_vals[t] <= cont_l
        U[t] = np.maximum(state_vals[t], cont_u)
        L[t] = np.minimum(state_vals[t], cont_l)

    e_x0 = float(init_dist @ state_vals[0])
    sup_val = float(init_dist @ U[0])
    inf_val = float(init_dist @ L[0])
    return {
        "e_x0": e_x0,
        "sup_val": sup_val,
        "inf_val": inf_val,
        "sup_gap": sup_val - e_x0,
        "inf_gap": e_x0 - inf_val,
        "max_abs_gap": max(sup_val - e_x0, e_x0 - inf_val),
        "stop_u": stop_u,
        "stop_l": stop_l,
        "state_vals": state_vals,
        "transitions": transitions,
        "init_dist": init_dist,
    }


def nullspace_fooling_process(
    horizon: int,
    checklist_taus: Sequence[Sequence[int]],
    step_size: NumberLike = 0,
    scale_to_unit_interval: bool = True,
) -> Dict[str, Any]:
    """Given horizon n and any family F of stopping times on the binary tree {-1, +1}^n
    with |F| < 2^n - 1 (or < 2^{n-1} at depth n-1), compute an EXACT rational non-zero
    drift vector in the nullspace so that E[X_T - X_0] == 0 for every T in F,
    while sup_T |E[X_T] - E[X_0]| > 0.
    """
    import sympy as sp

    # Enumerate all 2^n - 1 non-leaf nodes h = (b_1, ..., b_t), 0 <= t < n.
    nodes: List[Tuple[int, ...]] = []
    for t in range(horizon):
        for bits in itertools.product((-1, 1), repeat=t):
            nodes.append(bits)
    node_idx = {h: idx for idx, h in enumerate(nodes)}
    all_paths = list(itertools.product((-1, 1), repeat=horizon))

    # Verify stopping-time lengths
    for tau in checklist_taus:
        if len(tau) != len(all_paths):
            raise ValueError(f"Expected tau of length {len(all_paths)}, got {len(tau)}.")

    # Build exact rational constraint matrix A of shape (|F|, 2^n - 1):
    # (A d)_k = E[X_{tau_k} - X_0] = sum_{h} 2^{-|h|} 1_{tau_k > |h|}(h) d(h)
    rows = []
    for tau in checklist_taus:
        # Map each node h to whether tau > |h| on paths extending h
        row = [sp.Rational(0)] * len(nodes)
        for p_idx, bits in enumerate(all_paths):
            t_stop = tau[p_idx]
            for t in range(min(t_stop, horizon)):
                row[node_idx[bits[:t]]] += sp.Rational(1, 2**horizon)
        rows.append(row)

    M = sp.Matrix(rows) if rows else sp.zeros(0, len(nodes))
    ns = M.nullspace()
    if not ns:
        raise ValueError("Nullspace is trivial; checklist spans all drifts.")

    vec = ns[0]
    drifts_raw = {
        nodes[j]: Fraction(int(vec[j].p), int(vec[j].q))
        for j in range(len(nodes))
        if vec[j] != 0
    }
    proc = DiscreteProcess.from_binary_drifts(
        horizon=horizon,
        x0=0,
        step_size=step_size,
        drifts=drifts_raw,
        use_bits_as_filtration=True,
        name="nullspace_fooler",
    )
    if scale_to_unit_interval:
        lo, hi = proc.value_bounds()
        m_abs = max(abs(lo), abs(hi))
        if m_abs > 0:
            drifts_scaled = {k: v / m_abs for k, v in drifts_raw.items()}
            proc = DiscreteProcess.from_binary_drifts(
                horizon=horizon,
                x0=0,
                step_size=to_frac(step_size) / m_abs,
                drifts=drifts_scaled,
                use_bits_as_filtration=True,
                name="nullspace_fooler_unit",
            )
            drifts_raw = drifts_scaled

    # Independently check every tau in checklist_taus gives EXACT 0
    checklist_gaps = [
        proc.evaluate_stopping_time(tau, verify_adapted=True).gap
        for tau in checklist_taus
    ]
    snell = proc.snell_envelope()
    return {
        "process": proc,
        "drifts": drifts_raw,
        "nullspace_dim": len(ns),
        "checklist_gaps": checklist_gaps,
        "snell": snell,
    }
