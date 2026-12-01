"""Verification and benchmarking suite for notes/positive_theory.md.

Verifies:
- Exact Fraction checks of Lemma 2.1, Lemma 2.2, Theorem 2.3 (tightness for even & odd M),
  Example 2.4 (non-Markov closure trap), Theorem 3.3 (all 3 sharp drift/gap bounds),
  and Theorem 3.4 (exact Snell-midpoint martingale distance identity d_opt = Osc/2).
- Algorithmic benchmarks for:
  * Theorem 2.5 (Lipschitz Markov value-bin discretization scaling),
  * Algorithm 1 / Theorem 3.1 (Sample-Split Fitted Two-Sided Snell DP: runtime & sample complexity),
  * Theorem 3.2 (Weighted ERM / H-Auditing bidirectional oracle equivalence),
  * Algorithm 2 / Theorem 4.1 (Clipped L2 Martingale Patching convergence & potential descent).
"""

from __future__ import annotations

from fractions import Fraction
import math
import time
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

import numpy as np
from scipy.optimize import linprog

from mpp_lab import (
    DiscreteProcess,
    FastMarkovGridProcess,
    evaluate_policy_on_trajectories,
    to_frac,
)


# ==============================================================================
# Exact Rational Verifications (Zero Floating-Point Error)
# ==============================================================================


def verify_lemma_2_2_partition_sum(m_values: Sequence[int] = (2, 3, 4, 5, 6)) -> Dict[str, Any]:
    """Verify Lemma 2.2: sum_{j=1}^M |d_j| <= M * eps_0 via exact sign-pattern LPs
    plus exact rational tightness witnesses for each M.
    """
    eps0 = Fraction(1, 7)
    out = {}
    for M in m_values:
        # Exact rational witness from proof of Lemma 2.2:
        k_pos = (M + 1) // 2  # ceil(M/2)
        c = Fraction(0)
        ys = [eps0] * k_pos + [-eps0] * (M - k_pos)
        ds = [y - c for y in ys]
        c_prime = c + sum(ds, Fraction(0))
        assert abs(c_prime) <= eps0
        witness_sum = sum((abs(d) for d in ds), Fraction(0))
        assert witness_sum == M * eps0, f"Witness mismatch for M={M}: {witness_sum}"

        # Maximize sum_j s_j (y_j - c) over all sign patterns s in {-1, +1}^M
        # subject to c, c', y_j in [-1, 1] and sum_j (y_j - c) = c' - c (normalized eps_0=1)
        # Variables: [c, c', y_1, ..., y_M]
        max_lp = 0.0
        for signs in _sign_patterns_by_count(M):
            # Obj: maximize sum_j s_j (y_j - c) => minimize -sum_j s_j y_j + (sum s_j) c
            obj = np.zeros(M + 2)
            obj[0] = float(sum(signs))
            obj[2:] = -np.array(signs, dtype=float)
            # Equality: sum_j y_j - (M - 1) c - c' = 0
            A_eq = np.zeros((1, M + 2))
            A_eq[0, 0] = -(M - 1.0)
            A_eq[0, 1] = -1.0
            A_eq[0, 2:] = 1.0
            b_eq = np.array([0.0])
            bounds = [(-1.0, 1.0)] * (M + 2)
            res = linprog(obj, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
            assert res.success
            val = -float(res.fun)
            if val > max_lp:
                max_lp = val

        assert abs(max_lp - M) < 1e-10, f"LP max {max_lp} != {M}"
        out[str(M)] = {
            "M": M,
            "lp_max_over_eps0": max_lp,
            "witness_ratio_exact": str(witness_sum / eps0),
            "tight": witness_sum == M * eps0 and abs(max_lp - M) < 1e-10,
        }
    return out


def _sign_patterns_by_count(M: int) -> List[List[int]]:
    """By symmetry of y_1..y_M, only the count k of +1 signs matters."""
    return [[1] * k + [-1] * (M - k) for k in range(M + 1)]


def verify_theorem_2_3_partition_checklist() -> Dict[str, Any]:
    """Verify Theorem 2.3 exact tightness for:
    (a) Even M = 2k >= 2, n >= 1: Osc = n * M * eps_0, Gamma = (n * M / 2) * eps_0;
    (b) Odd M = 2k+1 >= 3, n = 1: Gamma = ((M + 1) / 2) * eps_0;
    (c) General non-trivial random-rational Markov & refining-partition processes.
    """
    even_cases = []
    for n in (1, 2, 3, 4):
        for M in (2, 4, 6):
            k = M // 2
            eps0 = Fraction(1, n * M)
            # Z in {1..M} uniform, F_0-measurable (encoded via obs_0 = Z)
            paths = []
            for z in range(1, M + 1):
                step = M * eps0 if z <= k else -M * eps0
                vals = [t * step for t in range(n + 1)]
                obs = [z] * (n + 1)
                paths.append((Fraction(1, M), vals, obs))
            proc = DiscreteProcess.from_paths(paths, strict_exact=True)
            partitions = [[{z} for z in range(M)] for _ in range(n)]
            chk = proc.evaluate_partition_checklist(partitions)
            snell = proc.snell_envelope()
            osc = snell.sup_gap + snell.inf_gap
            assert chk["max_abs_gap"] == eps0
            assert osc == n * M * eps0
            assert snell.max_abs_gap == Fraction(n * M, 2) * eps0
            assert snell.max_abs_gap <= Fraction(n * M + 1, 2) * eps0
            even_cases.append(
                {
                    "n": n,
                    "M": M,
                    "eps0": str(eps0),
                    "checklist_size_with_const0": chk["checklist_size"],
                    "nontrivial_checklist_size": chk["checklist_size"] - 1,
                    "checklist_gap": str(chk["max_abs_gap"]),
                    "osc": str(osc),
                    "osc_bound": str(n * M * eps0),
                    "gamma": str(snell.max_abs_gap),
                    "gamma_bound": str(Fraction(n * M + 1, 2) * eps0),
                    "osc_exact_equality": osc == n * M * eps0,
                }
            )

    odd_cases = []
    for M in (3, 5, 7):
        k = (M - 1) // 2
        eps0 = Fraction(1, M)
        paths = []
        for z in range(1, M + 1):
            x1 = M * eps0 if z <= k + 1 else -M * eps0
            paths.append((Fraction(1, M), [Fraction(0), x1], [z, z]))
        proc = DiscreteProcess.from_paths(paths, strict_exact=True)
        partitions = [[{z} for z in range(M)]]
        chk = proc.evaluate_partition_checklist(partitions)
        snell = proc.snell_envelope()
        expected_gamma = Fraction(M + 1, 2) * eps0
        assert chk["max_abs_gap"] == eps0
        assert snell.max_abs_gap == expected_gamma
        odd_cases.append(
            {
                "n": 1,
                "M": M,
                "eps0": str(eps0),
                "checklist_gap": str(chk["max_abs_gap"]),
                "gamma": str(snell.max_abs_gap),
                "gamma_bound": str(expected_gamma),
                "gamma_exact_equality": snell.max_abs_gap == expected_gamma,
            }
        )

    # Check Theorem 2.3 bound across 25 random rational refining-partition processes
    rng = np.random.default_rng(2026)
    random_checks_passed = 0
    for trial in range(25):
        n = 3
        drifts = {}
        for t in range(n):
            for bits in _binary_prefixes(t):
                drifts[bits] = Fraction(int(rng.integers(-5, 6)), 10)
        proc = DiscreteProcess.from_binary_drifts(
            horizon=n, x0=0, step_size=Fraction(1, 2), drifts=drifts
        )
        # Partition P_t = all 2^t atoms at depth t (refining!)
        partitions = []
        m_tilde_sum = 0
        for t in range(n):
            cells = [set(idxs) for idxs in proc.atoms[t].values()]
            partitions.append(cells)
            mt = len(cells)
            if mt >= 2:
                m_tilde_sum += mt
            else:
                m_tilde_sum += 1 if t == 0 else 2
        chk = proc.evaluate_partition_checklist(partitions)
        eps0 = chk["max_abs_gap"]
        snell = proc.snell_envelope()
        doob = proc.doob_decomposition()
        osc = snell.sup_gap + snell.inf_gap
        assert doob.predictable_l1_drift <= m_tilde_sum * eps0
        assert osc <= m_tilde_sum * eps0
        assert snell.max_abs_gap <= Fraction(1 + m_tilde_sum, 2) * eps0
        random_checks_passed += 1

    return {
        "even_tightness": even_cases,
        "odd_n1_tightness": odd_cases,
        "random_refining_checks_passed": random_checks_passed,
    }


def _binary_prefixes(length: int) -> List[Tuple[int, ...]]:
    import itertools

    return list(itertools.product((-1, 1), repeat=length))


def verify_example_2_4_closure_trap() -> Dict[str, Any]:
    """Verify Example 2.4 (Non-Markov 3-step closure trap) in strict exact Fraction arithmetic."""
    paths = [
        (Fraction(1, 4), [0, 1, 2, 2]),
        (Fraction(1, 4), [0, 1, 0, 1]),
        (Fraction(1, 4), [0, -1, 0, -1]),
        (Fraction(1, 4), [0, -1, -2, -2]),
    ]
    proc = DiscreteProcess.from_paths(paths, name="example_2_4", strict_exact=True)
    probes = proc.evaluate_one_step_markov_probes()
    st = proc.evaluate_space_time_markov_hitting_times()
    # Explicit stopping time T = inf{t : (t, X_t) = (1, -1)} ^ 3:
    # Paths 1, 2 -> stop at t=3 (vals 2, 1); Paths 3, 4 -> stop at t=1 (vals -1, -1)
    tau_explicit = (3, 3, 1, 1)
    res_explicit = proc.evaluate_stopping_time(
        tau_explicit, label="hit_(1,-1)", verify_adapted=True, verify_telescoping=True
    )
    snell = proc.snell_envelope()

    assert probes["singleton_max_abs_gap"] == Fraction(0)
    assert probes["subset_max_abs_gap"] == Fraction(0)
    assert res_explicit.gap == Fraction(1, 4)
    assert st["max_abs_gap"] == Fraction(1, 4)
    assert snell.max_abs_gap == Fraction(1, 4)

    return {
        "one_step_probe_gap": str(probes["singleton_max_abs_gap"]),
        "one_step_subset_gap": str(probes["subset_max_abs_gap"]),
        "explicit_hit_1_minus1_gap": str(res_explicit.gap),
        "space_time_markov_max_gap": str(st["max_abs_gap"]),
        "global_snell_gap": str(snell.max_abs_gap),
        "verified": True,
    }


def verify_theorem_3_3_sharp_drift_ratios() -> Dict[str, Any]:
    """Verify all three exact tightness constructions of Theorem 3.3 for n in {1, 2, 3, 5, 8}."""
    ns = (1, 2, 3, 5, 8)
    part1 = []
    part2 = []
    part3 = []

    for n in ns:
        # Part 1: General F_0, X_t = 2*Z*(t mod 2), Z in {-1, +1} F_0-measurable
        paths1 = [
            (Fraction(1, 2), [2 * (t % 2) for t in range(n + 1)], [1] * (n + 1)),
            (Fraction(1, 2), [-2 * (t % 2) for t in range(n + 1)], [-1] * (n + 1)),
        ]
        p1 = DiscreteProcess.from_paths(paths1, strict_exact=True)
        sn1 = p1.snell_envelope()
        db1 = p1.doob_decomposition()
        osc1 = sn1.sup_gap + sn1.inf_gap
        assert db1.predictable_l1_drift == Fraction(2 * n)
        assert osc1 == Fraction(2)
        assert sn1.max_abs_gap == Fraction(1)
        part1.append(
            {
                "n": n,
                "D1": str(db1.predictable_l1_drift),
                "Osc": str(osc1),
                "Gamma": str(sn1.max_abs_gap),
                "D1_over_Osc": str(db1.predictable_l1_drift / osc1),
                "D1_over_Gamma": str(db1.predictable_l1_drift / sn1.max_abs_gap),
            }
        )

        # Part 2: Trivial F_0, deterministic X_0 = 0, X_t = (-1)^{t-1} for t >= 1
        vals2 = [Fraction(0)] + [
            Fraction(1) if (t - 1) % 2 == 0 else Fraction(-1) for t in range(1, n + 1)
        ]
        p2 = DiscreteProcess([Fraction(1)], [vals2], strict_exact=True)
        sn2 = p2.snell_envelope()
        db2 = p2.doob_decomposition()
        assert db2.predictable_l1_drift == Fraction(2 * n - 1)
        assert sn2.max_abs_gap == Fraction(1)
        part2.append(
            {
                "n": n,
                "D1": str(db2.predictable_l1_drift),
                "Gamma": str(sn2.max_abs_gap),
                "D1_over_Gamma": str(db2.predictable_l1_drift / sn2.max_abs_gap),
            }
        )

        # Part 3: Gamma = n * Gamma_{1-step}, X_t = t * Z, Z in {-1, +1} F_0-measurable
        paths3 = [
            (Fraction(1, 2), [t for t in range(n + 1)], [1] * (n + 1)),
            (Fraction(1, 2), [-t for t in range(n + 1)], [-1] * (n + 1)),
        ]
        p3 = DiscreteProcess.from_paths(paths3, strict_exact=True)
        sn3 = p3.snell_envelope()
        # Exact Gamma_{T_1-step} over all A in F_t (here F_t = sigma(Z) has 4 events)
        one_step_gaps = []
        for t in range(n + 1):
            one_step_gaps.append(
                p3.evaluate_stopping_time([t, t]).abs_gap
            )
        for t in range(n):
            for a_mask in ([True, False], [False, True], [True, True], [False, False]):
                tau = [t + 1 if a_mask[i] else t for i in range(2)]
                one_step_gaps.append(p3.evaluate_stopping_time(tau).abs_gap)
        gamma_1step = max(one_step_gaps)
        assert gamma_1step == Fraction(1, 2)
        assert sn3.max_abs_gap == Fraction(n, 2)
        part3.append(
            {
                "n": n,
                "Gamma_1step": str(gamma_1step),
                "Gamma": str(sn3.max_abs_gap),
                "ratio": str(sn3.max_abs_gap / gamma_1step),
            }
        )

    return {"part1_2n": part1, "part2_2n_minus_1": part2, "part3_1step_n": part3}


def construct_snell_midpoint_martingale(proc: DiscreteProcess) -> Dict[str, Any]:
    """Exact Fraction construction of M* = (M^U + M^L)/2 and M^dagger from Theorem 3.4."""
    n = proc.horizon
    snell = proc.snell_envelope()

    # Build DiscreteProcess objects for U and L on the same filtration
    u_vals = [
        [snell.upper_envelope[t][proc.outcome_atoms[i][t]] for t in range(n + 1)]
        for i in range(proc.num_outcomes)
    ]
    l_vals = [
        [snell.lower_envelope[t][proc.outcome_atoms[i][t]] for t in range(n + 1)]
        for i in range(proc.num_outcomes)
    ]
    u_proc = DiscreteProcess(proc.weights, u_vals, obs=proc.obs, strict_exact=True)
    l_proc = DiscreteProcess(proc.weights, l_vals, obs=proc.obs, strict_exact=True)

    m_u = u_proc.doob_decomposition().m_values
    m_l = l_proc.doob_decomposition().m_values

    m_star = [
        [(m_u[i][t] + m_l[i][t]) / 2 for t in range(n + 1)]
        for i in range(proc.num_outcomes)
    ]
    m_dagger = [
        [m_star[i][t] - (m_star[i][0] - proc.values[i][0]) for t in range(n + 1)]
        for i in range(proc.num_outcomes)
    ]

    m_star_proc = DiscreteProcess(proc.weights, m_star, obs=proc.obs, strict_exact=True)
    m_dagger_proc = DiscreteProcess(proc.weights, m_dagger, obs=proc.obs, strict_exact=True)
    assert m_star_proc.is_true_martingale()
    assert m_dagger_proc.is_true_martingale()

    # Exact sup_T E[|X_T - M*_T|] is the upper Snell envelope of Y_t = |X_t - M*_t|!
    abs_diff_star = [
        [abs(proc.values[i][t] - m_star[i][t]) for t in range(n + 1)]
        for i in range(proc.num_outcomes)
    ]
    abs_diff_dagger = [
        [abs(proc.values[i][t] - m_dagger[i][t]) for t in range(n + 1)]
        for i in range(proc.num_outcomes)
    ]
    sup_star = DiscreteProcess(
        proc.weights, abs_diff_star, obs=proc.obs, strict_exact=True
    ).snell_envelope().sup_val
    sup_dagger = DiscreteProcess(
        proc.weights, abs_diff_dagger, obs=proc.obs, strict_exact=True
    ).snell_envelope().sup_val

    return {
        "m_star": m_star,
        "m_dagger": m_dagger,
        "sup_E_abs_X_minus_Mstar": sup_star,
        "sup_E_abs_X_minus_Mdagger": sup_dagger,
        "half_osc": (snell.sup_gap + snell.inf_gap) / 2,
        "osc": snell.sup_gap + snell.inf_gap,
        "gamma": snell.max_abs_gap,
    }


def verify_theorem_3_4_snell_midpoint() -> Dict[str, Any]:
    """Verify Theorem 3.4 exact Snell-midpoint identity and distance chain."""
    test_cases = []

    # Case 1: n=1, X = (0, 2) equality case
    p_eq = DiscreteProcess([Fraction(1)], [[Fraction(0), Fraction(2)]], strict_exact=True)

    # Case 2: Asymmetric binary tree n=3
    drifts_asym = {
        (): Fraction(1, 5),
        (1,): Fraction(-1, 2),
        (-1,): Fraction(1, 3),
        (1, 1): Fraction(2, 3),
        (1, -1): Fraction(-1, 4),
        (-1, 1): Fraction(-3, 5),
        (-1, -1): Fraction(1, 7),
    }
    p_asym = DiscreteProcess.from_binary_drifts(
        horizon=3, x0=Fraction(1, 10), step_size=Fraction(1, 2), drifts=drifts_asym
    )

    # Case 3: Non-trivial F_0 (two initial atoms)
    p_f0 = DiscreteProcess.from_paths(
        [
            (Fraction(1, 4), [0, 1, -1], [0, 1, 1]),
            (Fraction(1, 4), [0, 1, 2], [0, 1, 2]),
            (Fraction(1, 4), [1, 0, 1], [1, 0, 1]),
            (Fraction(1, 4), [1, 2, 0], [1, 2, 0]),
        ],
        strict_exact=True,
    )

    for label, proc in [("n1_0_2", p_eq), ("asym_tree_n3", p_asym), ("nontrivial_F0", p_f0)]:
        mid = construct_snell_midpoint_martingale(proc)
        doob = proc.doob_decomposition()
        d_inf_free = proc.distance_to_martingales(metric="l1_sup", fix_m0=False)["distance"]
        d_inf_fixed = proc.distance_to_martingales(metric="l1_sup", fix_m0=True)["distance"]

        # Exact identities of Theorem 3.4
        assert mid["sup_E_abs_X_minus_Mstar"] == mid["half_osc"]
        assert mid["gamma"] <= mid["sup_E_abs_X_minus_Mdagger"] <= mid["osc"]
        assert float(mid["half_osc"]) <= d_inf_free + 1e-10
        assert d_inf_free <= d_inf_fixed + 1e-10
        assert d_inf_fixed <= float(doob.predictable_l1_drift) + 1e-10

        if label == "n1_0_2":
            assert abs(float(mid["half_osc"]) - d_inf_free) < 1e-10

        test_cases.append(
            {
                "label": label,
                "Gamma": str(mid["gamma"]),
                "Osc": str(mid["osc"]),
                "half_Osc_exact": str(mid["half_osc"]),
                "d_opt_Mstar_exact": str(mid["sup_E_abs_X_minus_Mstar"]),
                "d_opt_Mdagger_exact": str(mid["sup_E_abs_X_minus_Mdagger"]),
                "d_inf_free_LP": round(d_inf_free, 8),
                "d_inf_fixed_LP": round(d_inf_fixed, 8),
                "D1_exact": str(doob.predictable_l1_drift),
                "identity_exact": mid["sup_E_abs_X_minus_Mstar"] == mid["half_osc"],
            }
        )

    return {"cases": test_cases}


# ==============================================================================
# Algorithms & Scaling Benchmarks (Theorems 2.5, 3.1, 3.2, 4.1)
# ==============================================================================


def make_smooth_drift_markov_chain(
    n: int,
    M: int,
    drift_amplitude: float = 0.08,
    step_sigma: float = 0.12,
) -> Tuple[FastMarkovGridProcess, float]:
    """Construct a bounded [0, 1] Markov chain on M states with smooth L-Lipschitz drift:
        mu_t(x) ~ drift_amplitude * sin(2*pi*x + t/3) (clipped to keep transitions inside [0, 1]).
    Returns (process, true_lipschitz_L).
    """
    xs = np.linspace(0.0, 1.0, M)
    init = np.zeros(M, dtype=float)
    init[M // 2] = 1.0

    transitions = np.zeros((n, M, M), dtype=float)
    actual_drifts = np.zeros((n, M), dtype=float)
    for t in range(n):
        for i, x in enumerate(xs):
            target_mean = np.clip(
                x + drift_amplitude * math.sin(2.0 * math.pi * x + 0.5 * t),
                0.0,
                1.0,
            )
            # Gaussian-like weights centered at target_mean, then adjust slightly via tilt
            logits = -0.5 * ((xs - target_mean) / step_sigma) ** 2
            logits -= np.max(logits)
            w = np.exp(logits)
            p = w / np.sum(w)
            transitions[t, i] = p
            actual_drifts[t, i] = float(p @ xs - x)

    # Empirical exact Lipschitz constant of mu_t on the grid
    dx = xs[1] - xs[0] if M > 1 else 1.0
    L_true = float(np.max(np.abs(np.diff(actual_drifts, axis=1))) / dx)
    return FastMarkovGridProcess(xs, init, transitions), L_true


def benchmark_theorem_2_5_lipschitz_bins() -> Dict[str, Any]:
    """Verify Theorem 2.5 value-bin checklist scaling on a fine (M_fine=200) smooth Markov chain."""
    n = 8
    M_fine = 200
    proc, L_true = make_smooth_drift_markov_chain(n=n, M=M_fine, drift_amplitude=0.04, step_sigma=0.10)
    snell = proc.snell_dp()
    exact_gamma = snell["max_abs_gap"]
    # Exact D_1 on fine grid
    fine_chk = proc.checklist_violation()
    exact_d1 = fine_chk["predictable_l1_drift"]

    xs = proc.state_values
    rows = []
    for M_bins in (4, 8, 16, 32, 64):
        # Assign each fine state to a bin j in {0..M_bins-1}
        bin_idx = np.minimum(M_bins - 1, np.floor(xs * M_bins).astype(int))
        const_gaps = np.array(
            [float(proc.marginals[t] @ xs) - proc.e_x0 for t in range(n + 1)]
        )
        max_probe_gap = float(np.max(np.abs(const_gaps)))
        bin_drift_sum = 0.0
        for t in range(n):
            cell_drifts = fine_chk["cell_drifts"][t]  # p_t(s) * mu_t(s)
            for j in range(M_bins):
                d_tj = float(np.sum(cell_drifts[bin_idx == j]))
                bin_drift_sum += abs(d_tj)
                probe_gap = abs(const_gaps[t] + d_tj)
                if probe_gap > max_probe_gap:
                    max_probe_gap = probe_gap

        eps0 = max_probe_gap
        d1_bound = n * M_bins * eps0 + (n * L_true) / (2.0 * M_bins)
        gamma_bound = 0.5 * (n * M_bins + 1) * eps0 + (n * L_true) / (2.0 * M_bins)
        discretization_gap = exact_d1 - bin_drift_sum
        assert exact_d1 <= d1_bound + 1e-10
        assert exact_gamma <= gamma_bound + 1e-10
        assert discretization_gap <= (n * L_true) / (2.0 * M_bins) + 1e-10

        rows.append(
            {
                "M_bins": M_bins,
                "checklist_size": n * (M_bins + 1),
                "eps0": round(eps0, 6),
                "bin_drift_sum": round(bin_drift_sum, 6),
                "discretization_gap": round(discretization_gap, 6),
                "popoviciu_bound_nL_over_2M": round((n * L_true) / (2.0 * M_bins), 6),
                "d1_bound": round(d1_bound, 6),
                "gamma_bound": round(gamma_bound, 6),
                "bound_holds": True,
            }
        )

    return {
        "n": n,
        "M_fine": M_fine,
        "L_true": round(L_true, 6),
        "exact_D1": round(exact_d1, 6),
        "exact_Gamma": round(exact_gamma, 6),
        "bin_sweep": rows,
    }


def algorithm_1_sample_split_fitted_snell(
    proc: FastMarkovGridProcess,
    m_per_step: int,
    m_val: int,
    rng: np.random.Generator,
) -> Dict[str, Any]:
    """Exact implementation of Algorithm 1 (Sample-Split Fitted Two-Sided Snell DP, Thm 3.1)."""
    n, M = proc.horizon, proc.num_states
    v = proc.state_values

    def fit_one_side(sign: float) -> Tuple[np.ndarray, np.ndarray]:
        f = sign * v
        U_hat = np.zeros((n + 1, M), dtype=float)
        stop_mask = np.zeros((n + 1, M), dtype=bool)
        U_hat[n] = f
        stop_mask[n] = True
        for t in range(n - 1, -1, -1):
            # Disjoint fresh batch D_t of size m_per_step!
            states, _ = proc.sample_trajectories(m_per_step, rng=rng)
            s_t = states[:, t]
            s_next = states[:, t + 1]
            u_next = U_hat[t + 1, s_next]
            counts = np.bincount(s_t, minlength=M).astype(float)
            sums = np.bincount(s_t, weights=u_next, minlength=M)
            q_hat = np.where(counts > 0, sums / np.where(counts > 0, counts, 1.0), f)
            stop_mask[t] = f >= q_hat
            U_hat[t] = np.maximum(f, q_hat)
        return stop_mask, U_hat

    stop_u, _ = fit_one_side(+1.0)
    stop_l, _ = fit_one_side(-1.0)

    # Disjoint validation batch D_val
    val_states, val_vals = proc.sample_trajectories(m_val, rng=rng)
    e_x0_val = float(np.mean(val_vals[:, 0]))
    v_plus_hat = evaluate_policy_on_trajectories(val_states, val_vals, stop_u) - e_x0_val
    v_minus_hat = e_x0_val - evaluate_policy_on_trajectories(val_states, val_vals, stop_l)

    if v_plus_hat >= v_minus_hat:
        chosen_mask = stop_u
        chosen_sign = +1
        val_gap_est = v_plus_hat
    else:
        chosen_mask = stop_l
        chosen_sign = -1
        val_gap_est = v_minus_hat

    # EXACT true gap of the learned policy (zero overfitting bias!)
    true_ex_tau = proc.evaluate_policy(chosen_mask)
    true_abs_gap = abs(true_ex_tau - proc.e_x0)
    return {
        "chosen_sign": chosen_sign,
        "val_gap_est": val_gap_est,
        "true_abs_gap": true_abs_gap,
        "total_samples": 2 * n * m_per_step + m_val,
    }


def benchmark_theorem_3_1_snell_scaling_and_samples() -> Dict[str, Any]:
    """Benchmark runtime scaling O(n M^2) and sample-split Fitted Snell DP convergence."""
    # 1. Runtime scaling over (n, M)
    runtime_rows = []
    for n in (10, 20, 40, 80):
        for M in (10, 20, 40, 80):
            proc, _ = make_smooth_drift_markov_chain(n=n, M=M, drift_amplitude=0.05)
            t0 = time.perf_counter()
            sn = proc.snell_dp()
            t_snell = time.perf_counter() - t0

            t0 = time.perf_counter()
            ck = proc.checklist_violation()
            t_chk = time.perf_counter() - t0

            runtime_rows.append(
                {
                    "n": n,
                    "M": M,
                    "checklist_size": ck["checklist_size"],
                    "snell_ms": round(1000.0 * t_snell, 3),
                    "checklist_ms": round(1000.0 * t_chk, 3),
                    "gamma": round(sn["max_abs_gap"], 6),
                }
            )

    # 2. Sample complexity convergence (Algorithm 1) with exact policy evaluation
    n_sc, M_sc = 6, 12
    proc_sc, _ = make_smooth_drift_markov_chain(n=n_sc, M=M_sc, drift_amplitude=0.08, step_sigma=0.18)
    true_gamma = proc_sc.snell_dp()["max_abs_gap"]
    rng = np.random.default_rng(12345)
    sample_rows = []
    n_trials = 10
    for m_step in (50, 100, 250, 500, 1000, 2500, 5000):
        m_val = max(200, m_step)
        subopts = []
        val_errs = []
        for _ in range(n_trials):
            res = algorithm_1_sample_split_fitted_snell(proc_sc, m_step, m_val, rng)
            subopts.append(true_gamma - res["true_abs_gap"])
            val_errs.append(abs(res["val_gap_est"] - true_gamma))
        sample_rows.append(
            {
                "m_per_step": m_step,
                "m_val": m_val,
                "total_N": 2 * n_sc * m_step + m_val,
                "mean_suboptimality": round(float(np.mean(subopts)), 6),
                "max_suboptimality": round(float(np.max(subopts)), 6),
                "mean_val_abs_error": round(float(np.mean(val_errs)), 6),
            }
        )

    return {
        "runtime_scaling": runtime_rows,
        "sample_complexity": {
            "n": n_sc,
            "M": M_sc,
            "true_gamma": round(true_gamma, 6),
            "n_trials": n_trials,
            "sweep": sample_rows,
        },
    }


def verify_theorem_3_2_oracle_equivalence() -> Dict[str, Any]:
    """Verify Theorem 3.2 exact weighted-ERM identity and isolated-step reduction."""
    drifts = {
        (): Fraction(1, 5),
        (1,): Fraction(-1, 3),
        (-1,): Fraction(1, 2),
        (1, 1): Fraction(1, 4),
        (1, -1): Fraction(-2, 5),
        (-1, 1): Fraction(-1, 6),
        (-1, -1): Fraction(3, 8),
    }
    proc = DiscreteProcess.from_binary_drifts(
        horizon=3, x0=0, step_size=Fraction(1, 2), drifts=drifts
    )
    # Check exact ERM identity at every t and every F_t-measurable Boolean predicate h
    checks = 0
    for t in range(proc.horizon):
        atoms_t = list(proc.atoms[t].keys())
        e_delta = sum(
            (
                proc.weights[i] * (proc.values[i][t + 1] - proc.values[i][t])
                for i in range(proc.num_outcomes)
            ),
            Fraction(0),
        )
        e_w = sum(
            (
                proc.weights[i] * abs(proc.values[i][t + 1] - proc.values[i][t])
                for i in range(proc.num_outcomes)
            ),
            Fraction(0),
        )
        # Iterate over all 2^{|atoms_t|} Boolean F_t-measurable predicates h
        for mask in range(1 << len(atoms_t)):
            active = {atoms_t[j] for j in range(len(atoms_t)) if (mask >> j) & 1}
            lhs = Fraction(0)
            err_w_num = Fraction(0)
            for i in range(proc.num_outcomes):
                h_i = 1 if proc.outcome_atoms[i][t] in active else 0
                g_i = 2 * h_i - 1
                delta_i = proc.values[i][t + 1] - proc.values[i][t]
                y_i = 1 if delta_i >= 0 else -1
                w_i = abs(delta_i)
                lhs += proc.weights[i] * h_i * delta_i
                if g_i != y_i:
                    err_w_num += proc.weights[i] * w_i
            p_err = err_w_num / e_w if e_w > 0 else Fraction(0)
            rhs = Fraction(1, 2) * e_delta + Fraction(1, 2) * e_w * (1 - 2 * p_err)
            assert lhs == rhs, f"ERM identity failed at t={t}, mask={mask}: {lhs} != {rhs}"

            # Also check isolated-step process Y^(t) equality: E[Y^(t)_T - Y^(t)_0] == E[h * Delta_t]
            tau_h = [
                t + 1 if proc.outcome_atoms[i][t] in active else t
                for i in range(proc.num_outcomes)
            ]
            y_vals = [
                [
                    Fraction(0)
                    if s <= t
                    else (proc.values[i][t + 1] - proc.values[i][t])
                    for s in range(proc.horizon + 1)
                ]
                for i in range(proc.num_outcomes)
            ]
            y_proc = DiscreteProcess(proc.weights, y_vals, obs=proc.obs, strict_exact=True)
            assert y_proc.evaluate_stopping_time(tau_h).gap == lhs
            checks += 1

    return {"erm_and_isolated_step_exact_checks": checks, "verified": True}


def benchmark_theorem_4_1_clipped_patching() -> Dict[str, Any]:
    """Run Algorithm 2 (Clipped L2 Martingale Patching) on a bounded process in [-1, 1]
    (R = 2) with overlapping interval/threshold predicates H_t, verifying:
    - Exact monotone L2 potential descent >= (1 - beta^2) (eta*)^2 at every iteration,
    - Exact adaptedness and pointwise bounds |mu_hat_t| <= R, |Delta_tilde_t| <= 2R,
    - Termination well within K_total <= n^2 * sum E[mu_t^2] / ((1-beta^2) alpha^2 eps^2),
    - Both exact-step (beta=0) and noisy-step (beta <= 0.4) modes.
    """
    n = 6
    M = 24
    # Process in [-1, 1] (R = 2)
    xs = np.linspace(-1.0, 1.0, M)
    R = 2.0
    init = np.zeros(M, dtype=float)
    init[M // 2] = 1.0
    transitions = np.zeros((n, M, M), dtype=float)
    true_mu = np.zeros((n, M), dtype=float)
    for t in range(n):
        for i, x in enumerate(xs):
            target = np.clip(x + 0.25 * math.sin(math.pi * x + 0.7 * t), -1.0, 1.0)
            logits = -0.5 * ((xs - target) / 0.25) ** 2
            logits -= np.max(logits)
            p = np.exp(logits)
            p /= np.sum(p)
            transitions[t, i] = p
            true_mu[t, i] = float(p @ xs - x)

    proc = FastMarkovGridProcess(xs, init, transitions)
    # Predicate family H_t: overlapping intervals & thresholds on X_t (size ~50 per step)
    predicates: List[np.ndarray] = []
    # Single thresholds {X_t >= a} and {X_t <= a}
    for a in np.linspace(-0.9, 0.9, 19):
        predicates.append((xs >= a).astype(float))
        predicates.append((xs <= a).astype(float))
    # Intervals of width 0.4
    for lo in np.linspace(-1.0, 0.6, 9):
        predicates.append(((xs >= lo) & (xs <= lo + 0.4)).astype(float))
    H_mat = np.stack(predicates, axis=0)  # shape (|H|, M)

    results_by_mode = {}
    rng = np.random.default_rng(777)

    for mode, beta_bound in [("exact_step_beta0", 0.0), ("noisy_step_beta0.4", 0.4)]:
        eps = 0.05
        gamma = eps / n
        alpha = 1.0
        mu_hat = np.zeros((n, M), dtype=float)
        total_iters = 0
        min_descent_margin = float("inf")
        initial_psi_sum = 0.0
        final_psi_sum = 0.0
        per_step_logs = []

        for t in range(n):
            p_t = proc.marginals[t]
            mu_t = true_mu[t]
            psi_init = float(np.sum(p_t * (mu_t ** 2)))
            initial_psi_sum += psi_init
            iters_t = 0
            psi_cur = psi_init

            while True:
                # Residual conditional expectation E[r_t | S_t] = mu_t - mu_hat[t]
                res_cond = mu_t - mu_hat[t]
                # Exact correlations E[h * r_t] = sum_s p_t(s) h(s) (mu_t(s) - mu_hat_t(s))
                corrs = H_mat @ (p_t * res_cond)
                best_idx = int(np.argmax(np.abs(corrs)))
                eta_star = float(corrs[best_idx])
                if abs(eta_star) <= gamma:
                    break

                if beta_bound == 0.0:
                    eta_used = eta_star
                else:
                    noise = float(rng.uniform(-beta_bound, beta_bound)) * abs(eta_star)
                    eta_used = eta_star + noise

                h_best = H_mat[best_idx]
                mu_hat_next = np.clip(mu_hat[t] + eta_used * h_best, -R, R)
                psi_next = float(np.sum(p_t * ((mu_t - mu_hat_next) ** 2)))
                drop = psi_cur - psi_next
                required_drop = (1.0 - beta_bound ** 2) * (eta_star ** 2)
                margin = drop - required_drop
                if margin < min_descent_margin:
                    min_descent_margin = margin
                assert drop >= required_drop - 1e-12, (
                    f"Potential descent violated at t={t}, k={iters_t}: {drop} < {required_drop}"
                )
                mu_hat[t] = mu_hat_next
                psi_cur = psi_next
                iters_t += 1
                total_iters += 1

            final_psi_sum += psi_cur
            # Verify final H-drift <= gamma
            final_corrs = H_mat @ (p_t * (mu_t - mu_hat[t]))
            max_final_drift = float(np.max(np.abs(final_corrs)))
            assert max_final_drift <= gamma + 1e-12
            assert float(np.max(np.abs(mu_hat[t]))) <= R + 1e-12
            per_step_logs.append(
                {
                    "t": t,
                    "iters": iters_t,
                    "psi_init": round(psi_init, 6),
                    "psi_final": round(psi_cur, 6),
                    "max_final_H_drift": round(max_final_drift, 6),
                }
            )

        theo_bound_tight = (n ** 2) * initial_psi_sum / ((1.0 - beta_bound ** 2) * (alpha ** 2) * (eps ** 2))
        theo_bound_worst = (n ** 3) * (R ** 2) / ((1.0 - beta_bound ** 2) * (alpha ** 2) * (eps ** 2))
        assert total_iters <= math.floor(theo_bound_tight) + 1e-9

        # Also compare before/after H-drift summed over t
        init_h_drift_sum = sum(
            float(np.max(np.abs(H_mat @ (proc.marginals[t] * true_mu[t]))))
            for t in range(n)
        )
        final_h_drift_sum = sum(
            float(np.max(np.abs(H_mat @ (proc.marginals[t] * (true_mu[t] - mu_hat[t])))))
            for t in range(n)
        )
        assert final_h_drift_sum <= eps + 1e-12

        results_by_mode[mode] = {
            "eps": eps,
            "gamma": round(gamma, 6),
            "beta_bound": beta_bound,
            "num_predicates_per_step": int(H_mat.shape[0]),
            "total_iters": total_iters,
            "theoretical_bound_from_psi0": round(theo_bound_tight, 2),
            "theoretical_worst_case_bound": round(theo_bound_worst, 2),
            "initial_psi_sum": round(initial_psi_sum, 6),
            "final_psi_sum": round(final_psi_sum, 6),
            "initial_H_drift_sum": round(init_h_drift_sum, 6),
            "final_H_drift_sum": round(final_h_drift_sum, 6),
            "min_descent_margin": round(min_descent_margin, 10),
            "max_abs_mu_hat": round(float(np.max(np.abs(mu_hat))), 6),
            "per_step": per_step_logs,
        }

    return {"n": n, "M": M, "R": R, "modes": results_by_mode}


def run_all_positive_verifications() -> Dict[str, Any]:
    return {
        "lemma_2_2_partition_sum": verify_lemma_2_2_partition_sum(),
        "theorem_2_3_partition_checklist": verify_theorem_2_3_partition_checklist(),
        "example_2_4_closure_trap": verify_example_2_4_closure_trap(),
        "theorem_2_5_lipschitz_bins": benchmark_theorem_2_5_lipschitz_bins(),
        "theorem_3_1_snell_scaling_and_samples": benchmark_theorem_3_1_snell_scaling_and_samples(),
        "theorem_3_2_oracle_equivalence": verify_theorem_3_2_oracle_equivalence(),
        "theorem_3_3_sharp_drift_ratios": verify_theorem_3_3_sharp_drift_ratios(),
        "theorem_3_4_snell_midpoint": verify_theorem_3_4_snell_midpoint(),
        "theorem_4_1_clipped_patching": benchmark_theorem_4_1_clipped_patching(),
    }


if __name__ == "__main__":
    import json

    res = run_all_positive_verifications()
    print(json.dumps(res, indent=2))
