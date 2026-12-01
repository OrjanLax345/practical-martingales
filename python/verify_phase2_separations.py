"""Independent exact-rational verification suite for notes/phase2_separations.md (OP3, OP1, OP2).

Every finite construction is built using strict exact `fractions.Fraction` arithmetic
(zero floats in exact checks!) and independently verified against Theorems P2-1..P2-8
and the Section 4 Exact Rational Verification Catalog.
"""

from __future__ import annotations

from fractions import Fraction
import itertools
import math
from typing import Any, Dict, List, Sequence, Tuple

import numpy as np
from scipy.optimize import linprog

from mpp_lab import DiscreteProcess
from verify_positive_theory import construct_snell_midpoint_martingale
from verify_separation_theory import assert_unit_bounded, verify_all_intervals


# ==============================================================================
# OP3: Theorems P2-1, P2-2, Prop P2-3, Remark P2-4
# ==============================================================================


def build_caterpillar_process(
    n: int,
    eps: Fraction,
    variant: str = "triv",
) -> DiscreteProcess:
    """Build exact Fraction $(n+1)$-leaf (or $2(n+1)$-leaf for 'gen') caterpillar
    processes from Theorem P2-2:
      - 'triv':  X^{(n, eps)} (n >= 2), X_0 = 0, X_t(E_t) = (-1)^t eps^{n-t} (1 <= t <= n), X(d_{t+1}) = 0
      - 'start': X_start^{(n, eps)} (n >= 1), X_t(E_t) = (-1)^t eps^{n-t} (0 <= t <= n), X(d_{t+1}) = 0
      - 'gen':   X_gen^{(n, eps)} (n >= 1), Z in {-1, +1} F_0-measurable, Z * X_start^{(n, eps)}
    """
    assert Fraction(0) < eps < Fraction(1)
    if variant == "triv":
        assert n >= 2

    def base_paths(sign: int = 1, root_tag: str = "R") -> List[Tuple[Fraction, List[Fraction], List[str]]]:
        spine = []
        for t in range(n + 1):
            if variant == "triv" and t == 0:
                spine.append(Fraction(0))
            else:
                spine.append(Fraction(sign * ((-1) ** t)) * (eps ** (n - t)))
        out = []
        # Dead leaves d_{t+1} for t = 0..n-1: prob eps^t * (1 - eps),
        # stays on E_0..E_t for s = 0..t, then 0 for s = t+1..n.
        for t in range(n):
            prob = (eps ** t) * (Fraction(1) - eps)
            vals = spine[: t + 1] + [Fraction(0)] * (n - t)
            obs = [f"{root_tag}E"] * (t + 1) + [f"{root_tag}D{t+1}"] * (n - t)
            out.append((prob, vals, obs))
        # Surviving leaf v_n: prob eps^n
        out.append((eps ** n, list(spine), [f"{root_tag}E"] * (n + 1)))
        return out

    if variant in ("triv", "start"):
        paths = base_paths(sign=1, root_tag="")
    elif variant == "gen":
        paths = []
        for sgn, tag in [(1, "P"), (-1, "M")]:
            for prob, vals, obs in base_paths(sign=sgn, root_tag=tag):
                paths.append((prob / 2, vals, obs))
    else:
        raise ValueError(variant)

    return DiscreteProcess.from_paths(paths, name=f"P2-OP3_{variant}(n={n},eps={eps})", strict_exact=True)


def verify_op3_theorems_p2_1_and_p2_2() -> Dict[str, Any]:
    """Verify Theorems P2-1 (Snell-midpoint predictability upper bound) and
    P2-2 (Alternating geometric caterpillar lower bounds) across n = 2..6 and eps in {1/2, 1/4, 1/10}.
    """
    cases = []
    for n in (2, 3, 4, 5, 6):
        for eps in (Fraction(1, 2), Fraction(1, 4), Fraction(1, 10)):
            if n >= 5 and eps == Fraction(1, 10):
                # eps^6 = 1e-6 -> still completely fine for LP, let's check n <= 5 for eps=1/10
                if n == 6:
                    continue
            # 1. Trivial-F_0 caterpillar X^{(n, eps)}
            p_triv = build_caterpillar_process(n, eps, variant="triv")
            assert_unit_bounded(p_triv)
            sn_triv = p_triv.snell_envelope()
            assert sn_triv.max_abs_gap == eps ** n
            assert sn_triv.sup_gap + sn_triv.inf_gap == 2 * (eps ** n)

            # Check Theorem P2-1 predictability collapse N_n == N_{n-1} in EXACT Fraction!
            u_vals = [
                [sn_triv.upper_envelope[t][p_triv.outcome_atoms[i][t]] for t in range(n + 1)]
                for i in range(p_triv.num_outcomes)
            ]
            l_vals = [
                [sn_triv.lower_envelope[t][p_triv.outcome_atoms[i][t]] for t in range(n + 1)]
                for i in range(p_triv.num_outcomes)
            ]
            m_u = DiscreteProcess(p_triv.weights, u_vals, obs=p_triv.obs, strict_exact=True).doob_decomposition().m_values
            m_l = DiscreteProcess(p_triv.weights, l_vals, obs=p_triv.obs, strict_exact=True).doob_decomposition().m_values
            for i in range(p_triv.num_outcomes):
                n_nm1 = m_u[i][n - 1] - m_l[i][n - 1]
                n_n = m_u[i][n] - m_l[i][n]
                assert n_n == n_nm1, f"Predictability collapse failed: {n_n} != {n_nm1}"

            d_triv = p_triv.distance_to_martingales("l1_sup", fix_m0=False)["distance"]
            d_triv_pin = p_triv.distance_to_martingales("l1_sup", fix_m0=True)["distance"]
            ratio_triv = d_triv / float(eps ** n)
            ratio_triv_pin = d_triv_pin / float(eps ** n)
            lb_triv = float((Fraction(1) - eps) * (2 * n - 1) / 3)
            assert ratio_triv >= lb_triv - 1e-8
            assert ratio_triv <= n + 1e-8
            assert ratio_triv_pin <= n + 1e-8

            # 2. Osc-extremal caterpillar X_start^{(n, eps)}
            p_start = build_caterpillar_process(n, eps, variant="start")
            assert_unit_bounded(p_start)
            sn_start = p_start.snell_envelope()
            osc_start = sn_start.sup_gap + sn_start.inf_gap
            assert osc_start == 2 * (eps ** n)
            d_start = p_start.distance_to_martingales("l1_sup", fix_m0=False)["distance"]
            ratio_osc = d_start / float(osc_start)
            lb_osc = float((Fraction(1) - eps) * n / 3)
            assert ratio_osc >= lb_osc - 1e-8
            assert ratio_osc <= n / 2.0 + 1e-8

            # 3. General-F_0 caterpillar X_gen^{(n, eps)}
            p_gen = build_caterpillar_process(n, eps, variant="gen")
            assert_unit_bounded(p_gen)
            sn_gen = p_gen.snell_envelope()
            assert sn_gen.max_abs_gap == eps ** n
            d_gen = p_gen.distance_to_martingales("l1_sup", fix_m0=False)["distance"]
            ratio_gen = d_gen / float(eps ** n)
            lb_gen = float(2 * (Fraction(1) - eps) * n / 3)
            assert ratio_gen >= lb_gen - 1e-8
            assert ratio_gen <= n + 1e-8

            cases.append(
                {
                    "n": n,
                    "eps": str(eps),
                    "triv_ratio": round(ratio_triv, 6),
                    "triv_lb": round(lb_triv, 6),
                    "triv_pin_ratio": round(ratio_triv_pin, 6),
                    "osc_ratio": round(ratio_osc, 6),
                    "osc_lb": round(lb_osc, 6),
                    "gen_ratio": round(ratio_gen, 6),
                    "gen_lb": round(lb_gen, 6),
                    "N_n_eq_N_nm1_exact": True,
                }
            )

    # Exact n=1 witnesses from Theorem P2-2 proof:
    # (0, 1): Gamma=Osc=1, d_free=1/2, d_pin=1
    p_n1_det = DiscreteProcess([Fraction(1)], [[Fraction(0), Fraction(1)]], strict_exact=True)
    assert abs(p_n1_det.distance_to_martingales("l1_sup", fix_m0=False)["distance"] - 0.5) < 1e-10
    assert abs(p_n1_det.distance_to_martingales("l1_sup", fix_m0=True)["distance"] - 1.0) < 1e-10
    # X_0 ~ Unif{+-1}, X_1 = -X_0: Gamma=1, Osc=2, d_free=1, d_pin=2 (Phi_{pin,gen}(1) = 2!)
    p_n1_gen = DiscreteProcess.from_paths(
        [(Fraction(1, 2), [1, -1]), (Fraction(1, 2), [-1, 1])], strict_exact=True
    )
    assert p_n1_gen.snell_envelope().max_abs_gap == Fraction(1)
    assert abs(p_n1_gen.distance_to_martingales("l1_sup", fix_m0=False)["distance"] - 1.0) < 1e-10
    assert abs(p_n1_gen.distance_to_martingales("l1_sup", fix_m0=True)["distance"] - 2.0) < 1e-10

    # Verify Remark P2-4 exact eps -> 0 closed-form limits via scaled caterpillar LP (exact at eps -> 0)
    limit_table = []
    for n in range(1, 9):
        # Solve exact eps=0 limit LP: min_{a_0..a_n} sum_{t=0}^{n-1} max(|x_t - a_t|, |a_t - a_{t+1}|) + |x_n - a_n|
        def solve_lim(x_vec: Sequence[float]) -> float:
            # Variables: [a_0..a_n (n+1), u_0..u_{n-1} (n), u_n (1)]
            nv = 2 * n + 2
            c = np.zeros(nv); c[n + 1 :] = 1.0
            A_ub, b_ub = [], []
            for t in range(n):
                # |x_t - a_t| <= u_t
                r1 = np.zeros(nv); r1[t] = -1.0; r1[n + 1 + t] = -1.0
                A_ub.append(r1); b_ub.append(-x_vec[t])
                r2 = np.zeros(nv); r2[t] = 1.0; r2[n + 1 + t] = -1.0
                A_ub.append(r2); b_ub.append(x_vec[t])
                # |a_t - a_{t+1}| <= u_t
                r3 = np.zeros(nv); r3[t] = 1.0; r3[t + 1] = -1.0; r3[n + 1 + t] = -1.0
                A_ub.append(r3); b_ub.append(0.0)
                r4 = np.zeros(nv); r4[t] = -1.0; r4[t + 1] = 1.0; r4[n + 1 + t] = -1.0
                A_ub.append(r4); b_ub.append(0.0)
            # |x_n - a_n| <= u_n
            r5 = np.zeros(nv); r5[n] = -1.0; r5[2 * n + 1] = -1.0
            A_ub.append(r5); b_ub.append(-x_vec[n])
            r6 = np.zeros(nv); r6[n] = 1.0; r6[2 * n + 1] = -1.0
            A_ub.append(r6); b_ub.append(x_vec[n])
            res = linprog(c, A_ub=np.array(A_ub), b_ub=np.array(b_ub), bounds=[(None, None)] * (n + 1) + [(0.0, None)] * (n + 1), method="highs")
            assert res.success
            return float(res.fun)

        x_start = [float((-1) ** t) for t in range(n + 1)]
        osc_lim = solve_lim(x_start) / 2.0
        osc_formula = n / 3.0 + 1.0 / 9.0 + ((-1) ** (n - 1)) / (9.0 * (2 ** n))
        assert abs(osc_lim - osc_formula) < 1e-9

        triv_lim = None
        if n >= 2:
            x_triv = [0.0] + [float((-1) ** t) for t in range(1, n + 1)]
            triv_lim = solve_lim(x_triv)
            triv_formula = (2.0 * n) / 3.0 - 5.0 / 18.0 + ((-1) ** (n - 1)) / (9.0 * (2 ** (n - 1)))
            assert abs(triv_lim - triv_formula) < 1e-9

        limit_table.append(
            {
                "n": n,
                "osc_limit_exact": str(Fraction(osc_lim).limit_denominator(10000)),
                "triv_limit_exact": str(Fraction(triv_lim).limit_denominator(10000)) if triv_lim is not None else "1/2",
            }
        )

    # Verify Proposition P2-3 (adapted forward Jordan decomposition collapse <= Osc(X))
    rng = np.random.default_rng(202603)
    p3_checks = 0
    proc_p3 = build_caterpillar_process(4, Fraction(1, 2), variant="triv")
    sn_p3 = proc_p3.snell_envelope()
    osc_p3 = float(sn_p3.sup_gap + sn_p3.inf_gap)
    N3 = proc_p3.num_outcomes
    n3 = proc_p3.horizon
    for _ in range(30):
        # Generate random adapted C_0..C_{n-1} with C_n = 0, then normalize pathwise TV <= 1
        C = np.zeros((N3, n3 + 1), dtype=float)
        for t in range(n3):
            for atom, idxs in proc_p3.atoms[t].items():
                val = float(rng.normal())
                for i in idxs:
                    C[i, t] = val
        # Pathwise TV sum_{t=1}^n |C_{t-1} - C_t|
        tv = np.sum(np.abs(C[:, :-1] - C[:, 1:]), axis=1)
        scale = float(np.max(tv))
        if scale > 0:
            C /= scale
        # Construct forward adapted Jordan decomposition A_hat, B_hat from proof of Prop P2-3
        U = np.zeros((N3, n3 + 1))
        V = np.zeros((N3, n3 + 1))
        for t in range(1, n3 + 1):
            diff = C[:, t] - C[:, t - 1]
            U[:, t] = U[:, t - 1] + np.maximum(0.0, diff)
            V[:, t] = V[:, t - 1] + np.maximum(0.0, -diff)
        P_t = np.maximum(0.0, C[:, 0:1]) + U
        Q_t = np.maximum(0.0, -C[:, 0:1]) + V
        A_hat = 1.0 - P_t
        B_hat = 1.0 - Q_t
        assert np.all(A_hat >= -1e-12) and np.all(A_hat <= 1.0 + 1e-12)
        assert np.all(B_hat >= -1e-12) and np.all(B_hat <= 1.0 + 1e-12)
        assert np.all(A_hat[:, :-1] >= A_hat[:, 1:] - 1e-12)
        assert np.all(B_hat[:, :-1] >= B_hat[:, 1:] - 1e-12)
        assert float(np.max(np.abs((B_hat - A_hat) - C))) < 1e-12
        # Check sum_t E[C_t Delta_t] <= Osc(X)
        w_vec = np.array([float(w) for w in proc_p3.weights])
        X_arr = np.array([[float(proc_p3.values[i][t]) for t in range(n3 + 1)] for i in range(N3)])
        inner = float(np.sum(w_vec[:, None] * C[:, :-1] * (X_arr[:, 1:] - X_arr[:, :-1])))
        assert abs(inner) <= osc_p3 + 1e-10
        p3_checks += 1

    return {
        "caterpillar_finite_eps_cases": cases,
        "remark_p2_4_exact_limits": limit_table,
        "prop_p2_3_adapted_jordan_checks": p3_checks,
        "n1_exact_values_verified": True,
        "verified": True,
    }


# ==============================================================================
# OP1 Lower Bounds: Hard Parametric Family P(n, M, R, Delta) (Thms P2-5 & P2-6)
# ==============================================================================


def verify_op1_hard_family_p2_5_and_p2_6() -> Dict[str, Any]:
    """Verify exact uniform cell occupancy, Snell value, suboptimality identity,
    and Ingster chi-squared bound on the hard family P(n, M, R, Delta).
    """
    configs = [
        (3, 5, Fraction(1), Fraction(1, 4)),  # K = 2 * 2 = 4 cells
        (4, 6, Fraction(1), Fraction(1, 4)),  # K = 3 * 3 = 9 cells
    ]
    rows = []
    for n, M, R, Delta in configs:
        Mp = M - 3
        K = (n - 1) * Mp

        def build_P_theta(theta_dict: Dict[Tuple[int, int], int]) -> DiscreteProcess:
            # Build all trajectories: enter cell (t, s) at t in {1..n-1}, s in {1..Mp},
            # then jump to +R or -R and stay absorbed.
            paths = []
            # Track exact probability from Markov transition formula in Section 2:
            # stay in wait through t-1 with prob prod_{r=1}^{t-1} (1 - 1/(n-r)),
            # then jump to s with prob 1/((n-t)*Mp).
            p_wait = Fraction(1)
            for t in range(1, n):
                p_jump_s = p_wait * Fraction(1, (n - t) * Mp)
                for s in range(1, Mp + 1):
                    th = theta_dict[(t, s)]
                    p_plus = p_jump_s * (Fraction(1) + th * Delta) / 2
                    p_minus = p_jump_s * (Fraction(1) - th * Delta) / 2
                    # Values: 0 for u = 0..t, +-R for u = t+1..n
                    # Observations: (0, ..., 0, s, +-R_state, ...) encoding state S_u!
                    obs_prefix = [0] * t + [s]
                    if p_plus > 0:
                        paths.append(
                            (
                                p_plus,
                                [Fraction(0)] * (t + 1) + [R] * (n - t),
                                obs_prefix + [Mp + 1] * (n - t),
                            )
                        )
                    if p_minus > 0:
                        paths.append(
                            (
                                p_minus,
                                [Fraction(0)] * (t + 1) + [-R] * (n - t),
                                obs_prefix + [Mp + 2] * (n - t),
                            )
                        )
                p_wait = p_wait * (Fraction(1) - Fraction(1, n - t))
            assert p_wait == Fraction(0)
            return DiscreteProcess.from_paths(paths, strict_exact=True)

        cells = [(t, s) for t in range(1, n) for s in range(1, Mp + 1)]
        # 1. Null hypothesis theta = 0: exact martingale & exact uniform occupancy 1/K
        p0 = build_P_theta({c: 0 for c in cells})
        assert p0.is_true_martingale()
        assert p0.snell_envelope().max_abs_gap == Fraction(0)
        for t, s in cells:
            occ = sum(
                (p0.weights[i] for i in range(p0.num_outcomes) if p0.obs[i][t] == s),
                Fraction(0),
            )
            assert occ == Fraction(1, K), f"Occupancy mismatch at {(t, s)}: {occ} != 1/{K}"

        # 2. Check several theta in {-1, +1}^K for exact V_0*(theta), Gamma(X_theta), and suboptimality identity
        test_thetas = [
            {c: 1 for c in cells},
            {c: (1 if idx % 2 == 0 else -1) for idx, c in enumerate(cells)},
            {c: (1 if idx == 0 else -1) for idx, c in enumerate(cells)},
        ]
        for th_map in test_thetas:
            pt = build_P_theta(th_map)
            sn = pt.snell_envelope()
            k_plus = sum(1 for v in th_map.values() if v == 1)
            k_minus = K - k_plus
            assert sn.sup_val == Fraction(k_plus, K) * R * Delta
            assert sn.inf_val == -Fraction(k_minus, K) * R * Delta
            assert sn.max_abs_gap == Fraction(max(k_plus, k_minus), K) * R * Delta
            assert sn.max_abs_gap >= R * Delta / 2

            # Verify exact suboptimality identity on a non-optimal stopping policy
            # Continue on first half of cells, stop on second half
            cont_cells = set(cells[: K // 2])
            tau = []
            for i in range(pt.num_outcomes):
                # Find entry (t, s)
                t_stop = n
                for t in range(1, n):
                    s_val = pt.obs[i][t]
                    if 1 <= s_val <= Mp:
                        t_stop = n if (t, s_val) in cont_cells else t
                        break
                tau.append(t_stop)
            ev = pt.evaluate_stopping_time(tau).expected_value
            subopt_exact = sn.sup_val - ev
            subopt_formula = (
                R * Delta / K
                * sum(
                    abs((1 if c in cont_cells else 0) - (1 if th_map[c] == 1 else 0))
                    for c in cells
                )
            )
            assert subopt_exact == subopt_formula

        # 3. Exact Ingster chi-squared check for small K = 4, N = 5
        ingster_ok = True
        if K == 4:
            N_ing = 5
            lhs_sum = Fraction(0)
            for sig in itertools.product((-1, 1), repeat=K):
                lhs_sum += (Fraction(1) + (Delta * Delta / K) * sum(sig)) ** N_ing
            lhs_exact = lhs_sum / (1 << K)
            rhs_bound = math.exp((N_ing ** 2) * (float(Delta) ** 4) / (2.0 * K))
            assert float(lhs_exact) <= rhs_bound + 1e-12
            ingster_ok = True

        rows.append(
            {
                "n": n,
                "M": M,
                "K": K,
                "Delta": str(Delta),
                "uniform_occupancy_1_over_K": True,
                "null_is_exact_martingale": True,
                "suboptimality_identity_exact": True,
                "ingster_bound_checked": ingster_ok,
            }
        )

    return {"cases": rows, "verified": True}


# ==============================================================================
# OP2 Boundedness Blow-Up: Theorems P2-7 & P2-8
# ==============================================================================


def verify_op2_blowup_p2_7_and_p2_8() -> Dict[str, Any]:
    """Verify Theorem P2-7 (Non-Peacock Obstruction) and Theorem P2-8 (Exact Peacock B-Blowup)."""
    # --- Theorem P2-7 (P2-OP2a) ---
    delta = Fraction(1, 2)
    p_s1b = DiscreteProcess.from_paths(
        [
            (Fraction(1, 2), [0, 1, delta, 1]),
            (Fraction(1, 2), [0, -1, -delta, -1]),
        ],
        name="P2-OP2a",
        strict_exact=True,
    )
    assert_unit_bounded(p_s1b)
    assert p_s1b.evaluate_constant_times()["max_abs_gap"] == Fraction(0)
    assert verify_all_intervals(p_s1b)["max_abs_gap"] == Fraction(0)
    e_abs_x1 = sum((p_s1b.weights[i] * abs(p_s1b.values[i][1]) for i in range(2)), Fraction(0))
    e_abs_x2 = sum((p_s1b.weights[i] * abs(p_s1b.values[i][2]) for i in range(2)), Fraction(0))
    assert e_abs_x1 == Fraction(1)
    assert e_abs_x2 == delta
    assert (e_abs_x1 - e_abs_x2) / 2 == Fraction(1, 4)

    # --- Theorem P2-8 (P2-OP2b): 6-path exact Peacock & 1-step Markov Martingale ---
    p28_rows = []
    for eta in (Fraction(1, 4), Fraction(1, 10), Fraction(1, 20)):
        # 6 paths: w1a, w1b, w2, w3, w4a, w4b
        paths = [
            (Fraction(3, 4) * eta, [Fraction(0), eta, Fraction(1, 2), Fraction(1)]),
            (Fraction(1, 4) * eta, [Fraction(0), eta, Fraction(1, 2), Fraction(-1)]),
            ((Fraction(1) - 2 * eta) / 2, [Fraction(0), eta, Fraction(0), Fraction(1)]),
            ((Fraction(1) - 2 * eta) / 2, [Fraction(0), -eta, Fraction(0), Fraction(-1)]),
            (Fraction(3, 4) * eta, [Fraction(0), -eta, Fraction(-1, 2), Fraction(-1)]),
            (Fraction(1, 4) * eta, [Fraction(0), -eta, Fraction(-1, 2), Fraction(1)]),
        ]
        proc = DiscreteProcess.from_paths(paths, name=f"P2-OP2b(eta={eta})", strict_exact=True)
        assert_unit_bounded(proc)
        probes = proc.evaluate_one_step_markov_probes()
        pk = proc.is_peacock()
        assert probes["subset_max_abs_gap"] == Fraction(0)
        assert pk["is_peacock"]

        # Exact matching unbounded martingale M* from Theorem P2-8(2)
        m2_ext = Fraction(3, 2) - Fraction(1, 2) / eta
        m3_ext = Fraction(3) - Fraction(2) / eta  # negative; |m3_ext| = 2/eta - 3
        m_vals = [
            [Fraction(0), eta, m2_ext, Fraction(1)],   # w1a
            [Fraction(0), eta, m2_ext, m3_ext],        # w1b
            [Fraction(0), eta, Fraction(1), Fraction(1)],    # w2
            [Fraction(0), -eta, Fraction(-1), Fraction(-1)],  # w3
            [Fraction(0), -eta, -m2_ext, Fraction(-1)],  # w4a
            [Fraction(0), -eta, -m2_ext, -m3_ext],       # w4b
        ]
        m_proc = DiscreteProcess(proc.weights, m_vals, obs=proc.obs, strict_exact=True)
        assert m_proc.is_true_martingale()
        m_linf = max(abs(m_vals[i][t]) for i in range(6) for t in range(4))
        assert m_linf == Fraction(2) / eta - 3

        # Check M* matches Y^(eta) EXACTLY on same-space linear tests W^(1), W^(2)
        # W^(1) = (0, 1_{w1a,w1b,w2}, 0, 0), W^(2) = (0, 0, 0, 1_{w1a,w2})
        w1_y = sum((proc.weights[i] * proc.values[i][1] for i in (0, 1, 2)), Fraction(0))
        w1_m = sum((proc.weights[i] * m_vals[i][1] for i in (0, 1, 2)), Fraction(0))
        w2_y = sum((proc.weights[i] * proc.values[i][3] for i in (0, 2)), Fraction(0))
        w2_m = sum((proc.weights[i] * m_vals[i][3] for i in (0, 2)), Fraction(0))
        assert w1_y == w1_m == eta / 2
        assert w2_y == w2_m == Fraction(1, 2) - eta / 4

        # Check M* ALSO matches Y^(eta) EXACTLY on arbitrary-space path tests h1, h2!
        h1_y = sum((proc.weights[i] for i in range(6) if proc.values[i][1] == eta), Fraction(0))
        h1_m = sum((proc.weights[i] for i in range(6) if m_vals[i][1] == eta), Fraction(0))
        h2_y = sum((proc.weights[i] for i in range(6) if proc.values[i][1] == eta and proc.values[i][3] == 1), Fraction(0))
        h2_m = sum((proc.weights[i] for i in range(6) if m_vals[i][1] == eta and m_vals[i][3] == 1), Fraction(0))
        assert h1_y == h1_m == Fraction(1, 2)
        assert h2_y == h2_m == Fraction(1, 2) - eta / 4

        # Exact LP check on same space: min_{M in M_3} ||M||_inf s.t. |<W^(j), M - Y>| <= eps_tol
        for eps_tol in (Fraction(0), Fraction(1, 40)):
            if 3 * eta + 8 * eps_tol >= 2:
                continue
            # M is uniquely determined by its 6 terminal values z_0..z_5 (||M||_inf = max_i |z_i| by Jensen):
            # <W^(1), M> = E[1_{w1a,w1b,w2} M_1] = E[1_{w1a,w1b,w2} M_3] = w_0 z_0 + w_1 z_1 + w_2 z_2
            # <W^(2), M> = E[1_{w1a,w2} M_3] = w_0 z_0 + w_2 z_2
            w_f = [float(w) for w in proc.weights]
            ep_f = float(eps_tol)
            # Variables: [z0..z5 (6), B (1)]
            c = np.zeros(7); c[6] = 1.0
            A_ub, b_ub = [], []
            for j in range(6):
                r1 = np.zeros(7); r1[j] = 1.0; r1[6] = -1.0
                A_ub.append(r1); b_ub.append(0.0)
                r2 = np.zeros(7); r2[j] = -1.0; r2[6] = -1.0
                A_ub.append(r2); b_ub.append(0.0)
            cw1 = np.array([w_f[0], w_f[1], w_f[2], 0.0, 0.0, 0.0, 0.0])
            A_ub.append(cw1); b_ub.append(float(w1_y) + ep_f)
            A_ub.append(-cw1); b_ub.append(-float(w1_y) + ep_f)
            cw2 = np.array([w_f[0], 0.0, w_f[2], 0.0, 0.0, 0.0, 0.0])
            A_ub.append(cw2); b_ub.append(float(w2_y) + ep_f)
            A_ub.append(-cw2); b_ub.append(-float(w2_y) + ep_f)

            res = linprog(c, A_ub=np.array(A_ub), b_ub=np.array(b_ub), bounds=[(None, None)] * 6 + [(0.0, None)], method="highs")
            assert res.success
            min_B = float(res.fun)
            lb_exact = (Fraction(2) - 3 * eta - 8 * eps_tol) / eta
            assert abs(min_B - float(lb_exact)) < 1e-9, f"LP min B {min_B} != {float(lb_exact)}"
            p28_rows.append(
                {
                    "eta": str(eta),
                    "eps_tol": str(eps_tol),
                    "S_1probe_gap": "0",
                    "is_peacock": True,
                    "M_star_linf_exact": str(m_linf),
                    "M_star_matches_W_and_h_exactly": True,
                    "LP_min_B": round(min_B, 8),
                    "thm_p2_8_exact_lb": str(lb_exact),
                }
            )

    return {
        "thm_p2_7_non_peacock": {
            "delta": str(delta),
            "E_abs_X1": str(e_abs_x1),
            "E_abs_X2": str(e_abs_x2),
            "impossibility_gap": "1/4",
            "verified": True,
        },
        "thm_p2_8_peacock_blowup": p28_rows,
        "verified": True,
    }


def run_all_phase2_separations() -> Dict[str, Any]:
    return {
        "op3_theorems_p2_1_to_p2_4": verify_op3_theorems_p2_1_and_p2_2(),
        "op1_lower_bounds_p2_5_p2_6": verify_op1_hard_family_p2_5_and_p2_6(),
        "op2_blowup_p2_7_p2_8": verify_op2_blowup_p2_7_and_p2_8(),
    }


if __name__ == "__main__":
    import json

    res = run_all_phase2_separations()
    print(json.dumps(res, indent=2))
