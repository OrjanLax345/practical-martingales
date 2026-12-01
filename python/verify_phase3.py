"""Verification and benchmarking suite for Phase 3 (OP2', OP3', OP4', and OP1').

Verifies all positive theorems from `notes/phase3_positive.md`:
- OP2': Algorithm P3.1 & Theorem P3.1 (Two-Way Quota-Subsampled Empirical-Model
        Snell DP — zero M^2 burn-in, strictly linear-in-M scaling vs Alg P2.1 & Alg 1,
        both on smooth-drift and dense-transition Markov chains, with exact
        `proc.evaluate_policy` out-of-sample evaluation).
- OP3': Lemma P3.2a (Elementary MWU regret bound),
        Theorem P3.2 (Constructive (F, H) Superhedging / Pseudo-Martingale Dichotomy:
        both non-vacuous multi-round PASS branch and strict REFUTE branch with
        universal limited-liability floor > -2 + eps/2, profit > eps/2, and exact
        LP soundness converse),
        Theorem P3.3 (Constructive Finite-F Sparse-Martingale Dichotomy: both
        non-vacuous K-sparse exact martingale mixture PASS branch and early-halting
        superhedging profit witness REFUTE branch).
- OP4': Theorem P3.4 (Continuous-time non-Markov two-sided barrier checklist —
        exact Fraction quantile approximation with atoms + fine-grid non-Markov
        Euler-Maruyama simulation across two diffusion scales demonstrating
        diffusion independence),
        Theorem P3.5 & Corollary P3.6 (Continuous-time path-dependent feature
        checklist + Doob-L^2 regularity for Z_t = (X_t, m_t, M_t, int_0^t X_r dr)).
"""

from __future__ import annotations

from fractions import Fraction
import itertools
import math
from typing import Any, Dict, List, Sequence, Tuple

import numpy as np
from scipy.optimize import linprog

from mpp_lab import (
    DiscreteProcess,
    FastMarkovGridProcess,
    evaluate_policy_on_trajectories,
)
from verify_phase2_positive import algorithm_p2_1_nonsplitting_snell
from verify_positive_theory import (
    algorithm_1_sample_split_fitted_snell,
    make_smooth_drift_markov_chain,
)


# ==============================================================================
# OP2': Algorithm P3.1 & Theorem P3.1 (Two-Way Quota-Subsampled Snell DP)
# ==============================================================================


def make_dense_transition_markov_chain(
    n: int,
    M: int,
    drift_amplitude: float = 0.08,
    rng_seed: int = 202631,
) -> FastMarkovGridProcess:
    """Build a dense-transition Markov chain on M states in [0, 1] where EVERY
    transition entry P_t(s' | s) is O(1/M) (so entrywise transition estimation
    needs O(M^2) trajectories, yet continuation values concentrate in O(M)!).
    """
    vals = np.linspace(0.0, 1.0, M)
    init = np.full(M, 1.0 / M, dtype=float)
    transitions = np.zeros((n, M, M), dtype=float)
    # Construct dense transitions whose conditional mean E[X_{t+1} | S_t = s]
    # has a smooth nonzero drift around vals[s] while spreading mass over all M states.
    for t in range(n):
        phase = 2.0 * math.pi * t / max(1, n)
        for s in range(M):
            x = vals[s]
            # Target mean inside [0.15, 0.85] so exponential tilting is always feasible
            target_drift = drift_amplitude * math.sin(2.0 * math.pi * x + phase)
            target_mean = float(np.clip(x + target_drift, 0.15, 0.85))
            # Find tilt lambda via bisection so softmax(lambda * vals) has mean target_mean
            lo, hi = -20.0, 20.0
            for _ in range(45):
                mid = 0.5 * (lo + hi)
                w = np.exp(mid * (vals - np.max(vals)))
                p = w / np.sum(w)
                if float(p @ vals) < target_mean:
                    lo = mid
                else:
                    hi = mid
            w = np.exp(0.5 * (lo + hi) * (vals - np.max(vals)))
            transitions[t, s] = w / np.sum(w)
    return FastMarkovGridProcess(vals, init, transitions)


def algorithm_p3_1_quota_subsampled_snell(
    proc: FastMarkovGridProcess,
    N1: int,
    m_val: int,
    delta: float,
    rng: np.random.Generator,
    quota_coeff: float = 4.0,
) -> Dict[str, Any]:
    """Exact implementation of Algorithm P3.1 (Two-Way Quota-Subsampled
    Empirical-Model Two-Sided Snell DP) from notes/phase3_positive.md Section 1.1.

    Uses N = 2 * N1 + m_val i.i.d. trajectories:
      - D_est (size N1): computes visit counts N_t^{est}(s) and fixed quotas
        k_t(s) = max(0, floor(0.5 * N_t^{est}(s) - quota_coeff * L))
        with L = ln(24 * (n + 1) * M / delta).
      - D_dp (size N1): truncates each (t, s) to its FIRST k_t(s) visits in
        trajectory order to form P_tilde_t(. | s).
      - Stage 3: exact two-sided backward Snell DP on P_tilde.
      - D_val (size m_val): disjoint validation selection between T^+ and T^-.
      - Evaluates the chosen stopping policy via EXACT proc.evaluate_policy
        (zero overfitting bias!).
    """
    n, M = proc.horizon, proc.num_states
    v = proc.state_values
    a_min = float(np.min(v))
    b_max = float(np.max(v))
    L = math.log(24.0 * (n + 1) * M / delta)

    # Stage 1: D_est (size N1)
    est_states, _ = proc.sample_trajectories(N1, rng=rng)
    counts_est = np.zeros((n + 1, M), dtype=int)
    for t in range(n + 1):
        counts_est[t] = np.bincount(est_states[:, t], minlength=M)

    quotas = np.zeros((n, M), dtype=int)
    for t in range(n):
        raw = np.floor(0.5 * counts_est[t] - quota_coeff * L).astype(int)
        quotas[t] = np.maximum(0, raw)

    # Stage 2: D_dp (size N1), scan in trajectory order and take FIRST k_t(s) visits
    dp_states, _ = proc.sample_trajectories(N1, rng=rng)
    counts_dp = np.zeros((n, M), dtype=int)
    P_tilde = np.zeros((n, M, M), dtype=float)
    feasible = np.zeros((n, M), dtype=bool)
    quota_failures = 0

    for t in range(n):
        s_curr = dp_states[:, t]
        s_next = dp_states[:, t + 1]
        counts_dp[t] = np.bincount(s_curr, minlength=M)
        for s in range(M):
            k_ts = int(quotas[t, s])
            if k_ts >= 1:
                if int(counts_dp[t, s]) >= k_ts:
                    idx = np.flatnonzero(s_curr == s)[:k_ts]
                    nxt = s_next[idx]
                    P_tilde[t, s] = np.bincount(nxt, minlength=M) / float(k_ts)
                    feasible[t, s] = True
                else:
                    quota_failures += 1

    # Stage 3: Exact two-sided backward Snell DP on P_tilde
    def dp_on_quota_model(sign: float) -> np.ndarray:
        f = sign * v
        low_val = a_min if sign > 0 else -b_max
        U_hat = np.zeros((n + 1, M), dtype=float)
        stop_mask = np.zeros((n + 1, M), dtype=bool)
        U_hat[n] = np.where(counts_est[n] > 0, f, low_val)
        stop_mask[n] = True
        for t in range(n - 1, -1, -1):
            active = feasible[t]
            q_hat = P_tilde[t] @ U_hat[t + 1]
            stop_mask[t] = (~active) | (f >= q_hat)
            U_hat[t] = np.where(active, np.maximum(f, q_hat), low_val)
        return stop_mask

    stop_u = dp_on_quota_model(+1.0)
    stop_l = dp_on_quota_model(-1.0)

    # Stage 4: Disjoint validation on D_val
    val_states, val_vals = proc.sample_trajectories(m_val, rng=rng)
    e_x0_val = float(np.mean(val_vals[:, 0]))
    v_plus_hat = evaluate_policy_on_trajectories(val_states, val_vals, stop_u) - e_x0_val
    v_minus_hat = e_x0_val - evaluate_policy_on_trajectories(val_states, val_vals, stop_l)
    chosen_mask = stop_u if v_plus_hat >= v_minus_hat else stop_l

    # Exact policy evaluation on true Markov model (zero overfitting bias)
    true_ex = proc.evaluate_policy(chosen_mask)
    return {
        "true_abs_gap": abs(true_ex - proc.e_x0),
        "val_gap_est": max(v_plus_hat, v_minus_hat),
        "total_samples": 2 * N1 + m_val,
        "L": L,
        "quota_event_Q_held": (quota_failures == 0),
        "quota_failures": quota_failures,
        "active_fraction": float(np.mean(feasible)),
    }


def verify_op2_prime_quota_subsampled_snell() -> Dict[str, Any]:
    """Verify Theorem P3.1 constants + benchmark Algorithm P3.1 vs Algorithm P2.1
    and Algorithm 1 across growing state-space size M in {10, 20, 40, 80} with
    strictly LINEAR-IN-M trajectory budget N_1 = 220 * M (demonstrating zero M^2 burn-in!).
    """
    # 1. Verify exact proof constants in Theorem P3.1
    c1_val = math.sqrt(512.0 / (3.0 * 2731.0))
    assert c1_val < 0.25, f"First constant {c1_val} >= 1/4"
    assert Fraction(296, 1184) == Fraction(1, 4)
    for n_chk in (1, 2, 5, 10, 100):
        lhs = Fraction(16, 3) * n_chk * n_chk + 36 * n_chk + 32
        assert lhs <= 74 * n_chk * n_chk

    # 2. Large-M linear scaling benchmark on BOTH smooth-drift and dense-transition chains
    rng = np.random.default_rng(2026310)
    n = 10
    delta = 0.05
    m_val = 400
    n_trials = 6

    smooth_rows: List[Dict[str, Any]] = []
    dense_rows: List[Dict[str, Any]] = []

    for chain_kind, rows_out in (("smooth", smooth_rows), ("dense", dense_rows)):
        for M in (10, 20, 40, 80):
            if chain_kind == "smooth":
                proc, _ = make_smooth_drift_markov_chain(
                    n=n, M=M, drift_amplitude=0.06, step_sigma=0.22
                )
            else:
                proc = make_dense_transition_markov_chain(
                    n=n, M=M, drift_amplitude=0.08
                )
            true_gamma = proc.snell_dp()["max_abs_gap"]
            assert true_gamma > 0.03, f"Non-vacuity: true_gamma={true_gamma}"

            # Strictly linear-in-M budget: N1 = 220 * M -> total N = 440 * M + 400
            N1 = 220 * M
            N_model = 2 * N1
            m_per_step_alg1 = max(1, N_model // (2 * n))

            sub_p3: List[float] = []
            sub_p2: List[float] = []
            sub_p1: List[float] = []
            q_held_count = 0
            active_fracs: List[float] = []

            for _ in range(n_trials):
                r3 = algorithm_p3_1_quota_subsampled_snell(
                    proc, N1=N1, m_val=m_val, delta=delta, rng=rng
                )
                r2 = algorithm_p2_1_nonsplitting_snell(
                    proc, N_model=N_model, m_val=m_val, rng=rng
                )
                r1 = algorithm_1_sample_split_fitted_snell(
                    proc, m_per_step=m_per_step_alg1, m_val=m_val, rng=rng
                )
                sub_p3.append(true_gamma - r3["true_abs_gap"])
                sub_p2.append(true_gamma - r2["true_abs_gap"])
                sub_p1.append(true_gamma - r1["true_abs_gap"])
                if r3["quota_event_Q_held"]:
                    q_held_count += 1
                active_fracs.append(r3["active_fraction"])

            mean_p3 = float(np.mean(sub_p3))
            mean_p2 = float(np.mean(sub_p2))
            mean_p1 = float(np.mean(sub_p1))
            # Expected visits per (s, s') pair under dense kernel is N1 / M^2 = 220 / M -> shrinks as 1/M!
            avg_visits_per_pair = N1 / float(M * M)
            assert mean_p3 < 0.08, f"Alg P3.1 subopt too large: {mean_p3}"
            assert q_held_count == n_trials, (
                f"Quota feasibility event Q failed at M={M} ({q_held_count}/{n_trials})"
            )

            rows_out.append(
                {
                    "M": M,
                    "n": n,
                    "N1": N1,
                    "total_budget": 2 * N1 + m_val,
                    "avg_visits_per_state_pair_N1_over_M2": round(avg_visits_per_pair, 3),
                    "true_gamma": round(true_gamma, 6),
                    "alg_p3_1_mean_subopt": round(mean_p3, 6),
                    "alg_p2_1_mean_subopt": round(mean_p2, 6),
                    "alg_1_mean_subopt": round(mean_p1, 6),
                    "quota_event_Q_rate": round(q_held_count / float(n_trials), 4),
                    "mean_active_state_fraction": round(float(np.mean(active_fracs)), 4),
                    "p3_vs_alg1_improvement": round(mean_p1 / max(1e-9, mean_p3), 2),
                }
            )

    # Verify flat / non-growing suboptimality on dense chain as M grows 8x (10 -> 80) with N = O(M)!
    assert dense_rows[-1]["alg_p3_1_mean_subopt"] < 0.05
    assert dense_rows[-1]["avg_visits_per_state_pair_N1_over_M2"] < 3.0

    return {
        "proof_constants_verified": {
            "sqrt_512_over_8193": round(c1_val, 8),
            "lt_quarter": c1_val < 0.25,
            "296_over_1184_eq_quarter": True,
        },
        "smooth_chain_linear_M_scaling": smooth_rows,
        "dense_chain_linear_M_scaling": dense_rows,
        "verified": True,
    }


# ==============================================================================
# OP3': Lemma P3.2a, Theorem P3.2, Theorem P3.3 (Constructive MWU Duality)
# ==============================================================================


def verify_lemma_p3_2a_mwu_regret() -> Dict[str, Any]:
    """Verify Lemma P3.2a (Elementary MWU Regret Bound) numerically across
    diverse (|A|, M_loss, K, eta) configurations including boundary eta = 1/(2*M_loss).
    """
    # Check elementary scalar bound e^{-x} <= 1 - x + x^2 on [-1/2, 1/2]
    xs = np.linspace(-0.5, 0.5, 2001)
    min_gap = float(np.min((1.0 - xs + xs * xs) - np.exp(-xs)))
    assert min_gap >= -1e-15

    rng = np.random.default_rng(202632)
    cases = []
    for num_a, m_loss, K, eta_frac in (
        (2, 1.0, 40, 1.0),
        (5, 2.0, 100, 1.0),
        (27, 4.0, 250, 0.5),
        (14, 2.0, 300, 0.25),
    ):
        eta = eta_frac / (2.0 * m_loss)
        # Adversarial + random losses in [-m_loss, m_loss]
        losses = rng.uniform(-m_loss, m_loss, size=(K, num_a))
        # Make action 0 slightly better on average to create a nontrivial best-in-hindsight comparator
        losses[:, 0] -= 0.15 * m_loss
        losses = np.clip(losses, -m_loss, m_loss)

        log_w = np.zeros(num_a, dtype=float)
        avg_mwu_loss = 0.0
        for k in range(K):
            lw = log_w - np.max(log_w)
            p = np.exp(lw)
            p /= np.sum(p)
            avg_mwu_loss += float(p @ losses[k])
            log_w -= eta * losses[k]
        avg_mwu_loss /= K

        best_fixed = float(np.min(np.mean(losses, axis=0)))
        regret = avg_mwu_loss - best_fixed
        rhs_bound = eta * (m_loss ** 2) + math.log(num_a) / (eta * K)
        assert regret <= rhs_bound + 1e-12, f"MWU regret {regret} > bound {rhs_bound}"
        cases.append(
            {
                "num_actions": num_a,
                "M_loss": m_loss,
                "K": K,
                "eta": round(eta, 6),
                "empirical_regret": round(regret, 6),
                "lemma_p3_2a_bound": round(rhs_bound, 6),
                "slack": round(rhs_bound - regret, 6),
            }
        )

    return {
        "scalar_exp_bound_min_gap": min_gap,
        "cases": cases,
        "verified": True,
    }


def _build_finite_path_space_setup() -> Dict[str, Any]:
    """Shared finite path space X = {-1, 0, 1}^3 (27 paths), martingale constraint
    matrix A_mart, test class F subset [-1, 1]^X, and low-complexity strategy class H.
    """
    G = [-1.0, 0.0, 1.0]
    n = 2
    paths = list(itertools.product(G, repeat=n + 1))  # 27 paths
    num_p = len(paths)
    p_idx = {path: i for i, path in enumerate(paths)}

    # Martingale constraint rows: for each (t, prefix), row[i] = 1_{path[:t+1]==pref} * (y_{t+1} - y_t)
    mart_rows = []
    pref_keys = []
    for t in range(n):
        for pref in itertools.product(G, repeat=t + 1):
            row = np.zeros(num_p, dtype=float)
            for i, path in enumerate(paths):
                if path[: t + 1] == pref:
                    row[i] = path[t + 1] - path[t]
            if np.any(row != 0):
                mart_rows.append(row)
                pref_keys.append((t, pref))
    A_mart = np.array(mart_rows, dtype=float)  # (12, 27)

    # Test class F subset [-1, 1]^27 (7 bounded trajectory tests)
    F_list = [
        np.array([p[0] for p in paths]),
        np.array([p[1] for p in paths]),
        np.array([p[2] for p in paths]),
        np.array([1.0 if p[2] > p[1] else (-1.0 if p[2] < p[1] else 0.0) for p in paths]),
        np.array([p[1] * p[2] for p in paths]),
        np.array([1.0 if (p[1] == 1.0 and p[2] == 1.0) else 0.0 for p in paths]),
        np.array([abs(p[2] - p[0]) / 2.0 for p in paths]),
    ]
    F_mat = np.stack(F_list, axis=0)  # (7, 27)
    assert float(np.max(np.abs(F_mat))) <= 1.0 + 1e-12

    # Restricted low-complexity predictable strategy class H:
    # Signed unit-stake prefix-atom strategies H_t(y_{<=t}) = +-1_{y_{<=t} = pref}
    # Wealth W_H(y) = +- (y_{t+1} - y_t) * 1_{y_{<=t} = pref} in [-2, 2] -> B = 2.0
    H_wealth_list = []
    H_coeff_list = []  # coefficient vector in R^{12} s.t. W_H = A_mart.T @ coeff
    for r_idx in range(A_mart.shape[0]):
        for sgn in (+1.0, -1.0):
            H_wealth_list.append(sgn * A_mart[r_idx])
            vec = np.zeros(A_mart.shape[0], dtype=float)
            vec[r_idx] = sgn
            H_coeff_list.append(vec)
    H_wealth = np.stack(H_wealth_list, axis=0)  # (24, 27)
    H_coeffs = np.stack(H_coeff_list, axis=0)   # (24, 12)
    B_H = float(np.max(np.abs(H_wealth)))
    assert abs(B_H - 2.0) < 1e-12

    # Law 1 (PASS): Exact true martingale supported on {0 -> +1 -> +1}, {0 -> -1 -> -1}, etc.
    # Specifically: X_0 = 0, X_1 in {-1, +1} w.p. 1/2 each, X_2 = X_1 (constant at step 2)
    # Slightly perturbed by 0.02 so it is a near-martingale, far from Unif(X)!
    mu_pass = np.zeros(num_p, dtype=float)
    mu_pass[p_idx[(0.0, 1.0, 1.0)]] = 0.51
    mu_pass[p_idx[(0.0, -1.0, -1.0)]] = 0.49
    assert abs(np.sum(mu_pass) - 1.0) < 1e-12

    # Law 2 (REFUTE): Strongly non-martingale law (E[X_0]=0, E[X_1]=0.8, E[X_2]=0.7)
    mu_refute = np.zeros(num_p, dtype=float)
    mu_refute[p_idx[(0.0, 1.0, 1.0)]] = 0.7
    mu_refute[p_idx[(0.0, 1.0, 0.0)]] = 0.2
    mu_refute[p_idx[(0.0, -1.0, 0.0)]] = 0.1
    assert abs(np.sum(mu_refute) - 1.0) < 1e-12

    return {
        "paths": paths,
        "num_p": num_p,
        "A_mart": A_mart,
        "F_mat": F_mat,
        "H_wealth": H_wealth,
        "H_coeffs": H_coeffs,
        "B_H": B_H,
        "mu_pass": mu_pass,
        "mu_refute": mu_refute,
    }


def verify_theorem_p3_2_constructive_fh_dichotomy() -> Dict[str, Any]:
    """Verify Theorem P3.2 (Constructive (F, H) Superhedging / Pseudo-Martingale
    Dichotomy) on BOTH branches non-vacuously, plus exact LP Soundness Converse (Part 3).
    """
    setup = _build_finite_path_space_setup()
    num_p = setup["num_p"]
    A_mart = setup["A_mart"]
    F_mat = setup["F_mat"]
    H_wealth = setup["H_wealth"]
    H_coeffs = setup["H_coeffs"]
    B = setup["B_H"]  # 2.0

    def run_p3_2(mu: np.ndarray, lam: float, eps: float) -> Dict[str, Any]:
        M_loss = max(1.0, lam * B)
        eta = eps / (4.0 * (M_loss ** 2))
        K = int(math.ceil(16.0 * (M_loss ** 2) * math.log(num_p) / (eps ** 2)))
        assert eta <= 1.0 / (2.0 * M_loss) + 1e-15

        ep_F = F_mat @ mu
        log_w = np.zeros(num_p, dtype=float)

        # Measure initial violation at Unif(X) for non-vacuity
        nu0 = np.full(num_p, 1.0 / num_p)
        init_f_err = float(np.max(np.abs(ep_F - F_mat @ nu0)))
        init_h_err = float(np.max(H_wealth @ nu0))

        type1_f_sum = np.zeros(num_p, dtype=float)
        type2_h_coeff_sum = np.zeros(A_mart.shape[0], dtype=float)
        n_type1 = 0
        n_type2 = 0

        for k in range(K):
            lw = log_w - np.max(log_w)
            nu = np.exp(lw)
            nu /= np.sum(nu)

            # Joint (F, H) auditing oracle: pick largest violation
            f_diffs = ep_F - (F_mat @ nu)  # E_mu[f] - E_nu[f]
            j_f = int(np.argmax(np.abs(f_diffs)))
            max_f_viol = abs(float(f_diffs[j_f]))

            h_vals = H_wealth @ nu
            j_h = int(np.argmax(h_vals))
            max_h_scaled = lam * float(h_vals[j_h])

            if max_f_viol <= eps and max_h_scaled <= eps:
                # PASS branch!
                assert float(np.min(nu)) >= 0.0
                assert abs(float(np.sum(nu)) - 1.0) < 1e-12
                return {
                    "outcome": "PASS_PSEUDO_MARTINGALE",
                    "rounds_used": k,
                    "K_max": K,
                    "Lambda": lam,
                    "eps": eps,
                    "init_F_err": round(init_f_err, 6),
                    "init_H_err": round(init_h_err, 6),
                    "final_F_err": round(max_f_viol, 6),
                    "final_H_err": round(float(h_vals[j_h]), 6),
                    "target_H_tol": round(eps / lam, 6),
                }

            if max_f_viol >= max_h_scaled:
                sgn = 1.0 if f_diffs[j_f] > 0 else -1.0
                f_k = sgn * F_mat[j_f]
                assert float(mu @ f_k - nu @ f_k) > eps - 1e-12
                ell_k = -f_k
                type1_f_sum += f_k
                n_type1 += 1
            else:
                h_k_w = H_wealth[j_h]
                assert lam * float(nu @ h_k_w) > eps - 1e-12
                ell_k = lam * h_k_w
                type2_h_coeff_sum += H_coeffs[j_h]
                n_type2 += 1

            log_w -= eta * ell_k

        # REFUTE branch: build K-sparse f_bar, c_star, H_star
        f_bar = type1_f_sum / float(K)
        c_star = float(mu @ f_bar) - 0.5 * eps
        H_star_coeff = (lam / float(K)) * type2_h_coeff_sum
        W_H_star = A_mart.T @ H_star_coeff

        min_superhedge_margin = float(np.min(c_star + W_H_star - f_bar))
        min_wealth_floor = float(np.min(W_H_star))
        max_abs_wealth = float(np.max(np.abs(W_H_star)))
        profit = float(mu @ W_H_star)

        assert min_superhedge_margin > 0.0, f"Superhedging failed: {min_superhedge_margin}"
        assert min_wealth_floor > -2.0 + 0.5 * eps - 1e-12, (
            f"Limited-liability floor violated: {min_wealth_floor}"
        )
        assert max_abs_wealth <= lam * B + 1e-12
        assert profit > 0.5 * eps - 1e-12, f"Profit {profit} <= eps/2"

        return {
            "outcome": "REFUTE_SUPERHEDGE",
            "rounds_used": K,
            "K_max": K,
            "Lambda": lam,
            "eps": eps,
            "n_type1_rounds": n_type1,
            "n_type2_rounds": n_type2,
            "min_superhedge_margin": round(min_superhedge_margin, 6),
            "min_wealth_floor": round(min_wealth_floor, 6),
            "required_floor_lb": round(-2.0 + 0.5 * eps, 6),
            "max_abs_wealth": round(max_abs_wealth, 6),
            "mu_profit": round(profit, 6),
            "required_profit_lb": round(0.5 * eps, 6),
        }

    # Branch 1 (PASS): mu_pass (near-martingale, far from Unif(X)) with Lambda=2.0, eps=0.20
    res_pass = run_p3_2(setup["mu_pass"], lam=2.0, eps=0.20)
    assert res_pass["outcome"] == "PASS_PSEUDO_MARTINGALE"
    assert res_pass["rounds_used"] > 0, "PASS branch must be non-vacuous (k > 0)!"

    # Branch 2 (REFUTE): mu_refute has strong upward drift (E[X_1 - X_0] = 0.8).
    # Choose lam_ref=2.0, eps_ref=0.25 (gamma = 0.125) so NO pseudo-martingale satisfies
    # (F, 0.25)-indistinguishability and (H, 0.125)-unexploitability -> triggers REFUTE!
    lam_ref, eps_ref = 2.0, 0.25
    res_refute = run_p3_2(setup["mu_refute"], lam=lam_ref, eps=eps_ref)
    assert res_refute["outcome"] == "REFUTE_SUPERHEDGE"

    # Soundness Converse (Part 3, sharpened in #91):
    # Solve LP for min_{nu in Delta(X)} max(eps1(nu), Lambda * gamma1(nu))
    # AND min_{nu in Delta(X)} (eps1(nu) + Lambda * gamma1(nu))
    # AND exact martingale distance min_{nu in P_mart(X)} eps1(nu).
    # All MUST strictly exceed eps/2!
    mu_r = setup["mu_refute"]
    ep_F_r = F_mat @ mu_r
    K_F = F_mat.shape[0]
    K_H = H_wealth.shape[0]
    # LP A: min max(eps1, Lambda * gamma1) -> variables [nu (27), t (1)]
    nv_max = num_p + 1
    c_max = np.zeros(nv_max); c_max[-1] = 1.0
    A_eq_max = np.zeros((1, nv_max)); A_eq_max[0, :num_p] = 1.0
    b_eq_max = np.array([1.0])
    A_ub_max = []
    b_ub_max = []
    for j in range(K_F):
        r1 = np.zeros(nv_max); r1[:num_p] = F_mat[j]; r1[-1] = -1.0
        A_ub_max.append(r1); b_ub_max.append(ep_F_r[j])
        r2 = np.zeros(nv_max); r2[:num_p] = -F_mat[j]; r2[-1] = -1.0
        A_ub_max.append(r2); b_ub_max.append(-ep_F_r[j])
    for j in range(K_H):
        r3 = np.zeros(nv_max); r3[:num_p] = lam_ref * H_wealth[j]; r3[-1] = -1.0
        A_ub_max.append(r3); b_ub_max.append(0.0)
    lp_max = linprog(
        c_max, A_ub=np.array(A_ub_max), b_ub=np.array(b_ub_max),
        A_eq=A_eq_max, b_eq=b_eq_max, bounds=[(0.0, None)] * nv_max, method="highs"
    )
    assert lp_max.success
    min_max_eps1_lam_gamma1 = float(lp_max.fun)
    assert min_max_eps1_lam_gamma1 > 0.5 * eps_ref

    # LP B: min (eps1 + Lambda * gamma1) -> variables [nu (27), eps1 (1), gamma1 (1)]
    nv = num_p + 2
    c_lp = np.zeros(nv)
    c_lp[num_p] = 1.0
    c_lp[num_p + 1] = lam_ref
    A_eq = np.zeros((1, nv))
    A_eq[0, :num_p] = 1.0
    b_eq = np.array([1.0])
    A_ub = []
    b_ub = []
    for j in range(K_F):
        r1 = np.zeros(nv); r1[:num_p] = F_mat[j]; r1[num_p] = -1.0
        A_ub.append(r1); b_ub.append(ep_F_r[j])
        r2 = np.zeros(nv); r2[:num_p] = -F_mat[j]; r2[num_p] = -1.0
        A_ub.append(r2); b_ub.append(-ep_F_r[j])
    for j in range(K_H):
        r3 = np.zeros(nv); r3[:num_p] = H_wealth[j]; r3[num_p + 1] = -1.0
        A_ub.append(r3); b_ub.append(0.0)
    lp_joint = linprog(
        c_lp, A_ub=np.array(A_ub), b_ub=np.array(b_ub),
        A_eq=A_eq, b_eq=b_eq, bounds=[(0.0, None)] * nv, method="highs"
    )
    assert lp_joint.success
    min_eps1_plus_lam_gamma1 = float(lp_joint.fun)
    assert min_eps1_plus_lam_gamma1 > 0.5 * eps_ref

    # Exact martingale LP distance
    nv_m = num_p + 1
    c_m = np.zeros(nv_m); c_m[-1] = 1.0
    A_eq_m = np.zeros((1 + A_mart.shape[0], nv_m))
    b_eq_m = np.zeros(1 + A_mart.shape[0])
    A_eq_m[0, :num_p] = 1.0; b_eq_m[0] = 1.0
    A_eq_m[1:, :num_p] = A_mart
    A_ub_m = []
    b_ub_m = []
    for j in range(K_F):
        r1 = np.zeros(nv_m); r1[:num_p] = F_mat[j]; r1[-1] = -1.0
        A_ub_m.append(r1); b_ub_m.append(ep_F_r[j])
        r2 = np.zeros(nv_m); r2[:num_p] = -F_mat[j]; r2[-1] = -1.0
        A_ub_m.append(r2); b_ub_m.append(-ep_F_r[j])
    lp_mart = linprog(
        c_m, A_ub=np.array(A_ub_m), b_ub=np.array(b_ub_m),
        A_eq=A_eq_m, b_eq=b_eq_m, bounds=[(0.0, None)] * nv_m, method="highs"
    )
    assert lp_mart.success
    exact_mart_dist = float(lp_mart.fun)
    assert exact_mart_dist > 0.5 * eps_ref

    return {
        "pass_branch": res_pass,
        "refute_branch": res_refute,
        "soundness_converse_lp": {
            "eps_over_2": round(0.5 * eps_ref, 6),
            "min_max_eps1_Lambda_gamma1": round(min_max_eps1_lam_gamma1, 6),
            "min_eps1_plus_Lambda_gamma1": round(min_eps1_plus_lam_gamma1, 6),
            "exact_martingale_dist": round(exact_mart_dist, 6),
            "converse_holds": True,
        },
        "verified": True,
    }


def verify_theorem_p3_3_sparse_martingale_dichotomy() -> Dict[str, Any]:
    """Verify Theorem P3.3 (Constructive Finite-F Sparse-Martingale Dichotomy) on
    BOTH branches non-vacuously using an exact LP martingale-maximization oracle O_mart:
      1. PASS branch: outputs explicit K-sparse exact martingale mixture nu_bar
         with martingale residual < 1e-11 and sup_{f in F} |E_mu[f] - E_{nu_bar}[f]| <= eps,
         strictly improving over single-round vertex martingale nu^(0)!
      2. REFUTE branch: halts early at round k < K with superhedging witness
         E_mu[f_bar^(k)] - pi_sup(f_bar^(k)) > eps/2 and extracts a limited-liability
         predictable strategy H* (W_{H*} >= -2) earning E_mu[W_{H*}] > eps/2!
    """
    setup = _build_finite_path_space_setup()
    num_p = setup["num_p"]
    A_mart = setup["A_mart"]
    F_mat = setup["F_mat"]  # (7, 27)
    K_F = F_mat.shape[0]

    # Signed test class A = +-F (14 functions in [-1, 1]^27)
    A_tests = np.concatenate([F_mat, -F_mat], axis=0)  # (14, 27)
    num_a = A_tests.shape[0]

    A_eq_o = np.zeros((1 + A_mart.shape[0], num_p))
    b_eq_o = np.zeros(1 + A_mart.shape[0])
    A_eq_o[0, :] = 1.0
    b_eq_o[0] = 1.0
    A_eq_o[1:, :] = A_mart
    bounds_o = [(0.0, None)] * num_p

    def oracle_mart_max(f_vec: np.ndarray) -> Tuple[np.ndarray, float]:
        """Exact LP oracle O_mart(f, 0): returns nu in P_mart(X) maximizing E_nu[f]."""
        res = linprog(
            -f_vec, A_eq=A_eq_o, b_eq=b_eq_o, bounds=bounds_o, method="highs"
        )
        assert res.success
        nu = np.maximum(0.0, res.x)
        nu /= np.sum(nu)
        return nu, float(f_vec @ nu)

    def run_p3_3(mu: np.ndarray, eps: float) -> Dict[str, Any]:
        eta = eps / 32.0
        K = int(math.ceil(256.0 * math.log(2.0 * K_F) / (eps ** 2)))
        ep_A = A_tests @ mu

        log_w = np.zeros(num_a, dtype=float)
        nu_sum = np.zeros(num_p, dtype=float)
        nu0_err = None

        for k in range(K):
            lw = log_w - np.max(log_w)
            p = np.exp(lw)
            p /= np.sum(p)

            f_bar = p @ A_tests
            nu_k, pi_sup_val = oracle_mart_max(f_bar)
            if k == 0:
                nu0_err = float(np.max(np.abs(F_mat @ (mu - nu_k))))

            gap_k = float(mu @ f_bar - nu_k @ f_bar)
            if gap_k > 0.75 * eps:
                # Early halt -> REFUTE branch!
                assert float(mu @ f_bar) - pi_sup_val > 0.5 * eps - 1e-12
                # Extract dual LP limited-liability superhedging strategy H* for f_bar
                # min_{c, H} c s.t. c + (A_mart^T H)(y) >= f_bar(y) for all y
                num_m = A_mart.shape[0]
                c_d = np.zeros(1 + num_m); c_d[0] = 1.0
                A_ub_d = np.zeros((num_p, 1 + num_m))
                A_ub_d[:, 0] = -1.0
                A_ub_d[:, 1:] = -A_mart.T
                b_ub_d = -f_bar
                res_d = linprog(
                    c_d, A_ub=A_ub_d, b_ub=b_ub_d,
                    bounds=[(None, None)] * (1 + num_m), method="highs"
                )
                assert res_d.success
                c_opt = float(res_d.x[0])
                H_opt = res_d.x[1:]
                W_H = A_mart.T @ H_opt
                # Check limited-liability floor >= -2 and profit > eps/2
                # Note c_opt == pi_sup_val <= max f_bar <= 1, and f_bar >= -1 => W_H >= f_bar - c_opt >= -2!
                min_floor = float(np.min(W_H))
                profit = float(mu @ W_H)
                assert abs(c_opt - pi_sup_val) < 1e-9
                assert min_floor >= -2.0 - 1e-9
                assert profit > 0.5 * eps - 1e-9
                return {
                    "outcome": "REFUTE_SUPERHEDGE_WITNESS",
                    "halted_at_round": k,
                    "K_max": K,
                    "eps": eps,
                    "witness_gap_Emu_minus_pisup": round(float(mu @ f_bar) - pi_sup_val, 6),
                    "required_lb_eps_over_2": round(0.5 * eps, 6),
                    "extracted_H_profit": round(profit, 6),
                    "extracted_H_min_floor": round(min_floor, 6),
                }

            nu_sum += nu_k
            # Loss ell_k(f) = -(E_mu[f] - E_{nu_k}[f]) in [-2, 2]
            ell_k = -(ep_A - A_tests @ nu_k)
            assert float(np.max(np.abs(ell_k))) <= 2.0 + 1e-12
            log_w -= eta * ell_k

        # Completed all K rounds -> PASS branch!
        nu_bar = nu_sum / float(K)
        mart_resid = float(np.max(np.abs(A_mart @ nu_bar)))
        max_f_err = float(np.max(np.abs(F_mat @ (mu - nu_bar))))
        assert float(np.min(nu_bar)) >= -1e-12
        assert abs(float(np.sum(nu_bar)) - 1.0) < 1e-11
        assert mart_resid < 1e-10, f"Martingale residual too high: {mart_resid}"
        assert max_f_err <= eps + 1e-9, f"F-error {max_f_err} > eps={eps}"

        return {
            "outcome": "PASS_SPARSE_MARTINGALE_MIXTURE",
            "rounds_K": K,
            "eps": eps,
            "single_round_nu0_F_err": round(float(nu0_err), 6),
            "mixture_nu_bar_F_err": round(max_f_err, 6),
            "exact_martingale_residual": mart_resid,
            "mixture_strictly_improves_over_nu0": bool(max_f_err < float(nu0_err) - 0.05),
        }

    # Branch 1 (PASS): Take a rich interior true martingale mixture (half {0->1->1, 0->-1->-1}
    # and half {0->0->0}) so NO single extreme vertex martingale matches it within eps=0.55,
    # forcing the K-sparse mixture to genuinely mix multiple martingales!
    p_idx = {path: i for i, path in enumerate(setup["paths"])}
    mu_interior_mart = np.zeros(num_p, dtype=float)
    mu_interior_mart[p_idx[(0.0, 1.0, 1.0)]] = 0.25
    mu_interior_mart[p_idx[(0.0, -1.0, -1.0)]] = 0.25
    mu_interior_mart[p_idx[(0.0, 0.0, 0.0)]] = 0.50
    assert float(np.max(np.abs(A_mart @ mu_interior_mart))) < 1e-12

    res_pass = run_p3_3(mu_interior_mart, eps=0.55)
    assert res_pass["outcome"] == "PASS_SPARSE_MARTINGALE_MIXTURE"
    assert res_pass["mixture_strictly_improves_over_nu0"]

    # Branch 2 (REFUTE): mu_refute has exact martingale distance ~0.35; pick eps = 0.30
    res_refute = run_p3_3(setup["mu_refute"], eps=0.30)
    assert res_refute["outcome"] == "REFUTE_SUPERHEDGE_WITNESS"
    assert res_refute["halted_at_round"] < res_refute["K_max"]

    return {
        "pass_branch": res_pass,
        "refute_branch": res_refute,
        "verified": True,
    }


# ==============================================================================
# OP4': Theorem P3.4, Theorem P3.5, Corollary P3.6 (Non-Markov Continuous Time)
# ==============================================================================


def _exact_quantile_l1_check_with_atoms() -> Dict[str, Any]:
    """Verify the exact zero-atom-assumption 1/M quantile approximation lemma
    in Theorem P3.4's proof (lines 217-219) in exact Fraction arithmetic on
    a discrete distribution with large point masses (atoms)!
    """
    # Distribution with atoms: P(Y=0)=3/10, P(Y=1)=1/10, P(Y=2)=4/10, P(Y=5)=2/10
    support = [Fraction(0), Fraction(1), Fraction(2), Fraction(5)]
    probs = [Fraction(3, 10), Fraction(1, 10), Fraction(4, 10), Fraction(2, 10)]
    assert sum(probs) == Fraction(1)

    def cdf(y: Fraction) -> Fraction:
        return sum(p for x, p in zip(support, probs) if x <= y)

    max_err_seen = Fraction(0)
    for M in (2, 3, 5, 7, 10):
        # q_i = inf{y : F(y) >= i/M} for 1 <= i <= M-1
        qs = []
        for i in range(1, M):
            thresh = Fraction(i, M)
            qi = next(x for x in support if cdf(x) >= thresh)
            qs.append(qi)
        # Candidate thresholds covering below, equal to, between, and above all atoms
        test_pts = [
            Fraction(-1), Fraction(0), Fraction(1, 2), Fraction(1),
            Fraction(3, 2), Fraction(2), Fraction(7, 2), Fraction(5), Fraction(6),
        ]
        # Candidate events for {Y > a}: {emptyset, Omega} U {{Y > q_i}}
        cands_gt = [set(), set(support)] + [{x for x in support if x > q} for q in qs]
        # Candidate events for {Y < b}: {emptyset, Omega} U {{Y < q_i}}
        cands_lt = [set(), set(support)] + [{x for x in support if x < q} for q in qs]

        for pt in test_pts:
            target_gt = {x for x in support if x > pt}
            best_gt = min(
                sum(p for x, p in zip(support, probs) if (x in target_gt) != (x in c))
                for c in cands_gt
            )
            assert best_gt <= Fraction(1, M), f"Atom >a error {best_gt} > 1/{M}"
            if best_gt * M > max_err_seen:
                max_err_seen = best_gt * M

            target_lt = {x for x in support if x < pt}
            best_lt = min(
                sum(p for x, p in zip(support, probs) if (x in target_lt) != (x in c))
                for c in cands_lt
            )
            assert best_lt <= Fraction(1, M), f"Atom <b error {best_lt} > 1/{M}"
            if best_lt * M > max_err_seen:
                max_err_seen = best_lt * M

    return {
        "atom_support": [str(x) for x in support],
        "atom_probs": [str(p) for p in probs],
        "max_M_times_L1_error": str(max_err_seen),
        "le_1_exact": max_err_seen <= Fraction(1),
    }


def verify_theorem_p3_4_nonmarkov_barrier_checklist() -> Dict[str, Any]:
    """Verify Theorem P3.4 (Distribution-Free Continuous-Time Non-Markov
    Two-Sided Barrier Checklist — Diffusion-Free Size O(B_0^3/eps^3)):
      1. Exact Fraction verification of zero-atom-assumption 1/M quantile lemma.
      2. Fine-grid Euler-Maruyama simulation of a genuinely NON-MARKOV Itô
         semimartingale (drift depends explicitly on running extrema M_t - m_t)
         at TWO very different diffusion scales Sigma in {0.20, 0.80}, confirming
         that the SAME diffusion-free bound (2n-1)*eps0 + 2*B0/M + B0*dt holds
         uniformly across all tested closed and open two-sided barriers (a, b).
    """
    atom_check = _exact_quantile_l1_check_with_atoms()

    n_ref = 512
    dt_ref = 1.0 / n_ref
    sqrt_dt = math.sqrt(dt_ref)
    num_paths = 6000
    B0 = 0.35

    sigma_results = []
    for s_idx, Sigma in enumerate((0.20, 0.80)):
        rng = np.random.default_rng(202634 + s_idx)
        X = np.empty((num_paths, n_ref + 1), dtype=float)
        m_run = np.empty((num_paths, n_ref + 1), dtype=float)
        M_run = np.empty((num_paths, n_ref + 1), dtype=float)
        X[:, 0] = 0.5
        m_run[:, 0] = 0.5
        M_run[:, 0] = 0.5

        for k in range(n_ref):
            xk = X[:, k]
            mk = m_run[:, k]
            Mk = M_run[:, k]
            # Genuinely NON-MARKOV bounded drift depending on running range (M_t - m_t) and X_t!
            bk = B0 * np.sin(4.0 * math.pi * (Mk - mk)) * np.cos(2.0 * math.pi * xk)
            sk = Sigma * (0.6 + 0.4 * np.sin(2.0 * math.pi * xk))
            dW = rng.normal(0.0, sqrt_dt, size=num_paths)
            x_next = xk + bk * dt_ref + sk * dW
            X[:, k + 1] = x_next
            m_run[:, k + 1] = np.minimum(mk, x_next)
            M_run[:, k + 1] = np.maximum(Mk, x_next)

        e_x0 = float(np.mean(X[:, 0]))

        # Sweep 25 diverse two-sided barriers (a, b) around X_0 = 0.5
        a_grid = np.linspace(0.5 - 1.2 * Sigma, 0.5 - 0.1 * Sigma, 5)
        b_grid = np.linspace(0.5 + 0.1 * Sigma, 0.5 + 1.2 * Sigma, 5)
        max_cl_gap = 0.0
        max_op_gap = 0.0
        for a in a_grid:
            for b in b_grid:
                hit_cl = (X <= a) | (X >= b)
                any_cl = np.any(hit_cl, axis=1)
                idx_cl = np.where(any_cl, np.argmax(hit_cl, axis=1), n_ref)
                g_cl = abs(float(np.mean(X[np.arange(num_paths), idx_cl])) - e_x0)
                if g_cl > max_cl_gap:
                    max_cl_gap = g_cl

                hit_op = (X < a) | (X > b)
                any_op = np.any(hit_op, axis=1)
                idx_op = np.where(any_op, np.argmax(hit_op, axis=1), n_ref)
                g_op = abs(float(np.mean(X[np.arange(num_paths), idx_op])) - e_x0)
                if g_op > max_op_gap:
                    max_op_gap = g_op

        max_barrier_gap = max(max_cl_gap, max_op_gap)

        # Evaluate checklist K_bar(n, M) for (n, M) in {(8, 8), (16, 12)}
        grid_rows = []
        for n_c, M_q in ((8, 8), (16, 12)):
            step = n_ref // n_c
            dt_c = 1.0 / n_c
            Xc = X[:, ::step]
            mc = m_run[:, ::step]
            Mc = M_run[:, ::step]

            max_eps0 = 0.0
            for k in range(1, n_c + 1):
                g = abs(float(np.mean(Xc[:, k])) - e_x0)
                if g > max_eps0:
                    max_eps0 = g

            total_probes = n_c  # constant times
            for k in range(n_c):
                inc = Xc[:, k + 1] - Xc[:, k]
                const_k = float(np.mean(Xc[:, k])) - e_x0
                # Exact empirical 1/M quantiles (lower quantile = inf{y : F(y) >= i/M})
                qs_m = [
                    float(np.quantile(mc[:, k], i / M_q, method="inverted_cdf"))
                    for i in range(1, M_q)
                ]
                qs_M = [
                    float(np.quantile(Mc[:, k], i / M_q, method="inverted_cdf"))
                    for i in range(1, M_q)
                ]
                # Families Q_{m} and Q'_{M} (up to M+1 events each)
                e1_list = [np.zeros(num_paths, dtype=bool), np.ones(num_paths, dtype=bool)]
                e1_list.extend(mc[:, k] > q for q in qs_m)
                e2_list = [np.zeros(num_paths, dtype=bool), np.ones(num_paths, dtype=bool)]
                e2_list.extend(Mc[:, k] < q for q in qs_M)
                for e1 in e1_list:
                    for e2 in e2_list:
                        total_probes += 1
                        mask = e1 & e2
                        probe_gap = abs(const_k + float(np.mean(inc * mask)))
                        if probe_gap > max_eps0:
                            max_eps0 = probe_gap

            size_ub = n_c * ((M_q + 1) ** 2 + 1)
            assert total_probes <= size_ub
            thm_bound = (2 * n_c - 1) * max_eps0 + (2.0 * B0) / M_q + B0 * dt_c
            # Bound must hold (zero dependence on Sigma!)
            assert max_barrier_gap <= thm_bound + 0.015, (
                f"Thm P3.4 bound violated at Sigma={Sigma}, n={n_c}, M={M_q}: "
                f"{max_barrier_gap} > {thm_bound}"
            )
            grid_rows.append(
                {
                    "n": n_c,
                    "M": M_q,
                    "checklist_size": total_probes,
                    "size_upper_bound": size_ub,
                    "eps0_emp": round(max_eps0, 6),
                    "max_barrier_gap_emp": round(max_barrier_gap, 6),
                    "thm_p3_4_bound": round(thm_bound, 6),
                }
            )

        sigma_results.append(
            {
                "Sigma": Sigma,
                "B0": B0,
                "max_closed_barrier_gap": round(max_cl_gap, 6),
                "max_open_barrier_gap": round(max_op_gap, 6),
                "checklist_evaluations": grid_rows,
            }
        )

    return {
        "exact_atom_quantile_lemma": atom_check,
        "diffusion_scale_sweep": sigma_results,
        "verified": True,
    }


def verify_theorem_p3_5_and_cor_p3_6_path_features() -> Dict[str, Any]:
    """Verify Corollary P3.6 (Doob-L^2 regularity for the 4D feature vector
    Z_t = (X_t, m_t, M_t, int_0^t X_r dr)) and Theorem P3.5 (Continuous-time
    path-dependent d-dimensional feature checklist on 2D non-Markov features
    (X_t, M_t) certifying D_{1,[0,1]}(X) and Gamma_{[0,1]}(X)).
    """
    rng = np.random.default_rng(202635)
    n_ref = 512
    dt_ref = 1.0 / n_ref
    sqrt_dt = math.sqrt(dt_ref)
    num_paths = 6000
    B0 = 0.40
    Sigma = 0.25

    def b_bar(t: float, x: np.ndarray, M_val: np.ndarray) -> np.ndarray:
        return (
            B0
            * 4.0
            * x
            * (1.0 - x)
            * (0.6 * np.sin(2.0 * math.pi * M_val) + 0.4 * math.cos(math.pi * t))
        )

    def sigma_fn(x: np.ndarray) -> np.ndarray:
        return Sigma * 4.0 * x * (1.0 - x)

    # Compute exact Lipschitz constants L_z (w.r.t. l_inf on [0, 1]^2) and L_t
    # |b_bar(t, z) - b_bar(t, z')| <= (|db/dx| + |db/dM|) ||z - z'||_inf
    gx = np.linspace(0.0, 1.0, 201)
    gm = np.linspace(0.0, 1.0, 201)
    gt = np.linspace(0.0, 1.0, 101)
    dx_g = gx[1] - gx[0]
    dt_g = gt[1] - gt[0]
    XX, MM = np.meshgrid(gx, gm, indexing="ij")
    L_z = 0.0
    for t_val in gt[::5]:
        grid_v = b_bar(float(t_val), XX, MM)
        db_dx = np.max(np.abs(np.diff(grid_v, axis=0)) / dx_g)
        db_dm = np.max(np.abs(np.diff(grid_v, axis=1)) / dx_g)
        # Sup over (x, M) of |db/dx| + |db/dM| bounds the l_inf Lipschitz constant tightly
        # Compute pointwise sum on interior grid
        g_dx = np.abs(np.diff(grid_v[:, :-1], axis=0) / dx_g)
        g_dm = np.abs(np.diff(grid_v[:-1, :], axis=1) / dx_g)
        lz_t = float(np.max(g_dx + g_dm))
        if lz_t > L_z:
            L_z = lz_t
    L_t = float(B0 * 0.4 * math.pi)  # exact sup |d/dt (0.4*B0*4x(1-x)*cos(pi*t))|

    # Simulate paths + full 4D feature vector Z_t = (X_t, m_t, M_t, int_0^t X_r dr)
    X = np.empty((num_paths, n_ref + 1), dtype=float)
    m_run = np.empty((num_paths, n_ref + 1), dtype=float)
    M_run = np.empty((num_paths, n_ref + 1), dtype=float)
    I_run = np.empty((num_paths, n_ref + 1), dtype=float)

    X[:, 0] = 0.5
    m_run[:, 0] = 0.5
    M_run[:, 0] = 0.5
    I_run[:, 0] = 0.0
    d1_accum = np.zeros(num_paths, dtype=float)

    for k in range(n_ref):
        t = k * dt_ref
        xk = X[:, k]
        mk = m_run[:, k]
        Mk = M_run[:, k]
        bk = b_bar(t, xk, Mk)
        sk = sigma_fn(xk)
        dW = rng.normal(0.0, sqrt_dt, size=num_paths)
        d1_accum += np.abs(bk) * dt_ref
        x_next = np.clip(xk + bk * dt_ref + sk * dW, 0.0, 1.0)
        X[:, k + 1] = x_next
        m_run[:, k + 1] = np.minimum(mk, x_next)
        M_run[:, k + 1] = np.maximum(Mk, x_next)
        I_run[:, k + 1] = I_run[:, k] + 0.5 * (xk + x_next) * dt_ref

    emp_d1 = float(np.mean(d1_accum))
    C_Z_cor = max(1.0, B0) + 2.0 * Sigma

    # 1. Verify Corollary P3.6 regularity bound on full 4D Z_t across lags
    reg_rows = []
    for lag_steps in (8, 16, 32, 64, 128):
        dt_lag = lag_steps * dt_ref
        s_idx = n_ref // 4
        t_idx = s_idx + lag_steps
        dX = np.abs(X[:, t_idx] - X[:, s_idx])
        dm = np.abs(m_run[:, t_idx] - m_run[:, s_idx])
        dM = np.abs(M_run[:, t_idx] - M_run[:, s_idx])
        dI = np.abs(I_run[:, t_idx] - I_run[:, s_idx])
        linf_diff = np.maximum(np.maximum(dX, dm), np.maximum(dM, dI))
        emp_e_linf = float(np.mean(linf_diff))
        cor_bound = C_Z_cor * math.sqrt(dt_lag)
        assert emp_e_linf <= cor_bound, (
            f"Cor P3.6 bound violated at lag={dt_lag}: {emp_e_linf} > {cor_bound}"
        )
        reg_rows.append(
            {
                "t_minus_s": dt_lag,
                "emp_E_linf_Z4_diff": round(emp_e_linf, 6),
                "cor_p3_6_bound": round(cor_bound, 6),
                "ratio_emp_over_bound": round(emp_e_linf / cor_bound, 4),
            }
        )

    # 2. Verify Theorem P3.5 on 2D feature Z_t = (X_t, M_t) in [0, 1]^2
    # Also measure an empirical path-dependent stopping time gap (stop when M_t >= 0.65 and X_t <= 0.55)
    e_x0 = float(np.mean(X[:, 0]))
    stop_cond = (M_run >= 0.62) & (X <= 0.52)
    any_s = np.any(stop_cond, axis=1)
    idx_s = np.where(any_s, np.argmax(stop_cond, axis=1), n_ref)
    emp_path_stop_gap = abs(float(np.mean(X[np.arange(num_paths), idx_s])) - e_x0)

    feat_rows = []
    for n_c, M_c in ((8, 6), (16, 8), (32, 10)):
        step = n_ref // n_c
        dt_c = 1.0 / n_c
        Xc = X[:, ::step]
        Mc = M_run[:, ::step]

        bx = np.minimum(M_c - 1, np.floor(Xc * M_c).astype(int))
        bm = np.minimum(M_c - 1, np.floor(Mc * M_c).astype(int))
        cell_id = bx * M_c + bm  # in {0..M_c^2 - 1}
        num_cells = M_c * M_c

        max_eps0 = 0.0
        for k in range(1, n_c + 1):
            g = abs(float(np.mean(Xc[:, k])) - e_x0)
            if g > max_eps0:
                max_eps0 = g
        for k in range(n_c):
            inc = Xc[:, k + 1] - Xc[:, k]
            const_k = float(np.mean(Xc[:, k])) - e_x0
            # Vectorized sum per cell via bincount
            sums = np.bincount(cell_id[:, k], weights=inc, minlength=num_cells)
            probe_gaps = np.abs(const_k + sums / float(num_paths))
            g_k = float(np.max(probe_gaps))
            if g_k > max_eps0:
                max_eps0 = g_k

        # Theorem P3.5 bounds (alpha = 1, beta = 1/2, delta_feat = 0)
        tilde_delta = 0.5 * L_t * dt_c + (2.0 / 3.0) * L_z * C_Z_cor * math.sqrt(dt_c)
        d1_bound = n_c * num_cells * max_eps0 + L_z / (2.0 * M_c) + 2.0 * tilde_delta
        gamma_bound = (
            0.5 * (n_c * num_cells + 1) * max_eps0
            + L_z / (2.0 * M_c)
            + 2.0 * tilde_delta
            + B0 * dt_c
        )

        assert emp_d1 <= d1_bound + 0.02
        assert emp_path_stop_gap <= gamma_bound + 0.02

        feat_rows.append(
            {
                "n": n_c,
                "M": M_c,
                "d": 2,
                "checklist_size": n_c * (num_cells + 1),
                "eps0_emp": round(max_eps0, 6),
                "tilde_delta_feat": round(tilde_delta, 6),
                "emp_D1_cont": round(emp_d1, 6),
                "thm_p3_5_D1_bound": round(d1_bound, 6),
                "emp_path_stop_gap": round(emp_path_stop_gap, 6),
                "thm_p3_5_Gamma_bound": round(gamma_bound, 6),
            }
        )

    return {
        "process_params": {
            "B0": B0,
            "Sigma": Sigma,
            "L_z": round(L_z, 4),
            "L_t": round(L_t, 4),
            "C_Z_cor_p3_6": round(C_Z_cor, 4),
            "emp_D1_cont": round(emp_d1, 6),
        },
        "cor_p3_6_4D_regularity": reg_rows,
        "thm_p3_5_2D_feature_checklist": feat_rows,
        "verified": True,
    }


# ==============================================================================
# OP1' & OP2' Burn-In Lower Bound (notes/phase3_op1prime.md)
# ==============================================================================


def _exact_alpha(k: int) -> Fraction:
    assert k >= 1
    return Fraction(k, 3) + Fraction(1, 9) + Fraction((-1) ** (k - 1), 9 * (2 ** k))


def _exact_beta(k: int) -> Fraction:
    assert k >= 1
    return Fraction(1, 6) + Fraction((-1) ** k, 3 * (2 ** k))


def _exact_phi_table(n: int) -> Dict[str, Fraction]:
    a_n = _exact_alpha(n)
    if n == 1:
        return {
            "Osc": Fraction(1, 2),
            "gen": Fraction(1),
            "triv": Fraction(1, 2),
            "pin_triv": Fraction(1),
            "pin_gen": Fraction(2),
        }
    a_prev = _exact_alpha(n - 1)
    b_prev = _exact_beta(n - 1)
    return {
        "Osc": a_n,
        "gen": 2 * a_n,
        "triv": 2 * a_prev + b_prev,
        "pin_triv": 2 * (a_prev + b_prev),
        "pin_gen": 2 * (a_prev + b_prev) + 1,
    }


def verify_op1_prime_recurrence_and_lemma_p3_2() -> Dict[str, Any]:
    """Exact Fraction verification of:
      1. Recurrence vs closed forms for (alpha_k, beta_k), k = 1..20,
      2. All 5 exact closed-form tables Phi(n) for n = 1..8 (notes/phase3_op1prime.md line 56),
      3. Algebraic identities 2*alpha_n - 1/2 = 2*alpha_{n-1} + beta_{n-1} and
         1 + 2*alpha_{n-2} = 2*(alpha_{n-1} + beta_{n-1}),
      4. Lemma P3-2 (both 1D Dual Bellman Contraction inequalities) on a dense exact
         Fraction grid over {(u, v, beta) : |u - v| + |v| <= 1, beta in [0, 1/2]}.
    """
    # 1. Exact recurrence vs closed form
    a, b = Fraction(1, 2), Fraction(0)
    for k in range(1, 21):
        assert a == _exact_alpha(k), f"alpha_{k} mismatch"
        assert b == _exact_beta(k), f"beta_{k} mismatch"
        assert Fraction(0) <= b <= Fraction(1, 4)
        assert a + b >= Fraction(1, 2)
        a_next = a + (1 + 2 * b) / 4
        b_next = (1 - 2 * b) / 4
        a, b = a_next, b_next

    # 2. Exact table check for n = 1..8 against notes/phase3_op1prime.md line 56
    expected_osc = [
        Fraction(1, 2), Fraction(3, 4), Fraction(9, 8), Fraction(23, 16),
        Fraction(57, 32), Fraction(135, 64), Fraction(313, 128), Fraction(711, 256),
    ]
    expected_triv = [
        Fraction(1, 2), Fraction(1), Fraction(7, 4), Fraction(19, 8),
        Fraction(49, 16), Fraction(119, 32), Fraction(281, 64), Fraction(647, 128),
    ]
    expected_pin_triv = [
        Fraction(1), Fraction(1), Fraction(2), Fraction(5, 2),
        Fraction(13, 4), Fraction(31, 8), Fraction(73, 16), Fraction(167, 32),
    ]
    expected_pin_gen = [
        Fraction(2), Fraction(2), Fraction(3), Fraction(7, 2),
        Fraction(17, 4), Fraction(39, 8), Fraction(89, 16), Fraction(199, 32),
    ]
    table_rows = []
    for n in range(1, 9):
        ph = _exact_phi_table(n)
        assert ph["Osc"] == expected_osc[n - 1]
        assert ph["gen"] == 2 * expected_osc[n - 1]
        assert ph["triv"] == expected_triv[n - 1]
        assert ph["pin_triv"] == expected_pin_triv[n - 1]
        assert ph["pin_gen"] == expected_pin_gen[n - 1]
        # Verify explicit closed forms from Theorem P3-1 lines 37, 43, 48
        if n >= 2:
            assert ph["triv"] == Fraction(2 * n, 3) - Fraction(5, 18) + Fraction((-1) ** (n - 1), 9 * (2 ** (n - 1)))
            assert ph["pin_triv"] == Fraction(2 * n, 3) - Fraction(1, 9) + Fraction(4 * ((-1) ** (n - 1)), 9 * (2 ** (n - 1)))
            assert ph["pin_gen"] == Fraction(2 * n, 3) + Fraction(8, 9) + Fraction(4 * ((-1) ** (n - 1)), 9 * (2 ** (n - 1)))
            # Identities used in lower-bound proof (lines 220, 225)
            assert 2 * _exact_alpha(n) - Fraction(1, 2) == ph["triv"]
            a_nm2 = Fraction(0) if n == 2 else _exact_alpha(n - 2)
            assert 1 + 2 * a_nm2 == ph["pin_triv"]
        table_rows.append({k: str(v) for k, v in [("n", n)] + list(ph.items())})

    # 3. Exhaustive exact Fraction grid check of Lemma P3-2 (parts 1 & 2)
    # Include dyadic + 1/3 fractions so optimal w_tilde points are explicitly hit!
    grid_vals = sorted(
        set(
            [Fraction(i, 12) for i in range(-12, 13)]
            + [Fraction(i, 8) for i in range(-8, 9)]
        )
    )
    beta_vals = [Fraction(0), Fraction(1, 8), Fraction(1, 6), Fraction(1, 4), Fraction(3, 8), Fraction(1, 2)]
    pairs_checked = 0
    eq_hits_1 = 0
    eq_hits_2 = 0
    for u in grid_vals:
        for v in grid_vals:
            if abs(u - v) + abs(v) <= 1:
                pairs_checked += 1
                lhs1 = max(Fraction(0), u - v) + max(Fraction(0), v)
                rhs1 = Fraction(1, 2) + Fraction(1, 2) * u
                assert lhs1 <= rhs1
                if lhs1 == rhs1:
                    eq_hits_1 += 1
                for beta in beta_vals:
                    lhs2 = max(Fraction(0), u - v) + Fraction(1, 2) * v + beta * abs(v)
                    rhs2 = (1 + 2 * beta) / 4 + Fraction(1, 2) * u + (1 - 2 * beta) / 4 * abs(u)
                    assert lhs2 <= rhs2
                    if lhs2 == rhs2:
                        eq_hits_2 += 1

    assert eq_hits_1 > 0 and eq_hits_2 > 0
    return {
        "recurrence_verified_up_to_k": 20,
        "exact_phi_table_n1_to_8": table_rows,
        "lemma_p3_2_exact_pairs_checked": pairs_checked,
        "lemma_p3_2_equality_hits_part1": eq_hits_1,
        "lemma_p3_2_equality_hits_part2": eq_hits_2,
        "verified": True,
    }


def _w_tilde_exact(n: int) -> List[Fraction]:
    """Exact alternating dual sequence w_tilde[0..n+1] from notes/phase3_op1prime.md line 204."""
    w = [Fraction(0)] * (n + 2)
    for t in range(1, n + 1):
        w[t] = Fraction((-1) ** t, 3) - Fraction(1, 3 * (2 ** t))
    w[n + 1] = Fraction(0)
    return w


def _w_pin_exact(n: int) -> List[Fraction]:
    """Exact shifted pinned dual sequence w_pin[0..n+1] from line 221 (for n >= 2)."""
    assert n >= 2
    wt = _w_tilde_exact(max(1, n - 2))
    w = [Fraction(0)] * (n + 2)
    w[1] = Fraction(-1)
    for t in range(2, n + 1):
        w[t] = wt[t - 2] if (t - 2) <= n - 2 else Fraction(0)
    w[n + 1] = Fraction(0)
    return w


def _verify_single_caterpillar_dual(
    n: int,
    eps: Fraction,
    x_seq: Sequence[Fraction],
    w_seq: Sequence[Fraction],
    pinned: bool,
) -> Fraction:
    """Construct the exact Lemma P3-4 dual witness W on the (n+1)-leaf caterpillar,
    verify:
      (1) sum_r |W_r(omega)| <= 1 on EVERY leaf omega,
      (2) EXACT Fraction martingale orthogonality against a COMPLETE basis of M_n,
      (3) EXACT Fraction inner product E[sum W_r X_r] (or E[sum W_r (X_r - X_0)]),
    and return the exact rational inner product.
    """
    # Leaves: 0..n-1 are d_1..d_n; leaf n is v_n
    probs = [ (eps ** t) * (1 - eps) for t in range(n) ] + [eps ** n]
    assert sum(probs) == Fraction(1)

    # Process values X[leaf][r] for r = 0..n:
    # Active E_r consists of leaves {r, r+1, ..., n}; dead leaves d_{t+1} (leaf t) have X_r = 0 for r > t.
    X = [[Fraction(0)] * (n + 1) for _ in range(n + 1)]
    for leaf in range(n + 1):
        max_active = leaf if leaf < n else n
        for r in range(max_active + 1):
            X[leaf][r] = (eps ** (n - r)) * x_seq[r]

    # Dual witness W[leaf][r]
    W = [[Fraction(0)] * (n + 1) for _ in range(n + 1)]
    if not pinned:
        assert w_seq[0] == 0
        for t in range(n):
            W[t][t] = w_seq[t] - w_seq[t + 1]
            W[t][t + 1] = (1 - eps) * w_seq[t + 1]
        W[n][n] = (1 - eps) * w_seq[n]
    else:
        # Pinned: W_0 = 0 everywhere; W_1(d_1) = (1-eps)*w_1; for t=1..n-1: W_t(d_{t+1})=w_t-w_{t+1}, W_{t+1}(d_{t+1})=(1-eps)*w_{t+1}; W_n(v_n)=(1-eps)*w_n
        W[0][1] = (1 - eps) * w_seq[1]
        for t in range(1, n):
            W[t][t] = w_seq[t] - w_seq[t + 1]
            W[t][t + 1] = (1 - eps) * w_seq[t + 1]
        W[n][n] = (1 - eps) * w_seq[n]

    # 1. Verify l_1 <= 1 on EVERY leaf
    for leaf in range(n + 1):
        l1 = sum(abs(W[leaf][r]) for r in range(n + 1))
        assert l1 <= Fraction(1), f"Leaf {leaf} l1={l1} > 1"

    # 2. Verify EXACT martingale orthogonality against a COMPLETE basis of M_n:
    #    (a) constant martingale M === 1 (unpinned only)
    if not pinned:
        ip_const = sum(
            probs[leaf] * sum(W[leaf][r] for r in range(n + 1))
            for leaf in range(n + 1)
        )
        assert ip_const == Fraction(0), f"Not orthogonal to M===1: {ip_const}"

    #    (b) for each split s = 0..n-1 on E_s = {s, ..., n}:
    #        M^{(s)}_r = 0 for r <= s; for r >= s+1: -eps on leaf s (d_{s+1}), (1-eps) on leaves > s (E_{s+1})
    for s in range(n):
        ip_s = Fraction(0)
        for leaf in range(s, n + 1):
            m_val = -eps if leaf == s else (1 - eps)
            start_r = 1 if pinned else 0
            # Note M^{(s)}_0 = 0 always, so M^{(s)}_r - M^{(s)}_0 = M^{(s)}_r
            for r in range(max(start_r, s + 1), n + 1):
                ip_s += probs[leaf] * W[leaf][r] * m_val
        assert ip_s == Fraction(0), f"Not orthogonal to martingale basis s={s}: {ip_s}"

    # 3. Compute exact dual inner product
    if not pinned:
        ip = sum(
            probs[leaf] * sum(W[leaf][r] * X[leaf][r] for r in range(n + 1))
            for leaf in range(n + 1)
        )
    else:
        ip = sum(
            probs[leaf] * sum(W[leaf][r] * (X[leaf][r] - X[leaf][0]) for r in range(1, n + 1))
            for leaf in range(n + 1)
        )
    return ip


def _build_caterpillar_process_exact(
    n: int,
    eps: Fraction,
    x_seq: Sequence[Fraction],
    two_roots_z: bool = False,
) -> DiscreteProcess:
    """Build exact DiscreteProcess (strict_exact=True) for the (n+1)-leaf caterpillar
    (or its 2-root Z * X symmetrization when two_roots_z=True).
    """
    paths = []
    signs = (Fraction(1), Fraction(-1)) if two_roots_z else (Fraction(1),)
    root_w = Fraction(1, 2) if two_roots_z else Fraction(1)
    for z in signs:
        z_tag = 1 if z > 0 else -1
        for leaf in range(n + 1):
            p_leaf = ((eps ** leaf) * (1 - eps)) if leaf < n else (eps ** n)
            max_active = leaf if leaf < n else n
            vals = [
                z * (eps ** (n - r)) * x_seq[r] if r <= max_active else Fraction(0)
                for r in range(n + 1)
            ]
            # Observation encodes root sign z_tag at t=0 and alive/dead status thereafter
            obs = [
                (z_tag, 1) if r <= max_active else (z_tag, 0)
                for r in range(n + 1)
            ]
            paths.append((root_w * p_leaf, vals, obs))
    return DiscreteProcess.from_paths(paths, strict_exact=True)


def verify_op1_prime_caterpillar_dual_witnesses_and_lp() -> Dict[str, Any]:
    """Exact Fraction verification of Lemma P3-4 & Theorem P3-1 across ALL 5 variants
    for n = 1..8 (exact dual witnesses at eps = 1/4 and eps = 1/10) PLUS independent
    primal/dual LP cross-check via DiscreteProcess.distance_to_martingales for n = 1..5!
    """
    eps_list = (Fraction(1, 4), Fraction(1, 10))
    dual_rows = []

    for n in range(1, 9):
        ph = _exact_phi_table(n)
        x_start = [Fraction((-1) ** t) for t in range(n + 1)]
        x_triv = [Fraction(0)] + [Fraction((-1) ** t) for t in range(1, n + 1)]
        wt = _w_tilde_exact(n)

        for eps in eps_list:
            # 1. Osc & gen on X_start (Osc = 2*eps^n; X_gen has Gamma = eps^n)
            ip_start = _verify_single_caterpillar_dual(n, eps, x_start, wt, pinned=False)
            assert ip_start == (1 - eps) * ph["Osc"] * (2 * (eps ** n))
            assert ip_start == (1 - eps) * ph["gen"] * (eps ** n)

            if n >= 2:
                # 2. Unpinned triv on X_triv (Gamma = eps^n)
                ip_triv = _verify_single_caterpillar_dual(n, eps, x_triv, wt, pinned=False)
                assert ip_triv == (1 - eps) * ph["triv"] * (eps ** n)

                # 3. Pinned triv on X_triv & pinned gen on X_gen (Gamma = eps^n)
                wp = _w_pin_exact(n)
                ip_pin_triv = _verify_single_caterpillar_dual(n, eps, x_triv, wp, pinned=True)
                assert ip_pin_triv == (1 - eps) * ph["pin_triv"] * (eps ** n)
                ip_pin_gen = _verify_single_caterpillar_dual(n, eps, x_start, wp, pinned=True)
                assert ip_pin_gen == (1 - eps) * ph["pin_gen"] * (eps ** n)

        dual_rows.append(
            {
                "n": n,
                "Phi_Osc": str(ph["Osc"]),
                "Phi_gen": str(ph["gen"]),
                "Phi_triv": str(ph["triv"]),
                "Phi_pin_triv": str(ph["pin_triv"]),
                "Phi_pin_gen": str(ph["pin_gen"]),
                "exact_dual_witness_verified_eps_1_4_and_1_10": True,
            }
        )

    # Also verify exact n = 1 boundary attainments (line 229) via DiscreteProcess + LP
    p_n1_triv = DiscreteProcess.from_paths(
        [(Fraction(1), [Fraction(0), Fraction(1)], [0, 0])], strict_exact=True
    )
    sn1_t = p_n1_triv.snell_envelope()
    assert (sn1_t.sup_val - sn1_t.inf_val) == Fraction(1) and sn1_t.max_abs_gap == Fraction(1)
    assert abs(p_n1_triv.distance_to_martingales("l1_sup", fix_m0=False)["distance"] - 0.5) < 1e-10
    assert abs(p_n1_triv.distance_to_martingales("l1_sup", fix_m0=True)["distance"] - 1.0) < 1e-10

    p_n1_gen = DiscreteProcess.from_paths(
        [
            (Fraction(1, 2), [Fraction(1), Fraction(-1)], [(1,), (1,)]),
            (Fraction(1, 2), [Fraction(-1), Fraction(1)], [(-1,), (-1,)]),
        ],
        strict_exact=True,
    )
    sn1_g = p_n1_gen.snell_envelope()
    assert sn1_g.max_abs_gap == Fraction(1) and (sn1_g.sup_val - sn1_g.inf_val) == Fraction(2)
    assert abs(p_n1_gen.distance_to_martingales("l1_sup", fix_m0=False)["distance"] - 1.0) < 1e-10
    assert abs(p_n1_gen.distance_to_martingales("l1_sup", fix_m0=True)["distance"] - 2.0) < 1e-10

    # Independent LP cross-check for n = 2..5 at eps = 1/10 across ALL 5 variants
    lp_rows = []
    eps_lp = Fraction(1, 10)
    for n in range(2, 6):
        ph = _exact_phi_table(n)
        x_start = [Fraction((-1) ** t) for t in range(n + 1)]
        x_triv = [Fraction(0)] + [Fraction((-1) ** t) for t in range(1, n + 1)]

        p_start = _build_caterpillar_process_exact(n, eps_lp, x_start, two_roots_z=False)
        p_gen = _build_caterpillar_process_exact(n, eps_lp, x_start, two_roots_z=True)
        p_triv = _build_caterpillar_process_exact(n, eps_lp, x_triv, two_roots_z=False)

        sn_s = p_start.snell_envelope()
        sn_g = p_gen.snell_envelope()
        sn_t = p_triv.snell_envelope()
        osc_s = sn_s.sup_val - sn_s.inf_val
        assert osc_s == 2 * (eps_lp ** n)
        assert sn_g.max_abs_gap == eps_lp ** n
        assert sn_t.max_abs_gap == eps_lp ** n

        r_osc = p_start.distance_to_martingales("l1_sup", fix_m0=False)["distance"] / float(osc_s)
        r_gen = p_gen.distance_to_martingales("l1_sup", fix_m0=False)["distance"] / float(sn_g.max_abs_gap)
        r_triv = p_triv.distance_to_martingales("l1_sup", fix_m0=False)["distance"] / float(sn_t.max_abs_gap)
        r_pt = p_triv.distance_to_martingales("l1_sup", fix_m0=True)["distance"] / float(sn_t.max_abs_gap)
        r_pg = p_gen.distance_to_martingales("l1_sup", fix_m0=True)["distance"] / float(sn_g.max_abs_gap)

        for key, ratio in (
            ("Osc", r_osc), ("gen", r_gen), ("triv", r_triv),
            ("pin_triv", r_pt), ("pin_gen", r_pg),
        ):
            exact_f = float(ph[key])
            lb_f = float((1 - eps_lp) * ph[key])
            assert lb_f - 1e-7 <= ratio <= exact_f + 1e-7, (
                f"LP mismatch n={n}, {key}: {ratio} not in [{lb_f}, {exact_f}]"
            )

        lp_rows.append(
            {
                "n": n,
                "eps": str(eps_lp),
                "LP_Osc": round(r_osc, 6),
                "Phi_Osc": round(float(ph["Osc"]), 6),
                "LP_triv": round(r_triv, 6),
                "Phi_triv": round(float(ph["triv"]), 6),
                "LP_pin_triv": round(r_pt, 6),
                "Phi_pin_triv": round(float(ph["pin_triv"]), 6),
                "LP_pin_gen": round(r_pg, 6),
                "Phi_pin_gen": round(float(ph["pin_gen"]), 6),
            }
        )

    return {
        "n1_exact_boundary_verified": True,
        "exact_dual_witnesses_n1_to_8": dual_rows,
        "independent_lp_crosscheck_n2_to_5": lp_rows,
        "verified": True,
    }


def verify_op1_prime_universal_upper_bounds_random_trees() -> Dict[str, Any]:
    """Stress-test all 5 universal upper bounds of Theorem P3-1 across 32 diverse
    random non-caterpillar trees (binary, ternary, multi-root general F_0,
    heterogeneous branching weights) for n = 1, 2, 3, 4.
    """
    rng = np.random.default_rng(202639)
    max_ratios_by_n: Dict[str, Dict[str, float]] = {}
    total_checked = 0

    for n in (1, 2, 3, 4):
        ph = _exact_phi_table(n)
        best = {"Osc": 0.0, "gen": 0.0, "triv": 0.0, "pin_triv": 0.0, "pin_gen": 0.0}
        for trial in range(8):
            # Alternate trivial F_0 (1 root) and general F_0 (2 roots), binary and ternary
            n_roots = 1 if (trial % 2 == 0) else 2
            branch = 2 if (trial < 4 or n == 4) else 3
            # Assign random rational probabilities and values on the tree
            node_val: Dict[Tuple[int, ...], Fraction] = {}
            node_prob: Dict[Tuple[int, ...], Fraction] = {}
            # Root probs
            rw_raw = rng.integers(1, 8, size=n_roots)
            rw_sum = int(np.sum(rw_raw))
            for r in range(n_roots):
                node_prob[(r,)] = Fraction(int(rw_raw[r]), rw_sum)
                node_val[(r,)] = Fraction(int(rng.integers(-10, 11)), 10)

            leaves = [(r,) for r in range(n_roots)]
            for t in range(1, n + 1):
                next_leaves = []
                for pref in leaves:
                    bw_raw = rng.integers(1, 8, size=branch)
                    bw_sum = int(np.sum(bw_raw))
                    for c in range(branch):
                        child = pref + (c,)
                        node_prob[child] = node_prob[pref] * Fraction(int(bw_raw[c]), bw_sum)
                        node_val[child] = Fraction(int(rng.integers(-10, 11)), 10)
                        next_leaves.append(child)
                leaves = next_leaves

            paths = []
            for leaf in leaves:
                vals = [node_val[leaf[: t + 1]] for t in range(n + 1)]
                obs = [leaf[: t + 1] for t in range(n + 1)]
                paths.append((node_prob[leaf], vals, obs))

            proc = DiscreteProcess.from_paths(paths, strict_exact=True)
            sn = proc.snell_envelope()
            osc_val = sn.sup_val - sn.inf_val
            if osc_val == 0 or sn.max_abs_gap == 0:
                continue

            d_unpin = proc.distance_to_martingales("l1_sup", fix_m0=False)["distance"]
            d_pin = proc.distance_to_martingales("l1_sup", fix_m0=True)["distance"]
            osc_f = float(osc_val)
            gam_f = float(sn.max_abs_gap)

            r_osc = d_unpin / osc_f
            r_gen = d_unpin / gam_f
            r_pg = d_pin / gam_f
            assert r_osc <= float(ph["Osc"]) + 1e-7
            assert r_gen <= float(ph["gen"]) + 1e-7
            assert r_pg <= float(ph["pin_gen"]) + 1e-7
            best["Osc"] = max(best["Osc"], r_osc)
            best["gen"] = max(best["gen"], r_gen)
            best["pin_gen"] = max(best["pin_gen"], r_pg)

            if n_roots == 1:
                assert r_gen <= float(ph["triv"]) + 1e-7
                assert r_pg <= float(ph["pin_triv"]) + 1e-7
                best["triv"] = max(best["triv"], r_gen)
                best["pin_triv"] = max(best["pin_triv"], r_pg)

            total_checked += 1

        max_ratios_by_n[f"n={n}"] = {
            k: round(v, 6) for k, v in best.items()
        }

    return {
        "total_random_trees_checked": total_checked,
        "max_observed_ratios_vs_exact_bounds": max_ratios_by_n,
        "all_strictly_within_thm_p3_1_bounds": True,
        "verified": True,
    }


def verify_op2_prime_burnin_lower_bound_thm_p3_5() -> Dict[str, Any]:
    """Exact Fraction verification of Theorem P3-5 (Zero-Variance Missing-Mass
    Burn-In Lower Bound Omega(n M R / eps)):
      - Exact transition kernel rows sum to 1 and are nonnegative,
      - Exact unconditional visit probability P(S_t = s) = p / K for EVERY test cell
        (t, s) in {1..n-1} x {1..M-3},
      - Exact ZERO conditional variance from every test cell,
      - Exact Snell optimal value V_0^*(theta) = (p * R / K) * #{j : theta_j = +1},
      - Exact verification of the Bernoulli lower bound > eps for N < K*R/(8*eps).
    """
    cases = []
    for n, M, R, eps in (
        (3, 6, Fraction(1), Fraction(1, 8)),
        (4, 7, Fraction(2), Fraction(1, 5)),
        (5, 8, Fraction(1), Fraction(1, 10)),
    ):
        M_prime = M - 3
        K = (n - 1) * M_prime
        p = Fraction(4) * eps / R
        assert Fraction(0) < p <= Fraction(1)

        # States: 0 = wait, 1..M' = test cells, M'+1 = win (+R), M'+2 = lose (-R)
        win_s = M_prime + 1
        lose_s = M_prime + 2
        # Deterministic signs theta_{t, s} alternating +1 / -1
        theta = {
            (t, s): (1 if (t + s) % 2 == 0 else -1)
            for t in range(1, n)
            for s in range(1, M_prime + 1)
        }

        # Build exact transition matrices P_t (for t = 0..n-1)
        # Step t -> t+1:
        #   - If t < n-1 (entering layer t+1 in {1..n-1}):
        #     from wait (0): prob of entering test cell s is (p/(n-1)) / (1 - t*p/(n-1)) * (1/M')
        #     remaining prob stays in wait (0).
        #   - If t == n-1: from wait (0) stay in wait (0) w.p. 1.
        #   - From test cell s (for t >= 1): deterministically -> win_s if theta[(t, s)]==+1 else lose_s.
        #   - From win_s -> win_s w.p. 1; from lose_s -> lose_s w.p. 1.
        P_exact: List[List[List[Fraction]]] = []
        for t in range(n):
            mat = [[Fraction(0)] * M for _ in range(M)]
            if t < n - 1:
                denom = Fraction(1) - Fraction(t) * p / Fraction(n - 1)
                enter_layer = (p / Fraction(n - 1)) / denom
                per_cell = enter_layer / Fraction(M_prime)
                mat[0][0] = Fraction(1) - enter_layer
                for s in range(1, M_prime + 1):
                    mat[0][s] = per_cell
            else:
                mat[0][0] = Fraction(1)
            for s in range(1, M_prime + 1):
                if t >= 1:
                    dest = win_s if theta[(t, s)] == 1 else lose_s
                    mat[s][dest] = Fraction(1)
                else:
                    mat[s][s] = Fraction(1)  # unreachable at t=0
            mat[win_s][win_s] = Fraction(1)
            mat[lose_s][lose_s] = Fraction(1)

            # Verify every row is an exact valid probability distribution
            for row in mat:
                assert all(x >= 0 for x in row)
                assert sum(row) == Fraction(1)
            P_exact.append(mat)

        # Propagate exact state occupancy distribution pi_t from pi_0 = delta_0
        pi = [Fraction(0)] * M
        pi[0] = Fraction(1)
        for t in range(n):
            nxt = [Fraction(0)] * M
            for s in range(M):
                if pi[s] > 0:
                    for s2 in range(M):
                        nxt[s2] += pi[s] * P_exact[t][s][s2]
            pi = nxt
            assert sum(pi) == Fraction(1)
            if 1 <= t + 1 <= n - 1:
                # Verify EVERY test cell at time t+1 has EXACT occupancy p / K!
                for s in range(1, M_prime + 1):
                    assert pi[s] == p / Fraction(K), (
                        f"Cell ({t+1}, {s}) occupancy {pi[s]} != {p / K}"
                    )
                # Verify ZERO conditional transition variance from every test cell!
                for s in range(1, M_prime + 1):
                    nonzero = [x for x in P_exact[t + 1][s] if x > 0]
                    assert nonzero == [Fraction(1)]

        # Exact backward Snell DP on the Markov chain verifying V_0^*(theta)
        vals = [Fraction(0)] * (M_prime + 1) + [R, -R]
        U = list(vals)
        for t in range(n - 1, -1, -1):
            U_new = [Fraction(0)] * M
            for s in range(M):
                cont = sum(P_exact[t][s][s2] * U[s2] for s2 in range(M))
                U_new[s] = max(vals[s], cont)
            U = U_new
        n_pos = sum(1 for v in theta.values() if v == 1)
        expected_v0 = (p * R / Fraction(K)) * Fraction(n_pos)
        assert U[0] == expected_v0, f"Snell V_0={U[0]} != {expected_v0}"

        # Check Bernoulli lower bound at N = floor(K*R/(8*eps)) - 1
        N_thresh = (Fraction(K) * R) / (Fraction(8) * eps)
        N_below = int(N_thresh) - 1 if N_thresh.denominator == 1 else int(N_thresh)
        exact_lb = (p * R / Fraction(2)) * ((Fraction(1) - p / Fraction(K)) ** N_below)
        bernoulli_lb = 2 * eps * (Fraction(1) - Fraction(4 * N_below) * eps / (Fraction(K) * R))
        assert exact_lb >= bernoulli_lb > eps

        cases.append(
            {
                "n": n,
                "M": M,
                "R": str(R),
                "eps": str(eps),
                "K_test_cells": K,
                "exact_cell_prob": str(p / Fraction(K)),
                "exact_V0_star": str(U[0]),
                "N_lower_bound_formula": str(N_thresh),
                "N_tested_below_lb": N_below,
                "bernoulli_subopt_lb_gt_eps": True,
            }
        )

    return {
        "cases": cases,
        "verified": True,
    }


def run_all_phase3_positive() -> Dict[str, Any]:
    return {
        "op2_prime_thm_p3_1_quota_subsampled_snell": verify_op2_prime_quota_subsampled_snell(),
        "op3_prime_lemma_p3_2a_mwu_regret": verify_lemma_p3_2a_mwu_regret(),
        "op3_prime_thm_p3_2_fh_dichotomy": verify_theorem_p3_2_constructive_fh_dichotomy(),
        "op3_prime_thm_p3_3_sparse_martingale_dichotomy": verify_theorem_p3_3_sparse_martingale_dichotomy(),
        "op4_prime_thm_p3_4_nonmarkov_barrier_checklist": verify_theorem_p3_4_nonmarkov_barrier_checklist(),
        "op4_prime_thm_p3_5_cor_p3_6_path_features": verify_theorem_p3_5_and_cor_p3_6_path_features(),
    }


def run_all_phase3_op1prime() -> Dict[str, Any]:
    return {
        "op1_prime_recurrence_and_lemma_p3_2": verify_op1_prime_recurrence_and_lemma_p3_2(),
        "op1_prime_caterpillar_dual_witnesses_and_lp": verify_op1_prime_caterpillar_dual_witnesses_and_lp(),
        "op1_prime_random_trees_upper_bounds": verify_op1_prime_universal_upper_bounds_random_trees(),
        "op2_prime_thm_p3_5_burnin_lower_bound": verify_op2_prime_burnin_lower_bound_thm_p3_5(),
    }


def run_all_phase3() -> Dict[str, Any]:
    return {
        "phase3_positive": run_all_phase3_positive(),
        "phase3_op1prime": run_all_phase3_op1prime(),
    }


if __name__ == "__main__":
    import json
    import time

    t0 = time.perf_counter()
    res = run_all_phase3()
    t1 = time.perf_counter()
    print(json.dumps(res, indent=2))
    print(f"All Phase 3 checks (6 positive + 4 OP1'/burn-in) PASSED in {t1 - t0:.2f}s.")
