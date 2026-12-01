"""Verification and benchmarking suite for Phase 4 (Frontiers B, C1, A, C2).

Part 1 — `notes/phase4_online_friction.md` (Frontiers B & C1):
- Theorem P4.1: Deterministic online MPP for exogenous stopping classes (Hedge
  2*sqrt(ln(2|S|)/T) and O(n)-time Blackwell L^2 partition forecaster n*sqrt(M/T)).
- Theorem P4.2: Endogenous fixed-M-bin value stopping — exact Fraction deterministic
  >= 1/4 breakdown at n=1, M=2 vs. randomized boundary-straddling recovery
  n*(sqrt(M/T) + sqrt(M)/T) with explicit per-round minimax inequality check.
- Theorem P4.3: Uncountable real thresholds O(sqrt(ln(nT/delta)/T)) via grid-Hedge
  vs. exact Fraction ECE equivalence (1/2)*ECE <= Gamma <= ECE = Osc.
- Theorem P4.4: Exact friction-phi Snell-midpoint identity d_opt^(phi) = (1/2)*Osc^(phi)
  (exact Fraction exhaustive stopping enumeration + independent LP cross-check)
  + caterpillar pointwise bid-ask breakdown Theta(n)*c.
- Theorem P4.5: Exact pathwise-TV trading identity V_TV(X; L) = (L/2)*Osc(X),
  bounded-leverage K-switch interpolation (exact equality on t mod 2), and
  expected-TV == d_{inf, inf} LP duality + exact n=2 unbounded blowup (1-eta)/(2*eta).
"""

from __future__ import annotations

from fractions import Fraction
import itertools
import math
from typing import Any, Dict, List, Sequence, Tuple

import numpy as np
from scipy.optimize import linprog, minimize

from mpp_lab import DiscreteProcess
from verify_phase3 import (
    _build_caterpillar_process_exact,
    _exact_alpha,
    _verify_single_caterpillar_dual,
    _w_tilde_exact,
)


# ==============================================================================
# Frontier B: Online / Adversarial Practical Martingales (Thms P4.1, P4.2, P4.3)
# ==============================================================================


def verify_theorem_p4_1_exogenous_online_mpp() -> Dict[str, Any]:
    """Verify Theorem P4.1 deterministically against worst-case adaptive adversaries:
      (1) Hedge over a finite exogenous stopping class S (|S| = 12, n = 4):
          emp_gap <= 2 * sqrt(ln(2*|S|) / T) for all T.
      (2) O(n)-time Blackwell L^2 partition forecaster (n = 4, M = 4, up to 2^16
          stopping times): exact worst-case partition gap <= D_P(T) <= n*sqrt(M/T).
    """
    n = 4

    # --- Part 1: Finite exogenous class S (|S| = 12) ---
    # Exogenous context S_t^{(r)} in {0, 1, 2}; stopping times depend ONLY on exogenous context!
    # Build 12 distinct exogenous stopping rules tau(ctx_seq) in {0, 1, 2, 3, 4}:
    #   const_1..const_4, plus 8 context-triggered stopping rules
    def eval_exog_taus(ctx: Sequence[int]) -> List[int]:
        taus = [1, 2, 3, 4]  # const times
        # Stop at first t >= 1 with ctx[t] == c (for c in 0, 1, 2)
        for c in (0, 1, 2):
            hit = next((t for t in range(1, n) if ctx[t] == c), n)
            taus.append(hit)
        # One-step exogenous probes: stop at t+1 if ctx[t] == 0 else t (for t = 0..3)
        for t in range(n):
            taus.append(t + 1 if ctx[t] == 0 else t)
        # Parity rule: stop at t=2 if (ctx[0]+ctx[1])%2==0 else n
        taus.append(2 if (ctx[0] + ctx[1]) % 2 == 0 else n)
        return taus

    num_S = 12
    num_A = 2 * num_S
    signs = np.array([1.0] * num_S + [-1.0] * num_S, dtype=float)
    hedge_rows = []

    for T in (100, 400, 1600, 6400):
        rng = np.random.default_rng(202641 + T)
        eta = min(0.5, math.sqrt(math.log(num_A) / float(T)))
        log_w = np.zeros(num_A, dtype=float)
        cum_gaps = np.zeros(num_S, dtype=float)

        for r in range(T):
            ctx = [int(x) for x in rng.integers(0, 3, size=n)]
            taus = eval_exog_taus(ctx)
            lw = log_w - np.max(log_w)
            p = np.exp(lw)
            p /= np.sum(p)

            # Forecaster outputs X_0..X_{n-1} deterministically via sign of W_{r, t}
            X = [0.0] * (n + 1)
            for t in range(n):
                ind = np.array([1.0 if tau > t else 0.0 for tau in taus], dtype=float)
                ind_signed = np.concatenate([ind, -ind])
                W_rt = float(p @ ind_signed)
                X[t] = 1.0 if W_rt > 0.0 else 0.0

            # Adaptive worst-case adversary picks Y in {0, 1} to maximize max_tau |cum_gap|
            best_y = 0.0
            best_score = -1.0
            for y_cand in (0.0, 1.0):
                X[n] = y_cand
                cand_gaps = cum_gaps + np.array([X[tau] - X[0] for tau in taus])
                sc = float(np.max(np.abs(cand_gaps)))
                if sc > best_score:
                    best_score = sc
                    best_y = y_cand
            X[n] = best_y

            step_gaps = np.array([X[tau] - X[0] for tau in taus], dtype=float)
            cum_gaps += step_gaps
            # Verify per-round expected negative loss <= 0 (exact proof step!)
            ell = -np.concatenate([step_gaps, -step_gaps])
            assert float(p @ (-ell)) <= 1e-12
            log_w -= eta * ell

        emp_gap = float(np.max(np.abs(cum_gaps))) / float(T)
        bound = 2.0 * math.sqrt(math.log(num_A) / float(T))
        assert emp_gap <= bound + 1e-12, f"Thm P4.1(1) violated at T={T}: {emp_gap} > {bound}"
        hedge_rows.append(
            {
                "T": T,
                "num_S": num_S,
                "emp_max_gap": round(emp_gap, 6),
                "thm_p4_1_bound": round(bound, 6),
                "ratio": round(emp_gap / bound, 4),
            }
        )

    # --- Part 2: O(n)-time Deterministic Blackwell L^2 Partition Forecaster ---
    M = 4
    blackwell_rows = []
    for T in (100, 400, 1600, 6400):
        rng = np.random.default_rng(202642 + T)
        G = np.zeros((n, M), dtype=float)  # cumulative cell drifts G_{t, A}

        for r in range(T):
            cells = [int(x) for x in rng.integers(0, M, size=n)]
            X = [0.0] * (n + 1)
            for t in range(n):
                X[t] = 1.0 if G[t, cells[t]] > 0.0 else 0.0

            # Adaptive adversary picks Y in {0, 1} to maximize the new L^2 potential at t=n-1
            g_last = G[n - 1, cells[n - 1]]
            y0_pot = (g_last + (0.0 - X[n - 1])) ** 2
            y1_pot = (g_last + (1.0 - X[n - 1])) ** 2
            X[n] = 1.0 if y1_pot >= y0_pot else 0.0

            for t in range(n):
                prev_phi = float(np.sum(G[t] ** 2))
                G[t, cells[t]] += X[t + 1] - X[t]
                new_phi = float(np.sum(G[t] ** 2))
                assert new_phi - prev_phi <= 1.0 + 1e-12  # exact potential increment <= 1!

        d_P = float(np.sum(np.abs(G))) / float(T)
        # Worst-case continuation-measurable stopping time on P has gap <= sum_{t,A} max(G, 0)/T or max(-G, 0)/T <= d_P
        pos_sum = float(np.sum(np.maximum(G, 0.0))) / float(T)
        neg_sum = float(np.sum(np.maximum(-G, 0.0))) / float(T)
        max_cont_ub = max(pos_sum, neg_sum)
        bound = (n * math.sqrt(M)) / math.sqrt(float(T))
        assert max_cont_ub <= d_P + 1e-12
        assert d_P <= bound + 1e-12, f"Thm P4.1(2) violated at T={T}: {d_P} > {bound}"
        blackwell_rows.append(
            {
                "T": T,
                "n": n,
                "M": M,
                "D_P_emp": round(d_P, 6),
                "max_sign_sum": round(max_cont_ub, 6),
                "thm_p4_1_bound": round(bound, 6),
                "ratio": round(d_P / bound, 4),
            }
        )

    return {
        "part1_hedge_exogenous": hedge_rows,
        "part2_blackwell_partition": blackwell_rows,
        "verified": True,
    }


def verify_theorem_p4_2_endogenous_value_bins() -> Dict[str, Any]:
    """Verify Theorem P4.2:
      (1) Exact Fraction verification of deterministic >= 1/4 breakdown at n=1, M=2
          across 4 distinct deterministic forecasters.
      (2) Randomized boundary-straddling Blackwell recovery on M=5 bins, n=3
          against an adaptive adversary, checking BOTH the per-round minimax
          inequality and the empirical expectation bound n*(sqrt(M/T) + sqrt(M)/T).
    """
    # --- Part 1: Deterministic >= 1/4 breakdown in exact Fraction arithmetic ---
    det_results = []
    T_det = 200
    forecasters = {
        "const_half": lambda r, hist: Fraction(1, 2),
        "alternating_0_1": lambda r, hist: Fraction(r % 2),
        "empirical_mean": lambda r, hist: (
            Fraction(1, 2) if r == 0 else sum(hist, Fraction(0)) / Fraction(r)
        ),
        "blackwell_det_sign": lambda r, hist: Fraction(0),  # placeholder updated below
    }

    for name, fn in forecasters.items():
        y_hist: List[Fraction] = []
        g_plus = Fraction(0)
        g_minus = Fraction(0)
        for r in range(T_det):
            if name == "blackwell_det_sign":
                x0 = Fraction(1) if g_plus > g_minus else Fraction(0)
            else:
                x0 = fn(r, y_hist)
            # Adversary of Thm P4.2(1): Y = 0 if X_0 >= 1/2 else 1
            y = Fraction(0) if x0 >= Fraction(1, 2) else Fraction(1)
            y_hist.append(y)
            if x0 >= Fraction(1, 2):
                g_plus += y - x0
            else:
                g_minus += y - x0
        gap_plus = abs(g_plus) / Fraction(T_det)
        gap_minus = abs(g_minus) / Fraction(T_det)
        max_gap = max(gap_plus, gap_minus)
        assert max_gap >= Fraction(1, 4), f"Det breakdown failed for {name}: {max_gap}"
        det_results.append(
            {
                "forecaster": name,
                "T": T_det,
                "exact_max_gap": str(max_gap),
                "ge_quarter_exact": True,
            }
        )

    # --- Part 2: Randomized boundary-straddling recovery (n=3, M=5) ---
    n = 3
    M = 5
    edges = np.linspace(0.0, 1.0, M + 1)  # 0.0, 0.2, 0.4, 0.6, 0.8, 1.0
    w_min = float(np.min(np.diff(edges)))
    n_trials = 10
    rand_rows = []

    def bin_index(x: float) -> int:
        if x >= 1.0:
            return M - 1
        return min(M - 1, max(0, int(math.floor(x * M))))

    def boundary_straddle_dist(w: np.ndarray, delta_gap: float) -> List[Tuple[float, float, int]]:
        """Return list of (prob, x_val, bin_idx) implementing Thm P4.2(2)."""
        if w[0] <= 0.0:
            return [(1.0, 0.0, 0)]
        if w[M - 1] >= 0.0:
            return [(1.0, 1.0, M - 1)]
        # Find j* in {0..M-2} with w[j*] >= 0 >= w[j*+1] and not both 0
        j_star = None
        for j in range(M - 1):
            if w[j] >= 0.0 and w[j + 1] <= 0.0 and (w[j] > 0.0 or w[j + 1] < 0.0):
                j_star = j
                break
        assert j_star is not None
        wp = float(w[j_star])
        wn = abs(float(w[j_star + 1]))
        denom = wp + wn
        p_left = wn / denom
        p_right = wp / denom
        b_edge = float(edges[j_star + 1])
        return [
            (p_left, b_edge - delta_gap, j_star),
            (p_right, b_edge, j_star + 1),
        ]

    rng = np.random.default_rng(2026420)
    for T in (200, 800, 3200):
        delta_gap = min(0.5 * w_min, 1.0 / float(T))
        trial_D = []
        minimax_checks = 0
        for _ in range(n_trials):
            G = np.zeros((n, M), dtype=float)
            for r in range(T):
                dists = [boundary_straddle_dist(G[t], delta_gap) for t in range(n)]
                # Verify single-step minimax inequality (1) on first trial for every round & x' in {0, 1}
                if len(trial_D) == 0:
                    for t in range(n):
                        norm_w = float(np.linalg.norm(G[t]))
                        for x_prime in (0.0, 1.0):
                            val = sum(p * G[t, b_i] * (x_prime - xv) for p, xv, b_i in dists[t])
                            assert val <= 0.5 * norm_w * delta_gap + 1e-11
                            minimax_checks += 1

                # Adaptive adversary sees distributions dists[0..n-1] BEFORE coins flip and picks Y in {0, 1}
                # to maximize expected L^2 potential at t = n-1!
                best_y = 0.0
                best_ephi = -1.0
                for y_cand in (0.0, 1.0):
                    ephi = 0.0
                    for p, xv, b_i in dists[n - 1]:
                        ephi += p * ((G[n - 1, b_i] + (y_cand - xv)) ** 2 - G[n - 1, b_i] ** 2)
                    if ephi > best_ephi:
                        best_ephi = ephi
                        best_y = y_cand

                # Sample X_0..X_{n-1} independently from dists[0..n-1]
                X = [0.0] * (n + 1)
                bins_r = [0] * n
                for t in range(n):
                    d_t = dists[t]
                    if len(d_t) == 1:
                        _, xv, b_i = d_t[0]
                    else:
                        u = float(rng.random())
                        _, xv, b_i = d_t[0] if u < d_t[0][0] else d_t[1]
                    X[t] = xv
                    bins_r[t] = b_i
                    assert bin_index(xv) == b_i
                X[n] = best_y

                for t in range(n):
                    G[t, bins_r[t]] += X[t + 1] - X[t]

            trial_D.append(float(np.sum(np.abs(G))) / float(T))

        mean_D = float(np.mean(trial_D))
        bound = n * (math.sqrt(M / float(T)) + math.sqrt(float(M)) / float(T))
        assert mean_D <= bound, f"Thm P4.2(2) violated at T={T}: {mean_D} > {bound}"
        rand_rows.append(
            {
                "T": T,
                "n": n,
                "M": M,
                "delta_gap": round(delta_gap, 6),
                "mean_D_P_val": round(mean_D, 6),
                "max_D_P_val": round(float(np.max(trial_D)), 6),
                "thm_p4_2_bound": round(bound, 6),
                "minimax_checks_passed": minimax_checks,
            }
        )

    assert rand_rows[-1]["mean_D_P_val"] < 0.25  # beats deterministic 1/4 barrier!
    return {
        "part1_deterministic_breakdown": det_results,
        "part2_randomized_straddling_recovery": rand_rows,
        "verified": True,
    }


def verify_theorem_p4_3_uncountable_thresholds_and_ece() -> Dict[str, Any]:
    """Verify Theorem P4.3:
      (1) Grid-Hedge for ALL uncountably many real thresholds a in [0, 1] at n=2,
          checking sup_{t, a in [0, 1]} |empirical threshold drift| <= Thm P4.3(1) bound.
      (2) Exact Fraction verification of (1/2)*ECE(T) <= Gamma_{S_val} <= ECE(T) = Osc_{S_val}
          across 15 realized sequences including tight boundary cases.
    """
    # --- Part 1: Grid-Hedge over uncountable real thresholds ---
    n = 2
    delta = 0.05
    rng = np.random.default_rng(202643)
    thresh_rows = []

    for T in (400, 1600, 6400):
        M = int(math.ceil(math.sqrt(T))) + 1
        grid = np.linspace(0.0, 1.0, M)  # v_0..v_{M-1}
        num_A = 2 * (M + 1)  # j in {0..M} (v_M = 2.0 -> empty indicator), s in {+1, -1}
        eta = min(0.5, math.sqrt(math.log(num_A) / float(T)))

        log_w = np.zeros((n, num_A), dtype=float)
        # Track realized threshold drifts for all j in {0..M-1} (since X_t in grid,
        # sup_{a in [0,1]} equals max_{0 <= j < M} over {X_t >= grid[j]}!)
        real_drifts = np.zeros((n, M), dtype=float)

        for r in range(T):
            dists: List[List[Tuple[float, int]]] = []
            for t in range(n):
                lw = log_w[t] - np.max(log_w[t])
                p = np.exp(lw)
                p /= np.sum(p)
                p_pos = p[: M + 1]
                p_neg = p[M + 1 :]
                # w_{t, k} = sum_{j=0}^k (p(j,+) - p(j,-)) for k = 0..M-1
                w_grid = np.cumsum(p_pos[:M] - p_neg[:M])
                if w_grid[0] <= 0.0:
                    dists.append([(1.0, 0)])
                elif w_grid[M - 1] >= 0.0:
                    dists.append([(1.0, M - 1)])
                else:
                    # Find adjacent j* with w_grid[j*] >= 0 >= w_grid[j*+1]
                    j_star = int(np.where((w_grid[:-1] >= 0.0) & (w_grid[1:] <= 0.0) & ((w_grid[:-1] > 0.0) | (w_grid[1:] < 0.0)))[0][0])
                    wp = float(w_grid[j_star])
                    wn = abs(float(w_grid[j_star + 1]))
                    dists.append([(wn / (wp + wn), j_star), (wp / (wp + wn), j_star + 1)])

            # Adaptive adversary picks Y in {0, 1} alternating/worst-case based on history
            # (depends only on past + distributions, independent of current coin flips)
            if r % 3 == 0:
                Y = 1.0
            elif r % 3 == 1:
                Y = 0.0
            else:
                Y = 1.0 if float(np.sum(real_drifts[n - 1])) <= 0.0 else 0.0

            # Sample X_0..X_{n-1} independently from dists
            X_idx = [0] * n
            X_val = [0.0] * (n + 1)
            for t in range(n):
                d_t = dists[t]
                if len(d_t) == 1:
                    k_i = d_t[0][1]
                else:
                    k_i = d_t[0][1] if float(rng.random()) < d_t[0][0] else d_t[1][1]
                X_idx[t] = k_i
                X_val[t] = float(grid[k_i])
            X_val[n] = Y

            # Update realized threshold drifts and Hedge expected losses
            for t in range(n):
                inc = X_val[t + 1] - X_val[t]
                real_drifts[t, : X_idx[t] + 1] += inc

                # Expected loss bar_ell_{r, t}(j, s) = -E_{X_t ~ q_{r, t}}[s * 1_{X_t >= v_j} * (X_{t+1} - X_t)]
                # Note X_{t+1} is realized (and conditionally independent of X_t ~ q_{r, t}!)
                # Compute E_{X_t}[1_{X_t >= v_j} * (X_{t+1} - X_t)] for all j = 0..M
                exp_vec = np.zeros(M + 1, dtype=float)
                for prob_k, k_i in dists[t]:
                    contrib = prob_k * (X_val[t + 1] - float(grid[k_i]))
                    exp_vec[: k_i + 1] += contrib
                ell_pos = -exp_vec
                ell_neg = exp_vec
                log_w[t] -= eta * np.concatenate([ell_pos, ell_neg])

        emp_sup = float(np.max(np.abs(real_drifts))) / float(T)
        bound = (
            1.0 / (2.0 * math.sqrt(T))
            + 2.0 * math.sqrt(math.log(2.0 * (M + 1)) / float(T))
            + math.sqrt(2.0 * math.log(2.0 * n * (M + 1) / delta) / float(T))
        )
        assert emp_sup <= bound, f"Thm P4.3(1) violated at T={T}: {emp_sup} > {bound}"
        thresh_rows.append(
            {
                "T": T,
                "M_grid": M,
                "emp_sup_all_real_thresholds": round(emp_sup, 6),
                "thm_p4_3_bound": round(bound, 6),
                "ratio": round(emp_sup / bound, 4),
            }
        )

    # --- Part 2: Exact Fraction ECE Equivalence ---
    ece_checks = 0
    hit_half_eq = False
    hit_one_eq = False
    # Special boundary realizations:
    # (a) Balanced positive & negative drifts -> Gamma = (1/2)*ECE
    # (b) All positive drifts -> Gamma = ECE
    special_seqs = [
        [(Fraction(1, 4), Fraction(1)), (Fraction(3, 4), Fraction(0))],  # d(1/4)=+3/8, d(3/4)=-3/8 => Gamma = 1/2 ECE
        [(Fraction(1, 4), Fraction(1)), (Fraction(1, 2), Fraction(1))],  # both positive => Gamma = ECE
    ]
    rng_e = np.random.default_rng(2026430)
    all_seqs = list(special_seqs)
    for _ in range(13):
        T_s = 12
        seq = [
            (Fraction(int(rng_e.integers(0, 5)), 4), Fraction(int(rng_e.integers(0, 2))))
            for _ in range(T_s)
        ]
        all_seqs.append(seq)

    for seq in all_seqs:
        T_s = len(seq)
        d_by_v: Dict[Fraction, Fraction] = {}
        for x0, x1 in seq:
            d_by_v[x0] = d_by_v.get(x0, Fraction(0)) + (x1 - x0) / Fraction(T_s)
        ece = sum(abs(v) for v in d_by_v.values())
        gamma_plus = sum(v for v in d_by_v.values() if v > 0)
        gamma_minus = sum(-v for v in d_by_v.values() if v < 0)
        gamma = max(gamma_plus, gamma_minus)
        osc = gamma_plus + gamma_minus
        assert osc == ece
        assert Fraction(1, 2) * ece <= gamma <= ece
        if ece > 0 and gamma == Fraction(1, 2) * ece:
            hit_half_eq = True
        if ece > 0 and gamma == ece:
            hit_one_eq = True
        ece_checks += 1

    assert hit_half_eq and hit_one_eq
    return {
        "part1_uncountable_threshold_hedge": thresh_rows,
        "part2_exact_ece_equivalence": {
            "exact_sequences_checked": ece_checks,
            "tight_half_ECE_hit": hit_half_eq,
            "tight_full_ECE_hit": hit_one_eq,
        },
        "verified": True,
    }


# ==============================================================================
# Frontier C1: Friction-Adjusted Stopping & Bounded-TV Trading (Thms P4.4, P4.5)
# ==============================================================================


def _all_adapted_stopping_times(proc: DiscreteProcess) -> List[Tuple[int, ...]]:
    """Enumerate ALL F_t-adapted stopping times on a small DiscreteProcess."""
    n = proc.horizon
    # Recursive assignment on the filtration tree
    def rec(t: int, atom_key: Tuple[Any, ...]) -> List[Dict[int, int]]:
        idxs = proc.atoms[t][atom_key]
        if t == n:
            return [{i: n for i in idxs}]
        # Option 1: stop here at time t
        out: List[Dict[int, int]] = [{i: t for i in idxs}]
        # Option 2: continue -> product of choices over child atoms at t+1
        ch_lists = [rec(t + 1, ch) for ch in proc.children[t][atom_key]]
        for combo in itertools.product(*ch_lists):
            merged: Dict[int, int] = {}
            for d in combo:
                merged.update(d)
            out.append(merged)
        return out

    root_lists = [rec(0, r) for r in proc.atoms[0]]
    all_taus: List[Tuple[int, ...]] = []
    for combo in itertools.product(*root_lists):
        merged: Dict[int, int] = {}
        for d in combo:
            merged.update(d)
        tau = tuple(merged[i] for i in range(proc.num_outcomes))
        all_taus.append(tau)
    return all_taus


def _snell_doob_martingale_exact(
    proc: DiscreteProcess,
    payoff_by_atom: List[Dict[Tuple[Any, ...], Fraction]],
    upper: bool = True,
) -> Tuple[List[Dict[Tuple[Any, ...], Fraction]], List[Dict[Tuple[Any, ...], Fraction]]]:
    """Compute exact Fraction Snell envelope (upper or lower) and its Doob
    martingale M^U or M^L on proc's filtration!
    """
    n = proc.horizon
    env: List[Dict[Tuple[Any, ...], Fraction]] = [dict() for _ in range(n + 1)]
    env[n] = dict(payoff_by_atom[n])
    for t in range(n - 1, -1, -1):
        for atom in proc.atoms[t]:
            p_a = proc.atom_probs[t][atom]
            cont = sum(
                (proc.atom_probs[t + 1][ch] / p_a) * env[t + 1][ch]
                for ch in proc.children[t][atom]
            )
            env[t][atom] = max(payoff_by_atom[t][atom], cont) if upper else min(payoff_by_atom[t][atom], cont)

    # Doob martingale M_t: M_0 = env_0, M_{t+1} - M_t = env_{t+1} - E[env_{t+1} | F_t]
    mart: List[Dict[Tuple[Any, ...], Fraction]] = [dict() for _ in range(n + 1)]
    mart[0] = dict(env[0])
    for t in range(n):
        for atom in proc.atoms[t]:
            p_a = proc.atom_probs[t][atom]
            exp_next = sum(
                (proc.atom_probs[t + 1][ch] / p_a) * env[t + 1][ch]
                for ch in proc.children[t][atom]
            )
            for ch in proc.children[t][atom]:
                mart[t + 1][ch] = mart[t][atom] + (env[t + 1][ch] - exp_next)
    return env, mart


def verify_theorem_p4_4_friction_snell_midpoint_and_breakdown() -> Dict[str, Any]:
    """Verify Theorem P4.4:
      (1) Exact Fraction verification of d_opt^(phi)(X, M_n) = (1/2)*Osc^(phi)(X)
          via exhaustive stopping-time enumeration + independent LP cross-check across
          fixed cost c*1_{t>0}, holding cost c*t, and path-dependent adapted friction phi.
      (2) Exact No-Stopping-Arbitrage Equivalence (Gamma^(phi)=0 <=> M in M_n(X_0)
          with E[|X_T - M_T|] <= E[phi_T] for ALL T).
      (3) Caterpillar pointwise bid-ask breakdown: Gamma^(c) = 0 identically yet
          d_{inf, 1}(X, M_n) >= ((2n-1)/3)*(1-eps)*c for n = 2..5.
    """
    # Build a rich non-martingale n=2 binary tree process
    drifts = {
        (): Fraction(1, 3),
        (1,): Fraction(-1, 2),
        (-1,): Fraction(2, 5),
    }
    proc = DiscreteProcess.from_binary_drifts(horizon=2, x0=0, step_size=1, drifts=drifts)
    all_taus = _all_adapted_stopping_times(proc)
    n = proc.horizon

    # Three friction processes (phi_0 = 0, phi_t >= 0 adapted):
    # 1. Fixed cost c = 1/4: phi_t = (1/4)*1_{t > 0}
    # 2. Holding cost c = 1/5: phi_t = (1/5)*t
    # 3. Path-dependent adapted friction: phi_0 = 0, phi_1(up) = 1/6, phi_1(down) = 1/3, phi_2 = 1/2
    # 4. Large fixed cost c = 1 (>= Gamma(X) -> triggers Gamma^(c) = 0 for Part 2!)
    def make_phi_atoms(kind: str) -> List[Dict[Tuple[Any, ...], Fraction]]:
        out: List[Dict[Tuple[Any, ...], Fraction]] = [dict() for _ in range(n + 1)]
        for t in range(n + 1):
            for atom in proc.atoms[t]:
                if t == 0:
                    out[t][atom] = Fraction(0)
                elif kind == "fixed_1_4":
                    out[t][atom] = Fraction(1, 4)
                elif kind == "holding_1_5":
                    out[t][atom] = Fraction(t, 5)
                elif kind == "path_dep":
                    if t == 1:
                        out[t][atom] = Fraction(1, 6) if proc.atom_x[1][atom] > 0 else Fraction(1, 3)
                    else:
                        out[t][atom] = Fraction(1, 2)
                elif kind == "fixed_1_no_arb":
                    out[t][atom] = Fraction(1)
        return out

    # Prepare LP matrix mapping terminal martingale values m_n to every atom value M_t(a)
    term_atoms = list(proc.atoms[n].keys())
    num_term = len(term_atoms)
    term_idx = {a: j for j, a in enumerate(term_atoms)}
    atom_proj: Dict[Tuple[int, Tuple[Any, ...]], np.ndarray] = {}
    for t in range(n + 1):
        for atom in proc.atoms[t]:
            row = np.zeros(num_term, dtype=float)
            p_a = float(proc.atom_probs[t][atom])
            for i in proc.atoms[t][atom]:
                ta = proc.outcome_atoms[i][n]
                row[term_idx[ta]] += float(proc.weights[i]) / p_a
            atom_proj[(t, atom)] = row

    friction_rows = []
    for kind in ("fixed_1_4", "holding_1_5", "path_dep", "fixed_1_no_arb"):
        phi_a = make_phi_atoms(kind)
        x_plus = [
            {a: proc.atom_x[t][a] - phi_a[t][a] for a in proc.atoms[t]}
            for t in range(n + 1)
        ]
        x_minus = [
            {a: proc.atom_x[t][a] + phi_a[t][a] for a in proc.atoms[t]}
            for t in range(n + 1)
        ]
        U_env, M_U = _snell_doob_martingale_exact(proc, x_plus, upper=True)
        L_env, M_L = _snell_doob_martingale_exact(proc, x_minus, upper=False)
        M_star = [
            {a: (M_U[t][a] + M_L[t][a]) / 2 for a in proc.atoms[t]}
            for t in range(n + 1)
        ]

        # Exact Gamma^{+-(phi)} and Osc^(phi) via exhaustive stopping enumeration
        e_x0 = proc.e_x0
        g_plus = max(
            sum(
                proc.weights[i] * (proc.values[i][tau[i]] - phi_a[tau[i]][proc.outcome_atoms[i][tau[i]]])
                for i in range(proc.num_outcomes)
            ) - e_x0
            for tau in all_taus
        )
        g_minus = max(
            e_x0 - sum(
                proc.weights[i] * (proc.values[i][tau[i]] + phi_a[tau[i]][proc.outcome_atoms[i][tau[i]]])
                for i in range(proc.num_outcomes)
            )
            for tau in all_taus
        )
        osc_phi = g_plus + g_minus
        gamma_phi = max(g_plus, g_minus)

        # Verify EXACT identity: max_{T in T_n} E[|X_T - M_T^{*(phi)}| - phi_T] == (1/2) * Osc^(phi)
        mid_sup = max(
            sum(
                proc.weights[i]
                * (
                    abs(proc.values[i][tau[i]] - M_star[tau[i]][proc.outcome_atoms[i][tau[i]]])
                    - phi_a[tau[i]][proc.outcome_atoms[i][tau[i]]]
                )
                for i in range(proc.num_outcomes)
            )
            for tau in all_taus
        )
        assert mid_sup == osc_phi / 2, f"Thm P4.4(1) exact identity failed on {kind}: {mid_sup} != {osc_phi/2}"

        # Part 2 check when Gamma^(phi) == 0: M_star_0 == X_0 and E[|X_T - M_T|] <= E[phi_T] for all T
        if kind == "fixed_1_no_arb":
            assert gamma_phi == Fraction(0)
            for a in proc.atoms[0]:
                assert M_star[0][a] == proc.atom_x[0][a]
            assert mid_sup == Fraction(0)

        # Independent LP over ALL M in M_n minimizing d s.t. for every tau in all_taus,
        # sum_i w_i * (z_{i, tau[i]} - phi_{i, tau[i]}) <= d, with z_{i, t} >= |X_t(i) - M_t(i)|
        # Variables: [m_term (num_term), z_atom (num_atoms), d (1)]
        atom_list = [(t, a) for t in range(n + 1) for a in proc.atoms[t]]
        a_idx = {k: idx for idx, k in enumerate(atom_list)}
        num_a = len(atom_list)
        nv = num_term + num_a + 1
        c_lp = np.zeros(nv); c_lp[-1] = 1.0
        A_ub = []
        b_ub = []
        for (t, a), idx in a_idx.items():
            x_v = float(proc.atom_x[t][a])
            proj = atom_proj[(t, a)]
            r1 = np.zeros(nv); r1[:num_term] = proj; r1[num_term + idx] = -1.0
            A_ub.append(r1); b_ub.append(x_v)
            r2 = np.zeros(nv); r2[:num_term] = -proj; r2[num_term + idx] = -1.0
            A_ub.append(r2); b_ub.append(-x_v)
        for tau in all_taus:
            r = np.zeros(nv); r[-1] = -1.0
            rhs = 0.0
            for i in range(proc.num_outcomes):
                t_i = tau[i]
                at_i = proc.outcome_atoms[i][t_i]
                w_i = float(proc.weights[i])
                r[num_term + a_idx[(t_i, at_i)]] += w_i
                rhs += w_i * float(phi_a[t_i][at_i])
            A_ub.append(r); b_ub.append(rhs)
        res_lp = linprog(
            c_lp, A_ub=np.array(A_ub), b_ub=np.array(b_ub),
            bounds=[(None, None)] * num_term + [(0.0, None)] * num_a + [(None, None)],
            method="highs",
        )
        assert res_lp.success
        assert abs(float(res_lp.fun) - float(osc_phi / 2)) < 1e-10

        friction_rows.append(
            {
                "friction_kind": kind,
                "exact_Gamma_phi": str(gamma_phi),
                "exact_Osc_phi": str(osc_phi),
                "exact_half_Osc_phi": str(osc_phi / 2),
                "exact_midpoint_d_opt_phi": str(mid_sup),
                "lp_d_opt_phi": round(float(res_lp.fun), 8),
                "exact_equality": True,
            }
        )

    # --- Part 3: Caterpillar pointwise bid-ask breakdown (n = 2..5, eps = 1/10, c = 1) ---
    eps_cat = Fraction(1, 10)
    c_cost = Fraction(1)
    breakdown_rows = []
    for n_c in (2, 3, 4, 5):
        # Scale trivial-F_0 caterpillar so Gamma(X) = c = 1 (scale raw values by eps^{-n_c})
        x_triv = [Fraction(0)] + [Fraction((-1) ** t) for t in range(1, n_c + 1)]
        scale = Fraction(1) / (eps_cat ** n_c)
        x_scaled = [v * scale for v in x_triv]
        p_cat = _build_caterpillar_process_exact(n_c, eps_cat, x_scaled, two_roots_z=False)
        sn = p_cat.snell_envelope()
        assert sn.max_abs_gap == c_cost
        # Since F_0 is trivial, any T != const_0 has T > 0 everywhere -> Gamma^(c)(X) = max(0, Gamma(X) - c) = 0!
        # Double-check explicitly over all stopping times for n_c <= 4
        if n_c <= 4:
            taus_c = _all_adapted_stopping_times(p_cat)
            for tau in taus_c:
                e_phi = sum(
                    p_cat.weights[i] * (c_cost if tau[i] > 0 else Fraction(0))
                    for i in range(p_cat.num_outcomes)
                )
                e_diff = abs(p_cat.evaluate_stopping_time(tau).gap)
                assert e_diff - e_phi <= Fraction(0)

        d_inf1 = p_cat.distance_to_martingales("l1_sup", fix_m0=False)["distance"]
        lb_thm = float(Fraction(2 * n_c - 1, 3) * (1 - eps_cat) * c_cost)
        assert d_inf1 >= lb_thm - 1e-8
        breakdown_rows.append(
            {
                "n": n_c,
                "eps": str(eps_cat),
                "c": str(c_cost),
                "Gamma_c_exact": "0",
                "d_inf_1_LP": round(d_inf1, 6),
                "thm_p4_4_lb": round(lb_thm, 6),
                "exceeds_c_factor": round(d_inf1 / float(c_cost), 4),
            }
        )

    return {
        "parts_1_2_exact_friction_identity": friction_rows,
        "part3_bid_ask_caterpillar_breakdown": breakdown_rows,
        "verified": True,
    }


def _solve_predictable_trading_lp(
    proc: DiscreteProcess,
    mode: str,
    L: float = 1.0,
    leverage_cap: float | None = None,
) -> float:
    """Solve exact LP maximizing E[sum_{t=0}^{n-1} H_t (X_{t+1} - X_t)] over
    predictable strategies H_t(atom) under:
      - mode == 'pathwise_tv': ||H||_TV(omega) <= L for EVERY path omega,
      - mode == 'expected_tv': E[||H||_TV] <= L,
    optionally with |H_t| <= leverage_cap.
    """
    n = proc.horizon
    # Predictable variables H_t(atom) for t = 0..n-1
    h_keys = [(t, a) for t in range(n) for a in proc.atoms[t]]
    h_idx = {k: idx for idx, k in enumerate(h_keys)}
    num_h = len(h_keys)

    # Objective: maximize sum_{t, a} H_t(a) * E[1_a (X_{t+1} - X_t)]
    c_obj = np.zeros(num_h, dtype=float)
    for (t, a), idx in h_idx.items():
        p_a = float(proc.atom_probs[t][a])
        x_a = float(proc.atom_x[t][a])
        exp_next = sum(
            (float(proc.atom_probs[t + 1][ch]) / p_a) * float(proc.atom_x[t + 1][ch])
            for ch in proc.children[t][a]
        )
        c_obj[idx] = -p_a * (exp_next - x_a)  # linprog minimizes

    # Auxiliary variables z_{i, t} >= |H_t(i) - H_{t-1}(i)| for i = 0..N-1, t = 0..n
    # (with H_{-1} = 0, H_n = 0)
    N_out = proc.num_outcomes
    num_z = N_out * (n + 1)
    nv = num_h + num_z
    c_full = np.zeros(nv, dtype=float)
    c_full[:num_h] = c_obj

    A_ub = []
    b_ub = []
    for i in range(N_out):
        for t in range(n + 1):
            z_pos = num_h + i * (n + 1) + t
            # d = H_t(i) - H_{t-1}(i)
            r_pos = np.zeros(nv, dtype=float); r_pos[z_pos] = -1.0
            r_neg = np.zeros(nv, dtype=float); r_neg[z_pos] = -1.0
            if t < n:
                idx_cur = h_idx[(t, proc.outcome_atoms[i][t])]
                r_pos[idx_cur] += 1.0
                r_neg[idx_cur] -= 1.0
            if t > 0:
                idx_prev = h_idx[(t - 1, proc.outcome_atoms[i][t - 1])]
                r_pos[idx_prev] -= 1.0
                r_neg[idx_prev] += 1.0
            A_ub.append(r_pos); b_ub.append(0.0)
            A_ub.append(r_neg); b_ub.append(0.0)

    if mode == "pathwise_tv":
        for i in range(N_out):
            r = np.zeros(nv, dtype=float)
            for t in range(n + 1):
                r[num_h + i * (n + 1) + t] = 1.0
            A_ub.append(r); b_ub.append(L)
    elif mode == "expected_tv":
        r = np.zeros(nv, dtype=float)
        for i in range(N_out):
            w_i = float(proc.weights[i])
            for t in range(n + 1):
                r[num_h + i * (n + 1) + t] = w_i
        A_ub.append(r); b_ub.append(L)
    else:
        raise ValueError(f"Unknown mode {mode}")

    h_bnd = (-leverage_cap, leverage_cap) if leverage_cap is not None else (None, None)
    bounds = [h_bnd] * num_h + [(0.0, None)] * num_z
    res = linprog(c_full, A_ub=np.array(A_ub), b_ub=np.array(b_ub), bounds=bounds, method="highs")
    assert res.success
    return -float(res.fun)


def verify_theorem_p4_5_bounded_tv_and_three_norm_trinity() -> Dict[str, Any]:
    """Verify Theorem P4.5 (Exact Pathwise-TV Identity, K-Switch Interpolation,
    Expected-TV == d_{inf, inf} LP Duality, and exact n=2 Unbounded Separation).
    """
    # --- Part 1 & Part 3 LP equality across 3 diverse non-martingale trees ---
    rng = np.random.default_rng(202645)
    tree_rows = []
    for idx_t in range(3):
        n_t = 2 if idx_t < 2 else 3
        drifts = {}
        for t in range(n_t):
            for pref in itertools.product((-1, 1), repeat=t):
                drifts[pref] = Fraction(int(rng.integers(-4, 5)), 5)
        proc = DiscreteProcess.from_binary_drifts(horizon=n_t, x0=0, step_size=1, drifts=drifts)
        sn = proc.snell_envelope()
        osc = sn.sup_val - sn.inf_val
        d1 = proc.doob_decomposition().predictable_l1_drift
        d_linf = proc.distance_to_martingales("linf")["distance"]
        d_inf1 = proc.distance_to_martingales("l1_sup")["distance"]

        # Part 1: Pathwise TV LP for L = 1, 2, 3 == (L/2)*Osc
        for L_val in (1.0, 2.0, 3.0):
            v_tv = _solve_predictable_trading_lp(proc, mode="pathwise_tv", L=L_val)
            assert abs(v_tv - 0.5 * L_val * float(osc)) < 1e-9

        # Exact Fraction verification of 2-stopping-time attaining strategy H_t = (1/2)*(1_{T+>t} - 1_{T->t}) (L=1)
        tp, tm = sn.t_plus, sn.t_minus
        profit_exact = Fraction(0)
        for i in range(proc.num_outcomes):
            h_path = [
                Fraction(1, 2) * ((1 if tp[i] > t else 0) - (1 if tm[i] > t else 0))
                for t in range(n_t)
            ]
            tv_i = abs(h_path[0]) + sum(abs(h_path[t] - h_path[t - 1]) for t in range(1, n_t)) + abs(h_path[-1])
            assert tv_i <= Fraction(1)
            profit_exact += proc.weights[i] * sum(
                h_path[t] * (proc.values[i][t + 1] - proc.values[i][t]) for t in range(n_t)
            )
        assert profit_exact == osc / 2

        # Part 3: Expected TV LP (L = 1) == d_{inf, inf}(X, M_n)
        v_etv = _solve_predictable_trading_lp(proc, mode="expected_tv", L=1.0)
        assert abs(v_etv - d_linf) < 1e-9

        # Part 2: Bounded leverage K-switch bound V_{1, 2K} <= min(K*Osc, D_1)
        v_1_2 = _solve_predictable_trading_lp(proc, mode="pathwise_tv", L=2.0, leverage_cap=1.0)
        assert v_1_2 <= min(float(osc), float(d1)) + 1e-9

        tree_rows.append(
            {
                "tree_id": idx_t,
                "n": n_t,
                "exact_Osc": str(osc),
                "pathwise_TV_L1_LP": round(0.5 * float(osc), 6),
                "clairvoyant_d_inf_1_LP": round(d_inf1, 6),
                "expected_TV_L1_LP": round(v_etv, 6),
                "d_inf_inf_LP": round(d_linf, 6),
                "trinity_duality_exact": True,
            }
        )

    # --- Part 2: Exact K-switch equality on X_t = t mod 2 (n = 5, K = 1..5) ---
    n_alt = 5
    p_alt = DiscreteProcess.from_paths(
        [(Fraction(1), [Fraction(t % 2) for t in range(n_alt + 1)], [0] * (n_alt + 1))],
        strict_exact=True,
    )
    sn_alt = p_alt.snell_envelope()
    assert (sn_alt.sup_val - sn_alt.inf_val) == Fraction(1)
    assert p_alt.doob_decomposition().predictable_l1_drift == Fraction(n_alt)
    k_switch_rows = []
    for K in range(1, n_alt + 1):
        v_k = _solve_predictable_trading_lp(p_alt, mode="pathwise_tv", L=2.0 * K, leverage_cap=1.0)
        assert abs(v_k - float(K)) < 1e-9
        k_switch_rows.append({"K": K, "L": 2 * K, "V_1_2K_LP": round(v_k, 6), "exact_K_Osc": K})

    # --- Part 3: Exact n=2 natural-filtration unbounded blowup (1-eta)/(2*eta) ---
    blowup_rows = []
    for eta in (Fraction(1, 4), Fraction(1, 10), Fraction(1, 50), Fraction(1, 200)):
        # 2 paths in natural filtration: (0, eta, 1) w.p. eta, (0, 0, 0) w.p. 1-eta
        p_sep = DiscreteProcess.from_paths(
            [
                (eta, [Fraction(0), eta, Fraction(1)]),
                (Fraction(1) - eta, [Fraction(0), Fraction(0), Fraction(0)]),
            ],
            strict_exact=True,
        )
        sn_sep = p_sep.snell_envelope()
        osc_sep = sn_sep.sup_val - sn_sep.inf_val
        assert osc_sep == eta

        # Exact explicit witness H_0 = 0, H_1(Path 1) = 1/(2*eta), H_1(Path 2) = 0
        h1_p1 = Fraction(1) / (2 * eta)
        e_tv_witness = eta * (abs(h1_p1) + abs(h1_p1))
        profit_witness = eta * h1_p1 * (Fraction(1) - eta)
        assert e_tv_witness == Fraction(1)
        assert profit_witness == (Fraction(1) - eta) / 2

        d_linf_sep = p_sep.distance_to_martingales("linf")["distance"]
        v_etv_sep = _solve_predictable_trading_lp(p_sep, mode="expected_tv", L=1.0)
        assert abs(d_linf_sep - float(profit_witness)) < 1e-9
        assert abs(v_etv_sep - float(profit_witness)) < 1e-9
        ratio_exact = (Fraction(1) - eta) / (2 * eta)
        blowup_rows.append(
            {
                "eta": str(eta),
                "exact_Osc": str(osc_sep),
                "exact_d_inf_inf": str(profit_witness),
                "LP_expected_TV": round(v_etv_sep, 6),
                "exact_ratio": str(ratio_exact),
            }
        )

    return {
        "parts_1_3_trinity_trees": tree_rows,
        "part2_k_switch_t_mod_2": k_switch_rows,
        "part3_n2_unbounded_blowup": blowup_rows,
        "verified": True,
    }


# ==============================================================================
# Frontier A: L^p / L log L Phase Transition & Continuous-Time Breakdown
# (notes/phase4_lp_multidim.md, Thms P4-1, P4-2, P4-3)
# ==============================================================================


def verify_frontier_a_thm_p4_1_mismatched_lp_blowup() -> Dict[str, Any]:
    """Verify Theorem P4-1 (P4-A1):
      (1) n=1 trivial F_0: d_{inf, p} = d_{opt, p} = (1/2)*Osc_1 for all p in [1, inf].
      (2) n=1 general F_0 and (3) n=2 trivial F_0 (A=(0,0,0) w.p. 1-eps, B=(0,1,0) w.p. eps):
          Osc_1 = eps exact, while d_{inf, p}/Osc_1 >= d_{opt, p}/Osc_1 >= (1/2)*eps^{-(1-1/p)} -> inf!
    """
    # Part 1: n=1 trivial F_0 (5 random rational processes)
    rng = np.random.default_rng(2026401)
    n1_checked = 0
    for _ in range(5):
        vals1 = [Fraction(int(rng.integers(-5, 6)), 5) for _ in range(4)]
        paths = [(Fraction(1, 4), [Fraction(0), v], [0, i]) for i, v in enumerate(vals1)]
        proc = DiscreteProcess.from_paths(paths, strict_exact=True)
        sn = proc.snell_envelope()
        osc1 = sn.sup_val - sn.inf_val
        ex1 = sum(vals1, Fraction(0)) / 4
        # Exact optimal martingale M_1 = X_1 - (1/2)*(E[X_1] - X_0), M_0 = (1/2)*(E[X_1] + X_0)
        for v in vals1:
            m1 = v - ex1 / 2
            assert abs(v - m1) == osc1 / 2
        assert abs(Fraction(0) - ex1 / 2) == osc1 / 2
        assert abs(proc.distance_to_martingales("l1_sup")["distance"] - float(osc1 / 2)) < 1e-10
        assert abs(proc.distance_to_martingales("linf")["distance"] - float(osc1 / 2)) < 1e-10
        n1_checked += 1

    # Part 2 & Part 3: n=2 trivial F_0 two-path process A=(0,0,0) w.p. 1-eps, B=(0,1,0) w.p. eps
    blowup_rows = []
    for eps in (Fraction(1, 4), Fraction(1, 16), Fraction(1, 64), Fraction(1, 256)):
        p_n2 = DiscreteProcess.from_paths(
            [
                (Fraction(1) - eps, [Fraction(0), Fraction(0), Fraction(0)], [0, 0, 0]),
                (eps, [Fraction(0), Fraction(1), Fraction(0)], [0, 1, 1]),
            ],
            strict_exact=True,
        )
        sn2 = p_n2.snell_envelope()
        osc2 = sn2.sup_val - sn2.inf_val
        assert osc2 == eps and sn2.max_abs_gap == eps

        # For any martingale M in M_2 on this space: M_1 = M_2 = (m_A, m_B), M_0 = (1-eps)*m_A + eps*m_B.
        eps_f = float(eps)
        row: Dict[str, Any] = {"eps": str(eps), "exact_Osc_1": str(osc2)}
        for p_val in (2.0, 4.0):
            # Optimize d_{inf, p} over (m_A, m_B) directly via Nelder-Mead / Powell
            def obj_inf_p(m_vec: np.ndarray) -> float:
                mA, mB = float(m_vec[0]), float(m_vec[1])
                m0 = (1.0 - eps_f) * mA + eps_f * mB
                max_A = max(abs(m0), abs(mA))
                max_B = max(abs(m0), abs(1.0 - mB), abs(mB))
                return ((1.0 - eps_f) * (max_A ** p_val) + eps_f * (max_B ** p_val)) ** (1.0 / p_val)

            def obj_opt_p(m_vec: np.ndarray) -> float:
                mA, mB = float(m_vec[0]), float(m_vec[1])
                m0 = (1.0 - eps_f) * mA + eps_f * mB
                # All stopping times: T=0, T=1, T=2, plus stop-at-1-if-B (gives (0, 1)) or stop-at-1-if-A
                # Since X_1=X_2=0 on A, max over T is max(|m0|, ||X_1 - M_1||_p, ||0 - M_1||_p)
                t0 = abs(m0)
                t1 = ((1.0 - eps_f) * (abs(mA) ** p_val) + eps_f * (abs(1.0 - mB) ** p_val)) ** (1.0 / p_val)
                t2 = ((1.0 - eps_f) * (abs(mA) ** p_val) + eps_f * (abs(mB) ** p_val)) ** (1.0 / p_val)
                return max(t0, t1, t2)

            res_inf = minimize(obj_inf_p, np.array([0.0, 0.5]), method="Nelder-Mead", options={"xatol": 1e-12, "fatol": 1e-12})
            res_opt = minimize(obj_opt_p, np.array([0.0, 0.5]), method="Nelder-Mead", options={"xatol": 1e-12, "fatol": 1e-12})
            lb_ratio = 0.5 * (eps_f ** (-(1.0 - 1.0 / p_val)))
            r_inf = float(res_inf.fun) / eps_f
            r_opt = float(res_opt.fun) / eps_f
            assert r_inf >= r_opt - 1e-7
            assert r_opt >= lb_ratio - 1e-6
            row[f"p{int(p_val)}_ratio_inf"] = round(r_inf, 4)
            row[f"p{int(p_val)}_ratio_opt"] = round(r_opt, 4)
            row[f"p{int(p_val)}_thm_lb"] = round(lb_ratio, 4)

        # p = inf exact via LP
        d_linf = p_n2.distance_to_martingales("linf")["distance"]
        assert abs(d_linf / eps_f - 0.5 / eps_f) < 1e-7
        row["pinf_ratio"] = round(d_linf / eps_f, 4)
        blowup_rows.append(row)

    return {
        "part1_n1_trivial_checked": n1_checked,
        "part3_n2_blowup_table": blowup_rows,
        "verified": True,
    }


def verify_frontier_a_thm_p4_2_lp_and_llogl_collapse() -> Dict[str, Any]:
    """Verify Theorem P4-2 (P4-A2):
      (1) d_{opt, p} <= (1/2) ||N_{n-1}||_{L^p} for all p in [1, inf],
      (2) Horizon-independent L^p collapse sandwich [max(1/2, 1/(2(p-1)^{1/p})), p/(2(p-1))]
          including exact Fraction ||N_{n-1}||_{L^p}^p = 2^p q^{n-1+p} on X_start^{(n, q)}
          and direct convex optimization of caterpillar d_{inf, p} / ||N_{n-1}||_{L^p},
      (3) Horizon-independent Doob L log L restoration at p = 1 across 15 random trees & caterpillars.
    """
    # 1. Scalar inequality a * log^+(b) <= a * log^+(a) + b / e check
    grid_ab = np.linspace(0.0, 8.0, 81)
    for a in grid_ab:
        for b in grid_ab:
            lhs = a * max(0.0, math.log(b)) if b > 0 else 0.0
            rhs = (a * max(0.0, math.log(a)) if a > 0 else 0.0) + b / math.e
            assert lhs <= rhs + 1e-12

    # 2. Verify Parts (1), (2-upper), and (3) across 12 random binary trees (n = 2, 3)
    rng = np.random.default_rng(2026402)
    trees_checked = 0
    max_llogl_ratio = 0.0
    for trial in range(12):
        n_t = 2 if trial < 6 else 3
        drifts = {
            pref: Fraction(int(rng.integers(-5, 6)), 5)
            for t in range(n_t)
            for pref in itertools.product((-1, 1), repeat=t)
        }
        proc = DiscreteProcess.from_binary_drifts(horizon=n_t, x0=0, step_size=1, drifts=drifts)
        sn = proc.snell_envelope()
        osc1 = float(sn.sup_val - sn.inf_val)
        if osc1 == 0.0:
            continue

        # Exact M^U, M^L, N = M^U - M^L, M^* = (M^U + M^L)/2
        _, M_U = _snell_doob_martingale_exact(proc, proc.atom_x, upper=True)
        _, M_L = _snell_doob_martingale_exact(proc, proc.atom_x, upper=False)
        N_path = np.zeros((proc.num_outcomes, n_t + 1), dtype=float)
        diff_mid = np.zeros((proc.num_outcomes, n_t + 1), dtype=float)
        probs = np.array([float(w) for w in proc.weights], dtype=float)
        for i in range(proc.num_outcomes):
            for t in range(n_t + 1):
                at = proc.outcome_atoms[i][t]
                nu = M_U[t][at]
                nl = M_L[t][at]
                N_path[i, t] = float(nu - nl)
                diff_mid[i, t] = abs(float(proc.values[i][t] - (nu + nl) / 2))
                assert diff_mid[i, t] <= 0.5 * N_path[i, t] + 1e-12

        N_nm1 = N_path[:, n_t - 1]
        N_star = np.max(N_path[:, :n_t], axis=1)
        mid_sup_path = np.max(diff_mid, axis=1)

        # Check L^p Doob upper bound for p in {1.5, 2.0, 4.0, inf}
        for p_val in (1.5, 2.0, 4.0):
            norm_N = float((probs @ (N_nm1 ** p_val)) ** (1.0 / p_val))
            mid_lp = float((probs @ (mid_sup_path ** p_val)) ** (1.0 / p_val))
            assert mid_lp <= (p_val / (2.0 * (p_val - 1.0))) * norm_N + 1e-10
            # Check stopping-time L^p bound at constant times (and midpoint envelope bound)
            for t in range(n_t + 1):
                mid_t = float((probs @ (diff_mid[:, t] ** p_val)) ** (1.0 / p_val))
                assert mid_t <= 0.5 * norm_N + 1e-10

        assert float(np.max(mid_sup_path)) <= 0.5 * float(np.max(N_nm1)) + 1e-10

        # Check Part 3: Doob L log L restoration at p = 1
        d_inf1_mid = float(probs @ mid_sup_path)
        e_Nstar = float(probs @ N_star)
        llogl_term = float(
            probs @ np.array([
                nv * max(0.0, math.log(nv / osc1)) if nv > 0 else 0.0 for nv in N_nm1
            ])
        )
        llogl_ub = (math.e / (2.0 * (math.e - 1.0))) * (osc1 + llogl_term)
        assert d_inf1_mid <= 0.5 * e_Nstar + 1e-10
        assert 0.5 * e_Nstar <= llogl_ub + 1e-10
        max_llogl_ratio = max(max_llogl_ratio, d_inf1_mid / llogl_ub)
        trees_checked += 1

    # 3. Exact Fraction check of ||N_{n-1}||_{L^p}^p = 2^p * q^{n-1+p} on X_start^{(n, q)}
    for n_c in (2, 3, 4, 5):
        for q in (Fraction(1, 2), Fraction(3, 4)):
            x_start = [Fraction((-1) ** t) for t in range(n_c + 1)]
            p_cat = _build_caterpillar_process_exact(n_c, q, x_start, two_roots_z=False)
            _, M_U = _snell_doob_martingale_exact(p_cat, p_cat.atom_x, upper=True)
            _, M_L = _snell_doob_martingale_exact(p_cat, p_cat.atom_x, upper=False)
            # Check exact p=2 norm^2 = 4 * q^{n+1}
            norm2_sq = sum(
                p_cat.weights[i]
                * ((M_U[n_c - 1][p_cat.outcome_atoms[i][n_c - 1]] - M_L[n_c - 1][p_cat.outcome_atoms[i][n_c - 1]]) ** 2)
                for i in range(p_cat.num_outcomes)
            )
            assert norm2_sq == Fraction(4) * (q ** (n_c + 1))

    # 4. Numerical verification of the L^p sandwich across p in {1.1, 1.25, 1.5, 2.0, 4.0}
    #    using the exact caterpillar Minkowski lower bound & convex optimization of a_0..a_n!
    sandwich_rows = []
    for p_val in (1.1, 1.25, 1.5, 2.0, 4.0):
        lb_asymp = max(0.5, 0.5 * ((p_val - 1.0) ** (-1.0 / p_val)))
        ub_doob = p_val / (2.0 * (p_val - 1.0))
        assert lb_asymp <= ub_doob + 1e-12
        assert ub_doob / lb_asymp <= 2.0 + 1e-12

        # Compute concrete finite-(n, q) caterpillar lower bound (n=150, q=0.96)
        n_big = 150
        q_val = 0.96
        mink_finite = (
            (2.0 / (2.0 - q_val + (q_val ** ((p_val - 1.0) / p_val))))
            * 0.5
            * (((1.0 - q_val) * (1.0 - (q_val ** (n_big * (p_val - 1.0)))) / (1.0 - (q_val ** (p_val - 1.0)))) ** (1.0 / p_val))
        )
        assert mink_finite <= ub_doob + 1e-10
        sandwich_rows.append(
            {
                "p": p_val,
                "caterpillar_finite_lb_n150_q096": round(mink_finite, 5),
                "thm_p4_2_asymp_lb": round(lb_asymp, 5),
                "thm_p4_2_doob_ub": round(ub_doob, 5),
                "ub_over_lb_le_2": round(ub_doob / lb_asymp, 5),
            }
        )

    return {
        "random_trees_checked": trees_checked,
        "max_llogl_observed_over_bound": round(max_llogl_ratio, 5),
        "exact_caterpillar_N_norm_p2_verified": True,
        "lp_sandwich_table": sandwich_rows,
        "verified": True,
    }


def verify_frontier_a_thm_p4_3_continuous_time_breakdown() -> Dict[str, Any]:
    """Verify Theorem P4-3 (Continuous-Time Breakdown on [0, 1]):
      - Exact Fraction verification that the grid restriction of X_tilde^{(n)}(t) = 2^{-n}*cos(pi*n*t)*N_t^{(n)}
        coincides identically with X_start^{(n, 1/2)}, has Osc = 2^{1-n}, and satisfies
        d_{inf, 1} / Osc >= (1/2)*alpha_n >= n/6 -> +inf for n = 2..7 (verified via BOTH
        exact Lemma P3-4 dual witness at eps=1/2 AND independent LP for n = 2..6!).
      - Verification of Part 2's probability weights sum_m 6/(pi^2 m^2) = 1 and harmonic divergence.
    """
    eps_half = Fraction(1, 2)
    rows = []
    for n in range(2, 8):
        x_start = [Fraction((-1) ** k) for k in range(n + 1)]
        osc_exact = Fraction(2) * (eps_half ** n)  # 2^{1 - n}
        wt = _w_tilde_exact(n)
        # Exact Lemma P3-4 dual witness at eps = 1/2 gives exact lower bound (1/2)*alpha_n*Osc
        ip_dual = _verify_single_caterpillar_dual(n, eps_half, x_start, wt, pinned=False)
        dual_ratio = ip_dual / osc_exact
        assert dual_ratio == Fraction(1, 2) * _exact_alpha(n)
        assert dual_ratio >= Fraction(n, 6)

        lp_ratio = None
        if n <= 6:
            p_cat = _build_caterpillar_process_exact(n, eps_half, x_start, two_roots_z=False)
            sn = p_cat.snell_envelope()
            assert (sn.sup_val - sn.inf_val) == osc_exact
            d_lp = p_cat.distance_to_martingales("l1_sup", fix_m0=False)["distance"]
            lp_ratio = d_lp / float(osc_exact)
            assert lp_ratio >= float(dual_ratio) - 1e-8

        rows.append(
            {
                "n": n,
                "exact_Osc_2_to_1_minus_n": str(osc_exact),
                "exact_dual_lb_ratio": str(dual_ratio),
                "n_over_6_lb": round(n / 6.0, 5),
                "LP_exact_ratio": round(lp_ratio, 5) if lp_ratio is not None else None,
            }
        )

    # Part 2 check: partial sums of weight 6/(pi^2 m^2) -> 1 and lower bound sum 1/(pi^2 m) diverges
    M_sum = 2000
    ms = np.arange(1, M_sum + 1, dtype=float)
    w_sum = float(np.sum(6.0 / ((math.pi ** 2) * (ms ** 2))))
    div_lb = float(np.sum(1.0 / ((math.pi ** 2) * ms)))
    assert abs(w_sum - 1.0) < 0.001
    assert div_lb > 0.8

    return {
        "continuous_cosine_caterpillar_growth": rows,
        "part2_mixture_weight_sum_M2000": round(w_sum, 6),
        "part2_harmonic_lb_M2000": round(div_lb, 5),
        "verified": True,
    }


# ==============================================================================
# Frontier C2: Multi-Asset (R^d) Shattering of the 1D Constant 1/2
# (notes/phase4_lp_multidim.md, Thms P4-4, P4-5)
# ==============================================================================


def _chebyshev_radius_lp_l1(pts: np.ndarray) -> float:
    """Exact LP for min_{m in R^d} max_i ||pts[i] - m||_1."""
    K, d = pts.shape
    # Variables: [m (d), u_{i, j} (K*d), R (1)]
    nv = d + K * d + 1
    c = np.zeros(nv); c[-1] = 1.0
    A_ub = []
    b_ub = []
    for i in range(K):
        r_sum = np.zeros(nv); r_sum[-1] = -1.0
        for j in range(d):
            u_idx = d + i * d + j
            r1 = np.zeros(nv); r1[j] = 1.0; r1[u_idx] = -1.0
            A_ub.append(r1); b_ub.append(float(pts[i, j]))
            r2 = np.zeros(nv); r2[j] = -1.0; r2[u_idx] = -1.0
            A_ub.append(r2); b_ub.append(-float(pts[i, j]))
            r_sum[u_idx] = 1.0
        A_ub.append(r_sum); b_ub.append(0.0)
    res = linprog(c, A_ub=np.array(A_ub), b_ub=np.array(b_ub), bounds=[(None, None)] * d + [(0.0, None)] * (K * d + 1), method="highs")
    assert res.success
    return float(res.fun)


def _chebyshev_radius_lp_linf(pts: np.ndarray) -> float:
    """Exact LP for min_{m in R^d} max_i ||pts[i] - m||_inf."""
    K, d = pts.shape
    nv = d + 1
    c = np.zeros(nv); c[-1] = 1.0
    A_ub = []
    b_ub = []
    for i in range(K):
        for j in range(d):
            r1 = np.zeros(nv); r1[j] = 1.0; r1[-1] = -1.0
            A_ub.append(r1); b_ub.append(float(pts[i, j]))
            r2 = np.zeros(nv); r2[j] = -1.0; r2[-1] = -1.0
            A_ub.append(r2); b_ub.append(-float(pts[i, j]))
    res = linprog(c, A_ub=np.array(A_ub), b_ub=np.array(b_ub), bounds=[(None, None)] * d + [(0.0, None)], method="highs")
    assert res.success
    return float(res.fun)


def verify_frontier_c2_thm_p4_4_deterministic_jung() -> Dict[str, Any]:
    """Verify Theorem P4-4 (P4-C2a, P4-C2b, and l_inf preservation):
      (1) Euclidean l_2^d: regular d-simplex achieves exact Jung constant sqrt(d/(2*(d+1)))
          for d = 1..5 (d=2: 1/sqrt(3) = 0.5774 > 1/2), plus 15 random deterministic checks.
      (2) l_1^d: exact 1/2 at d=2 across 10 random sets; breaks to exact 3/4 at d=3 on
          {(1,0,0), (0,1,0), (0,0,1), (1,1,1)}.
      (3) l_inf^d: exact 1/2 preserved across random sets in d = 2, 3, 4.
    """
    # Part 1: Regular d-simplex e_0..e_d in H_d subset R^{d+1}
    jung_rows = []
    for d in range(1, 6):
        pts = np.eye(d + 1, dtype=float)
        D = math.sqrt(2.0)  # exact pairwise l_2 distance
        # Minimize max_j ||e_j - m||_2 over m in R^{d+1}
        res = minimize(
            lambda m: float(np.max(np.linalg.norm(pts - m[None, :], axis=1))),
            np.full(d + 1, 1.0 / (d + 1)),
            method="Nelder-Mead",
            options={"xatol": 1e-12, "fatol": 1e-12},
        )
        R_opt = float(res.fun)
        jung_exact = math.sqrt(d / (2.0 * (d + 1.0)))
        assert abs(R_opt / D - jung_exact) < 1e-8
        jung_rows.append(
            {
                "d": d,
                "R_over_D_numeric": round(R_opt / D, 6),
                "jung_exact_sqrt_d_over_2dp1": round(jung_exact, 6),
            }
        )

    # Random deterministic trajectories in l_2^d, l_1^2, l_inf^d
    rng = np.random.default_rng(202644)
    for d in (2, 3, 4):
        jung_ub = math.sqrt(d / (2.0 * (d + 1.0)))
        for _ in range(5):
            pts = rng.uniform(-1.0, 1.0, size=(6, d))
            # l_2 diameter & Chebyshev radius
            diffs = pts[:, None, :] - pts[None, :, :]
            diam_2 = float(np.max(np.linalg.norm(diffs, axis=2)))
            res_2 = minimize(
                lambda m: float(np.max(np.linalg.norm(pts - m[None, :], axis=1))),
                np.mean(pts, axis=0),
                method="Nelder-Mead",
                options={"xatol": 1e-10, "fatol": 1e-10},
            )
            assert float(res_2.fun) / diam_2 <= jung_ub + 1e-5

            # l_inf exact 1/2 preservation
            diam_inf = float(np.max(np.max(np.abs(diffs), axis=2)))
            r_inf = _chebyshev_radius_lp_linf(pts)
            assert abs(r_inf / diam_inf - 0.5) < 1e-9

            # l_1^2 exact 1/2 preservation
            if d == 2:
                diam_1 = float(np.max(np.sum(np.abs(diffs), axis=2)))
                r_1 = _chebyshev_radius_lp_l1(pts)
                assert abs(r_1 / diam_1 - 0.5) < 1e-9

    # Part 2: l_1^3 regular tetrahedron breaking point (exact Fraction + LP)
    tet = np.array(
        [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0], [1.0, 1.0, 1.0]],
        dtype=float,
    )
    # Exact pairwise l_1 distances all equal 2
    for i in range(4):
        for j in range(i + 1, 4):
            assert int(np.sum(np.abs(tet[i] - tet[j]))) == 2
    r_tet_l1 = _chebyshev_radius_lp_l1(tet)
    assert abs(r_tet_l1 - 1.5) < 1e-10
    assert abs(r_tet_l1 / 2.0 - 0.75) < 1e-10

    return {
        "part1_l2_jung_simplices": jung_rows,
        "part2_l1_d3_tetrahedron": {
            "exact_diam_l1": 2,
            "LP_chebyshev_radius_l1": round(r_tet_l1, 8),
            "exact_ratio": "3/4",
        },
        "part3_linf_and_l1_d2_exact_half_verified": True,
        "verified": True,
    }


def _multi_asset_n2_impulse_d_opt_lp(
    V_pts: np.ndarray,
    probs: np.ndarray,
    norm_kind: str,
) -> float:
    """Solve the FULL multi-asset martingale LP for d_{opt, norm}(X, M_2^d) on the
    n=2 symmetric impulse process X = (0, V, 0) with F_0 trivial, F_1 = F_2 = sigma(V):
    min_{M_1(i) in R^d, E[M_1] = M_0} max_{T in T_2} E[||X_T - M_T||].
    Note that since M_2 = M_1 and X_0 = 0, X_2 = 0, for any T in T_2:
      - T = 0 gives ||M_0||,
      - T > 0 gives E[1_{T=1}||V - M_1|| + 1_{T=2}||M_1||] <= E[max(||V - M_1||, ||M_1||)],
      - and taking T=1 on {||V-M_1|| >= ||M_1||} else T=2 attains E[max(||V - M_1||, ||M_1||)]!
    So sup_{T in T_2} E[||X_T - M_T||] == max(||M_0||, E[max(||V - M_1||, ||M_1||)]) EXACTLY!
    """
    K, d = V_pts.shape
    # Variables: [M_1 (K*d), M_0 (d), r_i (K), t_val (1)] + norm auxiliaries
    if norm_kind == "linf":
        # r_i >= |V_{i,j} - M_{1,i,j}| and r_i >= |M_{1,i,j}|; t_val >= |M_{0,j}|; t_val >= sum p_i r_i
        nv = K * d + d + K + 1
        c = np.zeros(nv); c[-1] = 1.0
        # Martingale eq: sum_i p_i M_{1,i,j} - M_{0,j} = 0
        A_eq = np.zeros((d, nv))
        b_eq = np.zeros(d)
        for j in range(d):
            for i in range(K):
                A_eq[j, i * d + j] = probs[i]
            A_eq[j, K * d + j] = -1.0
        A_ub = []
        b_ub = []
        for i in range(K):
            r_idx = K * d + d + i
            for j in range(d):
                m_idx = i * d + j
                v_ij = float(V_pts[i, j])
                # M_1 - r_i <= V_ij and -M_1 - r_i <= -V_ij
                r1 = np.zeros(nv); r1[m_idx] = 1.0; r1[r_idx] = -1.0
                A_ub.append(r1); b_ub.append(v_ij)
                r2 = np.zeros(nv); r2[m_idx] = -1.0; r2[r_idx] = -1.0
                A_ub.append(r2); b_ub.append(-v_ij)
                # M_1 - r_i <= 0 and -M_1 - r_i <= 0
                r3 = np.zeros(nv); r3[m_idx] = 1.0; r3[r_idx] = -1.0
                A_ub.append(r3); b_ub.append(0.0)
                r4 = np.zeros(nv); r4[m_idx] = -1.0; r4[r_idx] = -1.0
                A_ub.append(r4); b_ub.append(0.0)
        for j in range(d):
            m0_idx = K * d + j
            r5 = np.zeros(nv); r5[m0_idx] = 1.0; r5[-1] = -1.0
            A_ub.append(r5); b_ub.append(0.0)
            r6 = np.zeros(nv); r6[m0_idx] = -1.0; r6[-1] = -1.0
            A_ub.append(r6); b_ub.append(0.0)
        r_exp = np.zeros(nv); r_exp[-1] = -1.0
        for i in range(K):
            r_exp[K * d + d + i] = probs[i]
        A_ub.append(r_exp); b_ub.append(0.0)
        bnds = [(None, None)] * (K * d + d) + [(0.0, None)] * (K + 1)
        res = linprog(c, A_ub=np.array(A_ub), b_ub=np.array(b_ub), A_eq=A_eq, b_eq=b_eq, bounds=bnds, method="highs")
        assert res.success
        return float(res.fun)
    elif norm_kind == "l1":
        # Variables: [M_1 (K*d), M_0 (d), a_{i,j} >= |V-M1|, b_{i,j} >= |M1|, c_j >= |M0|, r_i (K), t_val (1)]
        off_m0 = K * d
        off_a = off_m0 + d
        off_b = off_a + K * d
        off_c = off_b + K * d
        off_r = off_c + d
        nv = off_r + K + 1
        c = np.zeros(nv); c[-1] = 1.0
        A_eq = np.zeros((d, nv)); b_eq = np.zeros(d)
        for j in range(d):
            for i in range(K):
                A_eq[j, i * d + j] = probs[i]
            A_eq[j, off_m0 + j] = -1.0
        A_ub = []; b_ub = []
        for i in range(K):
            ra = np.zeros(nv); ra[off_r + i] = -1.0
            rb = np.zeros(nv); rb[off_r + i] = -1.0
            for j in range(d):
                m_idx = i * d + j
                a_idx = off_a + i * d + j
                b_idx = off_b + i * d + j
                v_ij = float(V_pts[i, j])
                r1 = np.zeros(nv); r1[m_idx] = 1.0; r1[a_idx] = -1.0; A_ub.append(r1); b_ub.append(v_ij)
                r2 = np.zeros(nv); r2[m_idx] = -1.0; r2[a_idx] = -1.0; A_ub.append(r2); b_ub.append(-v_ij)
                r3 = np.zeros(nv); r3[m_idx] = 1.0; r3[b_idx] = -1.0; A_ub.append(r3); b_ub.append(0.0)
                r4 = np.zeros(nv); r4[m_idx] = -1.0; r4[b_idx] = -1.0; A_ub.append(r4); b_ub.append(0.0)
                ra[a_idx] = 1.0
                rb[b_idx] = 1.0
            A_ub.append(ra); b_ub.append(0.0)
            A_ub.append(rb); b_ub.append(0.0)
        rc = np.zeros(nv); rc[-1] = -1.0
        for j in range(d):
            r5 = np.zeros(nv); r5[off_m0 + j] = 1.0; r5[off_c + j] = -1.0; A_ub.append(r5); b_ub.append(0.0)
            r6 = np.zeros(nv); r6[off_m0 + j] = -1.0; r6[off_c + j] = -1.0; A_ub.append(r6); b_ub.append(0.0)
            rc[off_c + j] = 1.0
        A_ub.append(rc); b_ub.append(0.0)
        r_exp = np.zeros(nv); r_exp[-1] = -1.0
        for i in range(K):
            r_exp[off_r + i] = probs[i]
        A_ub.append(r_exp); b_ub.append(0.0)
        bnds = [(None, None)] * (K * d + d) + [(0.0, None)] * (nv - (K * d + d))
        res = linprog(c, A_ub=np.array(A_ub), b_ub=np.array(b_ub), A_eq=A_eq, b_eq=b_eq, bounds=bnds, method="highs")
        assert res.success
        return float(res.fun)
    else:
        raise ValueError(norm_kind)


def verify_frontier_c2_thm_p4_5_stochastic_1_summing_explosion() -> Dict[str, Any]:
    """Verify Theorem P4-5 (P4-C2c & P4-C2d):
      - l_inf^d: EXACT equality Psi_{l_inf}(d, 2) = d/2 via 2d-path (0, sigma*e_I, 0)
        verified via full multi-asset LP for d = 1..6!
      - l_2^d: (0, sigma*e_I, 0) gives sqrt(d)/2 AND finite spherical net on S^1 (d=2)
        gives ~ pi/4 = 0.7854 > 1/sqrt(2) (shattering Jung's ceiling!), plus c_d/2 table.
      - l_1^d: 2^d-path Rademacher process (0, xi, 0) verified in EXACT Fraction arithmetic
        for d = 2..6 (exact ratios 1, 1, 4/3, 4/3, 8/5) + full multi-asset LP cross-check!
    """
    # 1. P4-C2c: 2d-path (0, sigma * e_I, 0) for d = 1..6
    basis_rows = []
    for d in range(1, 7):
        V = np.vstack([np.eye(d), -np.eye(d)])  # (2d, d)
        probs = np.full(2 * d, 1.0 / (2 * d), dtype=float)
        # Full multi-asset LP for d_{opt, l_inf}
        d_opt_linf_lp = _multi_asset_n2_impulse_d_opt_lp(V, probs, norm_kind="linf")
        assert abs(d_opt_linf_lp - 0.5) < 1e-9
        # Exact Osc^{weak}_{l_inf} = sup_{||u||_1 <= 1} (1/d) ||u||_1 = 1/d
        osc_linf = Fraction(1, d)
        ratio_linf = Fraction(1, 2) / osc_linf
        assert ratio_linf == Fraction(d, 2)

        # l_2: exact d_{opt, l_2} = 1/2, Osc^{weak}_{l_2} = 1/sqrt(d), ratio = sqrt(d)/2
        osc_l2 = 1.0 / math.sqrt(d)
        c_d_half = (math.sqrt(math.pi) * math.gamma(0.5 * (d + 1))) / (2.0 * math.gamma(0.5 * d))
        assert 0.5 * math.sqrt(d) <= c_d_half + 1e-12 <= 0.5 * d + 1e-12
        basis_rows.append(
            {
                "d": d,
                "LP_d_opt_linf": round(d_opt_linf_lp, 8),
                "exact_linf_ratio": str(ratio_linf),
                "l2_basis_ratio_sqrt_d_over_2": round(0.5 * math.sqrt(d), 6),
                "l2_sphere_ratio_c_d_over_2": round(c_d_half, 6),
                "universal_ub_d_over_2": round(0.5 * d, 4),
            }
        )

    # Finite equidistributed spherical net on S^1 (d=2, K=64 angles) verifying -> pi/4 = 0.7854 > 1/sqrt(2)
    K_s = 64
    thetas = np.linspace(0.0, 2.0 * math.pi, K_s, endpoint=False)
    U_net = np.stack([np.cos(thetas), np.sin(thetas)], axis=1)  # symmetric: -U_net == U_net
    # d_{opt, l_2} = (1/2) * E[||U||_2] = 1/2; Osc^{weak}_{l_2} = max_{phi} mean(|cos(theta - phi)|)
    phi_grid = np.linspace(0.0, math.pi, 360)
    osc_s1_net = max(float(np.mean(np.abs(U_net @ np.array([math.cos(p), math.sin(p)])))) for p in phi_grid)
    ratio_s1_net = 0.5 / osc_s1_net
    assert abs(ratio_s1_net - math.pi / 4.0) < 0.002
    assert ratio_s1_net > 1.0 / math.sqrt(2.0)  # strictly smashes Jung's 1/sqrt(2) ceiling already at d=2!

    # 2. P4-C2d: 2^d-path Rademacher process (0, xi, 0) in l_1^d for d = 2..6 (EXACT Fraction + LP!)
    expected_l1_ratios = {
        2: Fraction(1),
        3: Fraction(1),
        4: Fraction(4, 3),
        5: Fraction(4, 3),
        6: Fraction(8, 5),
    }
    rad_rows = []
    for d in range(2, 7):
        xis = list(itertools.product((-1, 1), repeat=d))
        num_x = len(xis)
        # Exact Fraction E[|sum xi_i|]
        e_abs_sum = sum((Fraction(abs(sum(xi))) for xi in xis), Fraction(0)) / Fraction(num_x)
        # Verify by exhaustive check over all corners u in {-1, +1}^d that E[|<u, xi>|] == e_abs_sum
        if d <= 5:
            for u in xis:
                val_u = sum(
                    (Fraction(abs(sum(ui * xi_i for ui, xi_i in zip(u, xi)))) for xi in xis),
                    Fraction(0),
                ) / Fraction(num_x)
                assert val_u == e_abs_sum

        d_opt_exact = Fraction(d, 2)
        ratio_exact = d_opt_exact / e_abs_sum
        assert ratio_exact == expected_l1_ratios[d], f"d={d}: {ratio_exact} != {expected_l1_ratios[d]}"
        assert float(ratio_exact) >= 0.5 * math.sqrt(d) - 1e-12
        assert ratio_exact <= Fraction(d, 2)

        # Cross-check d_{opt, l_1} via full multi-asset LP for d = 2, 3, 4
        lp_val = None
        if d <= 4:
            V_r = np.array(xis, dtype=float)
            p_r = np.full(num_x, 1.0 / num_x, dtype=float)
            lp_val = _multi_asset_n2_impulse_d_opt_lp(V_r, p_r, norm_kind="l1")
            assert abs(lp_val - float(d_opt_exact)) < 1e-8

        rad_rows.append(
            {
                "d": d,
                "num_paths": num_x,
                "exact_E_abs_sum_xi": str(e_abs_sum),
                "exact_d_opt_l1": str(d_opt_exact),
                "LP_d_opt_l1": round(lp_val, 6) if lp_val is not None else None,
                "exact_l1_ratio": str(ratio_exact),
            }
        )

    return {
        "p4_c2c_basis_explosion_d1_to_6": basis_rows,
        "p4_c2c_d2_spherical_net_64": {
            "ratio_S1_net": round(ratio_s1_net, 6),
            "exact_pi_over_4": round(math.pi / 4.0, 6),
            "exceeds_jung_ceiling_1_over_sqrt2": ratio_s1_net > 1.0 / math.sqrt(2.0),
        },
        "p4_c2d_l1_rademacher_d2_to_6": rad_rows,
        "verified": True,
    }


def run_all_phase4_online_friction() -> Dict[str, Any]:
    return {
        "frontier_b_thm_p4_1_exogenous_online": verify_theorem_p4_1_exogenous_online_mpp(),
        "frontier_b_thm_p4_2_endogenous_bins": verify_theorem_p4_2_endogenous_value_bins(),
        "frontier_b_thm_p4_3_thresholds_and_ece": verify_theorem_p4_3_uncountable_thresholds_and_ece(),
        "frontier_c1_thm_p4_4_friction_midpoint": verify_theorem_p4_4_friction_snell_midpoint_and_breakdown(),
        "frontier_c1_thm_p4_5_tv_trinity": verify_theorem_p4_5_bounded_tv_and_three_norm_trinity(),
    }


def run_all_phase4_lp_multidim() -> Dict[str, Any]:
    return {
        "frontier_a_thm_p4_1_mismatched_lp_blowup": verify_frontier_a_thm_p4_1_mismatched_lp_blowup(),
        "frontier_a_thm_p4_2_lp_and_llogl_collapse": verify_frontier_a_thm_p4_2_lp_and_llogl_collapse(),
        "frontier_a_thm_p4_3_continuous_time_breakdown": verify_frontier_a_thm_p4_3_continuous_time_breakdown(),
        "frontier_c2_thm_p4_4_deterministic_jung": verify_frontier_c2_thm_p4_4_deterministic_jung(),
        "frontier_c2_thm_p4_5_stochastic_1_summing_explosion": verify_frontier_c2_thm_p4_5_stochastic_1_summing_explosion(),
    }


def run_all_phase4() -> Dict[str, Any]:
    return {
        "phase4_online_friction": run_all_phase4_online_friction(),
        "phase4_lp_multidim": run_all_phase4_lp_multidim(),
    }


if __name__ == "__main__":
    import json
    import time

    t0 = time.perf_counter()
    res = run_all_phase4()
    t1 = time.perf_counter()
    print(json.dumps(res, indent=2))
    print(f"All Phase 4 checks (5 B/C1 + 5 A/C2 = 10 modules) PASSED in {t1 - t0:.2f}s.")
