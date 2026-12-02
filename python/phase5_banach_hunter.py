"""Phase 5 Peak B Numerical Hunter: Testing Psi_E(n) =? (1/2) * pi_1(id_E) across
finite-dimensional normed spaces E = (R^d, ||.||) and horizons n = 2, 3!

Uses:
  1. Exact Supermartingale-Envelope LP for d_{opt, E}(X, M_n(E)) (exact for
     polyhedral norms l_1^d, l_inf^d, and 128-facet dual approximation + exact
     Snell-envelope nonlinear polishing for l_2^2, l_2^3, l_p^2).
  2. Exact pi_1(id_E) LP over dense unit-sphere nets.
  3. Adversarial random-tree + evolutionary/Nelder-Mead search over n=2, 3 processes
     (both trivial and general F_0, asymmetric weights, rotations, caterpillars,
     non-symmetric trees) to test if ANY process beats (1/2) * pi_1(id_E)!
"""

from __future__ import annotations

import itertools
import json
import math
import time
from typing import Any, Dict, List, Sequence, Tuple

import numpy as np
from scipy.optimize import linprog, minimize


# ==============================================================================
# Norm Utilities & Dual Unit Ball Nets
# ==============================================================================


def lp_norm(x: np.ndarray, p: float) -> np.ndarray:
    if math.isinf(p):
        return np.max(np.abs(x), axis=-1)
    if p == 1.0:
        return np.sum(np.abs(x), axis=-1)
    if p == 2.0:
        return np.linalg.norm(x, axis=-1)
    return np.sum(np.abs(x) ** p, axis=-1) ** (1.0 / p)


def dual_p(p: float) -> float:
    if math.isinf(p):
        return 1.0
    if p == 1.0:
        return float("inf")
    return p / (p - 1.0)


def dual_ball_net(d: int, p: float, n_pts: int = 128) -> np.ndarray:
    """Return a symmetric set of dual unit vectors U (shape (K, d)) with ||u||_{p*} = 1
    (exact extreme points for l_1^d and l_inf^d; dense net for l_2^d and l_p^2).
    """
    q = dual_p(p)
    if math.isinf(p):
        # E = l_inf^d -> E* = l_1^d, extreme points +-e_i
        return np.vstack([np.eye(d), -np.eye(d)])
    if p == 1.0:
        # E = l_1^d -> E* = l_inf^d, extreme points {-1, +1}^d
        return np.array(list(itertools.product((-1.0, 1.0), repeat=d)), dtype=float)
    if d == 2:
        thetas = np.linspace(0.0, 2.0 * math.pi, n_pts, endpoint=False)
        raw = np.stack([np.cos(thetas), np.sin(thetas)], axis=1)
        norms = lp_norm(raw, q)
        return raw / norms[:, None]
    if d == 3 and p == 2.0:
        # Antipodal Fibonacci sphere on S^2
        half = n_pts // 2
        idx = np.arange(half, dtype=float) + 0.5
        phi = np.arccos(1.0 - 2.0 * idx / half)
        theta = math.pi * (1.0 + math.sqrt(5.0)) * idx
        pts = np.stack(
            [np.sin(phi) * np.cos(theta), np.sin(phi) * np.sin(theta), np.cos(phi)],
            axis=1,
        )
        return np.vstack([pts, -pts])
    raise ValueError(f"Unsupported (d={d}, p={p})")


def primal_ball_net(d: int, p: float, n_pts: int = 128) -> np.ndarray:
    """Return points on the PRIMAL unit sphere {v : ||v||_p = 1} for pi_1(id_E) LP."""
    if d == 2:
        thetas = np.linspace(0.0, 2.0 * math.pi, n_pts, endpoint=False)
        raw = np.stack([np.cos(thetas), np.sin(thetas)], axis=1)
        return raw / lp_norm(raw, p)[:, None]
    if d == 3 and p == 2.0:
        return dual_ball_net(3, 2.0, n_pts=n_pts)
    if p == 1.0:
        # Include vertices, edge midpoints, face centers, Rademacher corners, and random points
        pts = []
        # All {-1, 0, +1}^d nonzero
        for v in itertools.product((-1.0, 0.0, 1.0), repeat=d):
            if any(c != 0.0 for c in v):
                arr = np.array(v, dtype=float)
                pts.append(arr / np.sum(np.abs(arr)))
        # Also {-2, -1, 0, 1, 2}^d for d <= 3 to catch any non-obvious l_1^3 extreme point!
        if d <= 3:
            for v in itertools.product((-2.0, -1.0, 0.0, 1.0, 2.0), repeat=d):
                if any(c != 0.0 for c in v):
                    arr = np.array(v, dtype=float)
                    pts.append(arr / np.sum(np.abs(arr)))
        rng = np.random.default_rng(202650 + d)
        rand_v = rng.normal(size=(200, d))
        rand_v /= np.sum(np.abs(rand_v), axis=1, keepdims=True)
        pts.extend(rand_v)
        return np.unique(np.round(np.array(pts, dtype=float), 10), axis=0)
    raise ValueError(f"Unsupported primal net (d={d}, p={p})")


def compute_pi1_lp(d: int, p: float, n_primal: int = 128, n_dual: int = 128) -> Dict[str, Any]:
    """Compute pi_1(id_E) = sup_{prob mu on S_E} 1 / (sup_{u in S_{E*}} E_mu[|<u, v>|])
    via LP: min_{mu >= 0, sum mu = 1, t} t  s.t.  sum_i mu_i |<u_j, v_i>| <= t  for all j.
    Then pi_1(id_E) = 1 / t*!
    """
    V = primal_ball_net(d, p, n_pts=n_primal)
    U = dual_ball_net(d, p, n_pts=n_dual)
    # Keep only one from each antipodal pair in U (since |<u, v>| is even)
    n_v = len(V)
    M_abs = np.abs(U @ V.T)  # (n_u, n_v)

    nv = n_v + 1
    c = np.zeros(nv); c[-1] = 1.0
    A_eq = np.zeros((1, nv)); A_eq[0, :n_v] = 1.0
    b_eq = np.array([1.0])
    A_ub = np.hstack([M_abs, -np.ones((len(U), 1))])
    b_ub = np.zeros(len(U))
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=[(0.0, None)] * nv, method="highs")
    assert res.success
    t_opt = float(res.fun)
    mu_opt = res.x[:n_v]
    support_idx = np.where(mu_opt > 1e-6)[0]
    return {
        "d": d,
        "p": p,
        "pi1_est": 1.0 / t_opt,
        "half_pi1_est": 0.5 / t_opt,
        "num_support_pts": int(len(support_idx)),
        "support_weights": [round(float(mu_opt[i]), 4) for i in support_idx[:10]],
    }


# ==============================================================================
# General Finite Probability Tree in R^d + Exact Snell & Supermartingale LP
# ==============================================================================


class VectorTree:
    """General finite filtered probability tree with R^d-valued process X_t(atom)."""

    def __init__(
        self,
        horizon: int,
        dim: int,
        nodes_by_t: List[List[int]],
        parent: Dict[Tuple[int, int], int],
        children: Dict[Tuple[int, int], List[int]],
        probs: List[np.ndarray],
        X: List[np.ndarray],  # X[t] has shape (num_nodes_t, dim)
    ):
        self.n = horizon
        self.d = dim
        self.nodes_by_t = nodes_by_t
        self.parent = parent
        self.children = children
        self.probs = probs
        self.X = X
        # Precompute conditional transition weights p(child | parent)
        self.cond_p: Dict[Tuple[int, int], np.ndarray] = {}
        for t in range(self.n):
            for a in self.nodes_by_t[t]:
                chs = self.children[(t, a)]
                pa = float(self.probs[t][a])
                self.cond_p[(t, a)] = np.array(
                    [float(self.probs[t + 1][c]) / pa for c in chs], dtype=float
                )
        # Precompute projection matrix from terminal nodes (t=n) to every node (t, a)
        n_term = len(self.nodes_by_t[self.n])
        self.proj: List[np.ndarray] = [None] * (self.n + 1)  # type: ignore
        self.proj[self.n] = np.eye(n_term, dtype=float)
        for t in range(self.n - 1, -1, -1):
            nt = len(self.nodes_by_t[t])
            mat = np.zeros((nt, n_term), dtype=float)
            for a in self.nodes_by_t[t]:
                chs = self.children[(t, a)]
                cp = self.cond_p[(t, a)]
                for k_i, ch in enumerate(chs):
                    mat[a] += cp[k_i] * self.proj[t + 1][ch]
            self.proj[t] = mat

    @classmethod
    def make_tree(
        cls,
        branch_schedule: Sequence[int],
        dim: int,
        probs_schedule: Sequence[np.ndarray] | None = None,
        n_roots: int = 1,
        root_probs: np.ndarray | None = None,
        rng: np.random.Generator | None = None,
    ) -> "VectorTree":
        """Build a tree with n_roots at t=0 and branching factor branch_schedule[t] at step t."""
        n = len(branch_schedule)
        if rng is None:
            rng = np.random.default_rng(0)
        nodes_by_t: List[List[int]] = [list(range(n_roots))]
        parent: Dict[Tuple[int, int], int] = {}
        children: Dict[Tuple[int, int], List[int]] = {}
        if root_probs is None:
            r_p = np.full(n_roots, 1.0 / n_roots, dtype=float)
        else:
            r_p = np.array(root_probs, dtype=float)
            r_p /= np.sum(r_p)
        probs: List[np.ndarray] = [r_p]

        for t in range(n):
            b = int(branch_schedule[t])
            nxt_nodes = []
            nxt_probs = []
            cur_id = 0
            for a in nodes_by_t[t]:
                if probs_schedule is not None:
                    cp = np.array(probs_schedule[t], dtype=float)
                    cp /= np.sum(cp)
                else:
                    cp = np.full(b, 1.0 / b, dtype=float)
                chs = []
                for c_idx in range(b):
                    nxt_nodes.append(cur_id)
                    chs.append(cur_id)
                    parent[(t + 1, cur_id)] = a
                    nxt_probs.append(float(probs[t][a]) * float(cp[c_idx]))
                    cur_id += 1
                children[(t, a)] = chs
            nodes_by_t.append(nxt_nodes)
            probs.append(np.array(nxt_probs, dtype=float))

        X = [rng.normal(size=(len(nodes_by_t[t]), dim)) for t in range(n + 1)]
        return cls(n, dim, nodes_by_t, parent, children, probs, X)

    def with_X(self, X_new: List[np.ndarray]) -> "VectorTree":
        return VectorTree(
            self.n, self.d, self.nodes_by_t, self.parent, self.children, self.probs, X_new
        )

    def scalar_osc(self, u: np.ndarray) -> float:
        """Exact 1D Snell oscillation Osc(<u, X>)."""
        U = self.X[self.n] @ u
        L = U.copy()
        for t in range(self.n - 1, -1, -1):
            xt = self.X[t] @ u
            U_new = np.empty(len(self.nodes_by_t[t]), dtype=float)
            L_new = np.empty(len(self.nodes_by_t[t]), dtype=float)
            for a in self.nodes_by_t[t]:
                chs = self.children[(t, a)]
                cp = self.cond_p[(t, a)]
                U_new[a] = max(float(xt[a]), float(cp @ U[chs]))
                L_new[a] = min(float(xt[a]), float(cp @ L[chs]))
            U, L = U_new, L_new
        return float(self.probs[0] @ (U - L))

    def weak_osc(self, p: float, dual_U: np.ndarray) -> float:
        """Compute Osc_E^{weak}(X) = sup_{||u||_{p*} <= 1} Osc(<u, X>) using dual_U + local polish."""
        best = 0.0
        best_u = dual_U[0]
        for u in dual_U:
            val = self.scalar_osc(u)
            if val > best:
                best = val
                best_u = u
        # Local continuous polish for smooth dual balls (l_2^d, l_p^2)
        if not math.isinf(p) and p != 1.0:
            q = dual_p(p)
            if self.d == 2:
                ang0 = math.atan2(best_u[1], best_u[0])
                for delta_a in np.linspace(-0.04, 0.04, 17):
                    a_c = ang0 + delta_a
                    u_c = np.array([math.cos(a_c), math.sin(a_c)])
                    u_c /= float(lp_norm(u_c, q))
                    val = self.scalar_osc(u_c)
                    if val > best:
                        best = val
            elif self.d == 3 and p == 2.0:
                res = minimize(
                    lambda v: -self.scalar_osc(v / max(1e-12, float(np.linalg.norm(v)))),
                    best_u,
                    method="Nelder-Mead",
                    options={"xatol": 1e-6, "fatol": 1e-7, "maxiter": 150},
                )
                if -float(res.fun) > best:
                    best = -float(res.fun)
        return best

    def snell_d_opt_for_M(self, M_term: np.ndarray, p: float) -> float:
        """Exact sup_{T in T_n} E[||X_T - M_T||_p] for a given terminal martingale M_term (n_term, d)."""
        U = lp_norm(self.X[self.n] - M_term, p)
        for t in range(self.n - 1, -1, -1):
            Mt = self.proj[t] @ M_term
            yt = lp_norm(self.X[t] - Mt, p)
            U_new = np.empty(len(self.nodes_by_t[t]), dtype=float)
            for a in self.nodes_by_t[t]:
                chs = self.children[(t, a)]
                cp = self.cond_p[(t, a)]
                U_new[a] = max(float(yt[a]), float(cp @ U[chs]))
            U = U_new
        return float(self.probs[0] @ U)

    def d_opt_lp(self, p: float, dual_U: np.ndarray, polish: bool = True) -> Tuple[float, np.ndarray]:
        """Solve the Supermartingale-Envelope LP:
            min_{M_term in R^{n_term x d}, U_t(a)} sum_{a in F_0} p_0(a) U_0(a)
            s.t. U_t(a) >= <u, X_t(a) - M_t(a)>  for all u in dual_U
                 U_t(a) >= sum_{c} p(c|a) U_{t+1}(c)
        EXACT for l_1^d and l_inf^d; polyhedral lower bound + exact Snell polishing for l_2^d / l_p^2!
        """
        n_term = len(self.nodes_by_t[self.n])
        node_offsets = []
        tot_nodes = 0
        for t in range(self.n + 1):
            node_offsets.append(tot_nodes)
            tot_nodes += len(self.nodes_by_t[t])

        off_U = n_term * self.d
        nv = off_U + tot_nodes
        c = np.zeros(nv, dtype=float)
        for a in self.nodes_by_t[0]:
            c[off_U + a] = float(self.probs[0][a])

        # Build sparse-ish rows directly
        A_ub_rows = []
        b_ub_vals = []
        # 1. Supermartingale constraints: sum_c p(c|a) U_{t+1}(c) - U_t(a) <= 0
        for t in range(self.n):
            for a in self.nodes_by_t[t]:
                row = np.zeros(nv, dtype=float)
                row[off_U + node_offsets[t] + a] = -1.0
                chs = self.children[(t, a)]
                cp = self.cond_p[(t, a)]
                for k_i, ch in enumerate(chs):
                    row[off_U + node_offsets[t + 1] + ch] = float(cp[k_i])
                A_ub_rows.append(row)
                b_ub_vals.append(0.0)

        # 2. Envelope constraints: <u, X_t(a) - M_t(a)> <= U_t(a)  <=>  -<u, M_t(a)> - U_t(a) <= -<u, X_t(a)>
        for t in range(self.n + 1):
            Pt = self.proj[t]  # (nt, n_term)
            for a in self.nodes_by_t[t]:
                u_var = off_U + node_offsets[t] + a
                proj_a = Pt[a]  # (n_term,)
                x_a = self.X[t][a]
                # Vectorized over all u in dual_U
                # coeff on M_term[j, coord] is -proj_a[j] * u[coord]
                n_u = len(dual_U)
                block = np.zeros((n_u, nv), dtype=float)
                # Reshape outer product: (n_u, n_term, d) -> (n_u, n_term*d)
                block[:, :off_U] = -(proj_a[None, :, None] * dual_U[:, None, :]).reshape(n_u, off_U)
                block[:, u_var] = -1.0
                rhs = -(dual_U @ x_a)
                A_ub_rows.append(block)
                b_ub_vals.append(rhs)

        A_ub = np.vstack([r if r.ndim == 2 else r[None, :] for r in A_ub_rows])
        b_ub = np.concatenate([v if isinstance(v, np.ndarray) else np.array([v]) for v in b_ub_vals])
        bounds = [(None, None)] * off_U + [(0.0, None)] * tot_nodes
        res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
        assert res.success, f"LP failed: {res.message}"
        M_opt = res.x[:off_U].reshape(n_term, self.d)
        lp_val = float(res.fun)

        # Evaluate TRUE exact Snell d_opt for M_opt (gives exact upper bound on true d_opt!)
        true_val = self.snell_d_opt_for_M(M_opt, p)
        if polish and (not math.isinf(p) and p != 1.0) and abs(true_val - lp_val) > 1e-6:
            # Polish M_term directly on exact Snell objective to close any polyhedral gap
            res_p = minimize(
                lambda m_flat: self.snell_d_opt_for_M(m_flat.reshape(n_term, self.d), p),
                M_opt.ravel(),
                method="Powell",
                options={"xtol": 1e-7, "ftol": 1e-7, "maxiter": 400},
            )
            if float(res_p.fun) < true_val:
                true_val = float(res_p.fun)
                M_opt = res_p.x.reshape(n_term, self.d)
        return true_val, M_opt

    def d_inf1_lp(self, p: float, dual_U: np.ndarray) -> float:
        """Exact LP for pathwise d_{inf, 1, E}(X, M_n(E)) = inf_M E[max_{0<=t<=n} ||X_t - M_t||_E]."""
        n_term = len(self.nodes_by_t[self.n])
        off_Z = n_term * self.d
        nv = off_Z + n_term
        c = np.zeros(nv, dtype=float)
        c[off_Z:] = self.probs[self.n]

        # Trace ancestor of each leaf at every time t
        anc = np.zeros((n_term, self.n + 1), dtype=int)
        for leaf in range(n_term):
            cur = leaf
            anc[leaf, self.n] = cur
            for t in range(self.n, 0, -1):
                cur = self.parent[(t, cur)]
                anc[leaf, t - 1] = cur

        A_blocks = []
        b_blocks = []
        n_u = len(dual_U)
        for leaf in range(n_term):
            for t in range(self.n + 1):
                a = int(anc[leaf, t])
                proj_a = self.proj[t][a]
                x_a = self.X[t][a]
                block = np.zeros((n_u, nv), dtype=float)
                block[:, :off_Z] = -(proj_a[None, :, None] * dual_U[:, None, :]).reshape(n_u, off_Z)
                block[:, off_Z + leaf] = -1.0
                rhs = -(dual_U @ x_a)
                A_blocks.append(block)
                b_blocks.append(rhs)

        A_ub = np.vstack(A_blocks)
        b_ub = np.concatenate(b_blocks)
        bounds = [(None, None)] * off_Z + [(0.0, None)] * n_term
        res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
        assert res.success
        return float(res.fun)


# ==============================================================================
# Hunting Routines Across All Target Normed Spaces & Horizons
# ==============================================================================


def hunt_space(
    label: str,
    d: int,
    p: float,
    target_half_pi1: float,
    schedules_n2: List[Tuple[str, Sequence[int], int, Sequence[np.ndarray] | None]],
    schedules_n3: List[Tuple[str, Sequence[int], int, Sequence[np.ndarray] | None]],
    n_dual_lp: int = 32,
    n_dual_osc: int = 128,
    n_random_per_sched: int = 12,
    seed: int = 202651,
) -> Dict[str, Any]:
    rng = np.random.default_rng(seed)
    U_lp = dual_ball_net(d, p, n_pts=n_dual_lp)
    U_osc = dual_ball_net(d, p, n_pts=n_dual_osc)

    def eval_tree(tree: VectorTree, polish: bool = False) -> float:
        osc = tree.weak_osc(p, U_osc)
        if osc < 1e-10:
            return 0.0
        d_opt, _ = tree.d_opt_lp(p, U_lp, polish=polish)
        return d_opt / osc

    results_by_n: Dict[str, Any] = {}
    for n_tag, sched_list in (("n=2", schedules_n2), ("n=3", schedules_n3)):
        best_ratio = 0.0
        best_desc = ""
        best_tree = None
        trials_run = 0

        for s_name, b_sched, n_roots, p_sched in sched_list:
            for k_trial in range(n_random_per_sched):
                tree = VectorTree.make_tree(
                    b_sched, d, probs_schedule=p_sched, n_roots=n_roots, rng=rng
                )
                # Mix structured initializations (impulse, alternating, caterpillar-like, random)
                if k_trial == 0:
                    # Symmetric impulse-like: X_0 = 0, X_n = 0
                    tree.X[0][:] = 0.0
                    tree.X[-1][:] = 0.0
                elif k_trial == 1 and len(b_sched) == 3:
                    # Alternating signs across t=0,1,2,3 (caterpillar-inspired!)
                    for t in range(tree.n + 1):
                        tree.X[t] = ((-1.0) ** t) * np.abs(tree.X[t])
                elif k_trial == 2 and len(b_sched) == 3:
                    # Multi-step rotation in 2D / 3D
                    n1 = len(tree.nodes_by_t[1])
                    angs = np.linspace(0.0, 2.0 * math.pi, n1, endpoint=False)
                    tree.X[0][:] = 0.0
                    for i in range(n1):
                        tree.X[1][i, 0] = math.cos(angs[i])
                        tree.X[1][i, 1] = math.sin(angs[i])
                        if d >= 3:
                            tree.X[1][i, 2] = (-1.0) ** i
                    for i in range(len(tree.nodes_by_t[2])):
                        par = tree.parent[(2, i)]
                        # Rotate 90 degrees or negate at step 2
                        v = tree.X[1][par]
                        if d == 2:
                            rot = np.array([-v[1], v[0]]) if (i % 2 == 0) else np.array([v[1], -v[0]])
                            tree.X[2][i] = rot
                        else:
                            tree.X[2][i] = np.roll(v, 1) * (1.0 if i % 2 == 0 else -1.0)
                    tree.X[3][:] = 0.0
                elif k_trial == 3:
                    # Random sparse / {-1, 0, +1} values
                    tree.X = [
                        rng.choice([-1.0, 0.0, 1.0], size=(len(tree.nodes_by_t[t]), d))
                        for t in range(tree.n + 1)
                    ]

                r = eval_tree(tree, polish=False)
                trials_run += 1
                if r > best_ratio:
                    best_ratio = r
                    best_desc = f"{s_name}_trial{k_trial}"
                    best_tree = tree

        # Run targeted stochastic hill-climbing / evolutionary refinement from best_tree!
        if best_tree is not None:
            cur_X = [arr.copy() for arr in best_tree.X]
            cur_r = best_ratio
            for step_sz in (0.3, 0.1, 0.03):
                for _ in range(35):
                    cand_X = [arr + rng.normal(0.0, step_sz, size=arr.shape) for arr in cur_X]
                    cand_tree = best_tree.with_X(cand_X)
                    r = eval_tree(cand_tree, polish=False)
                    trials_run += 1
                    if r > cur_r + 1e-7:
                        cur_r = r
                        cur_X = cand_X
            best_tree = best_tree.with_X(cur_X)
            # Final high-precision evaluation with polishing + dense U_osc!
            best_ratio_exact = eval_tree(best_tree, polish=True)
        else:
            best_ratio_exact = 0.0

        results_by_n[n_tag] = {
            "trials_run": trials_run,
            "best_topology": best_desc,
            "max_ratio_found": round(best_ratio_exact, 6),
            "target_half_pi1": round(target_half_pi1, 6),
            "exceeds_half_pi1": bool(best_ratio_exact > target_half_pi1 + 1e-4),
        }

    return {
        "space": label,
        "d": d,
        "p": p,
        "results": results_by_n,
    }


def main() -> None:
    t0 = time.perf_counter()
    report: Dict[str, Any] = {}

    # 1. Compute exact pi_1(id_E) via LP across all target Banach spaces!
    pi1_table = {}
    for name, d, p, n_pr, n_du in (
        ("l2_2", 2, 2.0, 256, 256),
        ("l2_3", 3, 2.0, 300, 300),
        ("l1_2", 2, 1.0, 128, 128),
        ("l1_3", 3, 1.0, 128, 128),
        ("l1_4", 4, 1.0, 128, 128),
        ("l1.5_2", 2, 1.5, 256, 256),
        ("l3_2", 2, 3.0, 256, 256),
        ("l4_2", 2, 4.0, 256, 256),
    ):
        pi1_table[name] = compute_pi1_lp(d, p, n_primal=n_pr, n_dual=n_du)
    report["pi1_lp_table"] = pi1_table

    # 2. Hunt l_2^2 at n = 2 and n = 3 vs pi/4 = 0.785398
    sched_2_l22 = [
        ("n2_4br_unif", [4, 1], 1, None),
        ("n2_8br_unif", [8, 1], 1, None),
        ("n2_3x2_asym", [3, 2], 1, [np.array([0.6, 0.25, 0.15]), np.array([0.8, 0.2])]),
        ("n2_2root_2x2", [2, 2], 2, None),
        ("n2_cat_q02", [2, 2], 1, [np.array([0.8, 0.2]), np.array([0.8, 0.2])]),
    ]
    sched_3_l22 = [
        ("n3_2x2x2_unif", [2, 2, 2], 1, None),
        ("n3_4x2x1_unif", [4, 2, 1], 1, None),
        ("n3_3x2x2_asym", [3, 2, 2], 1, [np.array([0.5, 0.3, 0.2]), np.array([0.7, 0.3]), np.array([0.7, 0.3])]),
        ("n3_cat_q02", [2, 2, 2], 1, [np.array([0.8, 0.2]), np.array([0.8, 0.2]), np.array([0.8, 0.2])]),
        ("n3_2root_2x2x1", [2, 2, 1], 2, None),
    ]
    report["hunt_l2_2"] = hunt_space(
        "l_2^2", 2, 2.0, math.pi / 4.0, sched_2_l22, sched_3_l22,
        n_dual_lp=32, n_dual_osc=180, n_random_per_sched=10, seed=202651
    )

    # 3. Hunt l_2^3 at n = 2 and n = 3 vs 1.0 (plus explicit Fibonacci sphere net check!)
    U_s2_60 = dual_ball_net(3, 2.0, n_pts=60)
    t_fib = VectorTree.make_tree([60, 1], 3)
    t_fib.X[0][:] = 0.0
    t_fib.X[1] = U_s2_60.copy()
    t_fib.X[2][:] = 0.0
    osc_fib = t_fib.weak_osc(2.0, dual_ball_net(3, 2.0, n_pts=300))
    # Exact d_opt for symmetric unit-sphere impulse (0, U, 0) is 1/2!
    report["l2_3_fibonacci_60_n2"] = {
        "d_opt_exact": 0.5,
        "weak_osc": round(osc_fib, 6),
        "ratio": round(0.5 / osc_fib, 6),
        "exact_half_pi1": 1.0,
    }
    sched_2_l23 = [
        ("n2_6br_unif", [6, 1], 1, None),
        ("n2_4x2_asym", [4, 2], 1, [np.array([0.4, 0.3, 0.2, 0.1]), np.array([0.7, 0.3])]),
    ]
    sched_3_l23 = [
        ("n3_2x2x2_unif", [2, 2, 2], 1, None),
        ("n3_3x2x1_asym", [3, 2, 1], 1, [np.array([0.5, 0.3, 0.2]), np.array([0.75, 0.25]), np.array([1.0])]),
        ("n3_cat_q02", [2, 2, 2], 1, [np.array([0.8, 0.2]), np.array([0.8, 0.2]), np.array([0.8, 0.2])]),
    ]
    report["hunt_l2_3"] = hunt_space(
        "l_2^3", 3, 2.0, 1.0, sched_2_l23, sched_3_l23,
        n_dual_lp=40, n_dual_osc=160, n_random_per_sched=8, seed=202652
    )

    # 4. Hunt l_1^d (d = 2, 3, 4) at n = 2 and n = 3 (EXACT polyhedral LP!)
    report["hunt_l1_2"] = hunt_space(
        "l_1^2", 2, 1.0, 1.0, sched_2_l22, sched_3_l22,
        n_dual_lp=4, n_dual_osc=4, n_random_per_sched=12, seed=202653
    )
    sched_2_l13 = [
        ("n2_8br_unif", [8, 1], 1, None),
        ("n2_6br_unif", [6, 1], 1, None),
        ("n2_4x2_asym", [4, 2], 1, [np.array([0.4, 0.3, 0.2, 0.1]), np.array([0.7, 0.3])]),
        ("n2_2root_4x1", [4, 1], 2, None),
    ]
    sched_3_l13 = [
        ("n3_2x2x2_unif", [2, 2, 2], 1, None),
        ("n3_4x2x1_unif", [4, 2, 1], 1, None),
        ("n3_cat_q02", [2, 2, 2], 1, [np.array([0.8, 0.2]), np.array([0.8, 0.2]), np.array([0.8, 0.2])]),
        ("n3_2root_2x2x1", [2, 2, 1], 2, None),
    ]
    report["hunt_l1_3"] = hunt_space(
        "l_1^3", 3, 1.0, pi1_table["l1_3"]["half_pi1_est"], sched_2_l13, sched_3_l13,
        n_dual_lp=8, n_dual_osc=8, n_random_per_sched=12, seed=202654
    )
    sched_2_l14 = [
        ("n2_8br_unif", [8, 1], 1, None),
        ("n2_4x2_asym", [4, 2], 1, [np.array([0.4, 0.3, 0.2, 0.1]), np.array([0.7, 0.3])]),
    ]
    sched_3_l14 = [
        ("n3_2x2x2_unif", [2, 2, 2], 1, None),
        ("n3_cat_q02", [2, 2, 2], 1, [np.array([0.8, 0.2]), np.array([0.8, 0.2]), np.array([0.8, 0.2])]),
    ]
    report["hunt_l1_4"] = hunt_space(
        "l_1^4", 4, 1.0, pi1_table["l1_4"]["half_pi1_est"], sched_2_l14, sched_3_l14,
        n_dual_lp=16, n_dual_osc=16, n_random_per_sched=10, seed=202655
    )

    # 5. Hunt l_p^2 (p = 1.5, 3.0, 4.0) at n = 2 and n = 3 vs (1/2) * pi_1(id_{l_p^2})!
    for p_val, key in ((1.5, "l1.5_2"), (3.0, "l3_2"), (4.0, "l4_2")):
        report[f"hunt_{key}"] = hunt_space(
            f"l_{p_val}^2", 2, p_val, pi1_table[key]["half_pi1_est"],
            sched_2_l22[:3], sched_3_l22[:3],
            n_dual_lp=32, n_dual_osc=180, n_random_per_sched=8, seed=202660 + int(p_val * 10)
        )

    # 6. BONUS: Check multi-asset pathwise d_{inf, 1, E} / Osc_E on l_inf^2 and l_2^2 caterpillars (n=2, 3, 4)!
    # Construct product of 2d-path (0, sigma*e_I) with alternating caterpillar of horizon n!
    pathwise_rows = []
    q_cat = 0.1
    for n_c in (2, 3, 4):
        # 2D caterpillar in l_inf^2: at t=0 -> 1 branch into 4 directions (+-e_1, +-e_2) equally,
        # then along each direction run a horizon-(n_c-1) caterpillar? Actually simpler:
        # Take n_c-step alternating caterpillar along direction sigma*e_I chosen at t=0 -> 1 (or t=0 if gen F_0)!
        # Wait: trivial F_0, step 0->1 jumps to +-e_1, +-e_2 w.p. 1/4 each (X_0=0, X_1 = q^{n-1} * sigma*e_I),
        # then for t=1..n-1, dies to 0 w.p. 1-q and survives to (-1)^{t+1} q^{n-t-1} sigma*e_I w.p. q!
        # Let's build that exact tree with VectorTree!
        nodes_by_t = [[0]]
        parent = {}
        children = {}
        probs = [np.array([1.0])]
        # t=1: 4 active nodes (indices 0..3) corresponding to +e1, -e1, +e2, -e2
        dirs = np.array([[1.0, 0.0], [-1.0, 0.0], [0.0, 1.0], [0.0, -1.0]])
        nodes_by_t.append([0, 1, 2, 3])
        children[(0, 0)] = [0, 1, 2, 3]
        for j in range(4):
            parent[(1, j)] = 0
        probs.append(np.full(4, 0.25))
        X_list = [np.zeros((1, 2)), (q_cat ** (n_c - 1)) * dirs]
        # Track which nodes at time t are alive (and their direction index) vs dead
        alive_dir = {j: j for j in range(4)}
        for t in range(1, n_c):
            nxt_nodes = []
            nxt_probs = []
            nxt_X = []
            nxt_alive = {}
            cid = 0
            for a in nodes_by_t[t]:
                if a in alive_dir:
                    d_i = alive_dir[a]
                    # Child 0: dead (prob 1-q, val 0); Child 1: alive (prob q, val (-1)^t * q^{n-1-t} * dir)
                    children[(t, a)] = [cid, cid + 1]
                    parent[(t + 1, cid)] = a
                    parent[(t + 1, cid + 1)] = a
                    nxt_nodes.extend([cid, cid + 1])
                    nxt_probs.extend([probs[t][a] * (1.0 - q_cat), probs[t][a] * q_cat])
                    nxt_X.append(np.zeros(2))
                    nxt_X.append(((-1.0) ** t) * (q_cat ** (n_c - 1 - t)) * dirs[d_i])
                    nxt_alive[cid + 1] = d_i
                    cid += 2
                else:
                    children[(t, a)] = [cid]
                    parent[(t + 1, cid)] = a
                    nxt_nodes.append(cid)
                    nxt_probs.append(probs[t][a])
                    nxt_X.append(np.zeros(2))
                    cid += 1
            nodes_by_t.append(nxt_nodes)
            probs.append(np.array(nxt_probs))
            X_list.append(np.array(nxt_X))
            alive_dir = nxt_alive

        vt = VectorTree(n_c, 2, nodes_by_t, parent, children, probs, X_list)
        U_linf = dual_ball_net(2, float("inf"))
        U_l2 = dual_ball_net(2, 2.0, n_pts=32)
        osc_inf = vt.weak_osc(float("inf"), U_linf)
        d_inf1_inf = vt.d_inf1_lp(float("inf"), U_linf)
        osc_2 = vt.weak_osc(2.0, dual_ball_net(2, 2.0, n_pts=180))
        d_inf1_2 = vt.d_inf1_lp(2.0, U_l2)
        pathwise_rows.append(
            {
                "n": n_c,
                "q": q_cat,
                "l_inf_2_d_inf1_over_Osc": round(d_inf1_inf / osc_inf, 5),
                "l_2_2_d_inf1_over_Osc": round(d_inf1_2 / osc_2, 5),
            }
        )
    report["pathwise_d_inf1_2d_caterpillar"] = pathwise_rows
    report["runtime_sec"] = round(time.perf_counter() - t0, 2)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
