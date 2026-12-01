"""Numerical discovery engine for OP3:
    Phi(n)      := sup_X d_{inf,1}(X, M_n) / Gamma(X)
    Phi_Osc(n)  := sup_X d_{inf,1}(X, M_n) / Osc(X)
    Phi_pin(n)  := sup_X d_{inf,1}(X, M_n(X_0)) / Gamma(X)

Uses exact alternating LP maximization over (X, W) on finite filtration trees:
  - Given X: solve exact LP for d_{inf,1}(X, M_n) and extract dual witness W in W_dual.
  - Given W: solve exact LP maximizing E[sum_t W_t X_t] subject to Gamma(X) <= 1
    (encoded linearly via upper/lower Snell envelopes U >= X >= L).
Also tests bounded X in [-1, 1], trivial vs non-trivial F_0, binary/ternary/asymmetric
branching, and inspects the extremal trees!
"""

from __future__ import annotations

from fractions import Fraction
import itertools
import math
from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np
from scipy.optimize import linprog


class TreeStructure:
    """Fixed finite filtration tree of horizon n (with arbitrary branching and probabilities)."""

    def __init__(
        self,
        horizon: int,
        branching_probs: Sequence[float] = (0.5, 0.5),
        root_probs: Sequence[float] = (1.0,),
    ) -> None:
        self.n = horizon
        self.branching_probs = list(branching_probs)
        self.root_probs = list(root_probs)
        b = len(self.branching_probs)
        r = len(self.root_probs)

        # Nodes indexed by (t, tuple_path)
        self.nodes_by_t: List[List[Tuple[int, ...]]] = []
        self.node_prob: Dict[Tuple[int, Tuple[int, ...]], float] = {}
        self.node_idx: Dict[Tuple[int, Tuple[int, ...]], int] = {}
        self.all_nodes: List[Tuple[int, Tuple[int, ...]]] = []

        # t = 0
        nodes_0 = [(i,) for i in range(r)]
        self.nodes_by_t.append(nodes_0)
        for i, path in enumerate(nodes_0):
            key = (0, path)
            self.node_idx[key] = len(self.all_nodes)
            self.all_nodes.append(key)
            self.node_prob[key] = self.root_probs[i]

        # t = 1..n
        for t in range(1, horizon + 1):
            prev = self.nodes_by_t[t - 1]
            cur = []
            for p_path in prev:
                p_parent = self.node_prob[(t - 1, p_path)]
                for c_idx, cp in enumerate(self.branching_probs):
                    c_path = p_path + (c_idx,)
                    cur.append(c_path)
                    key = (t, c_path)
                    self.node_idx[key] = len(self.all_nodes)
                    self.all_nodes.append(key)
                    self.node_prob[key] = p_parent * cp
            self.nodes_by_t.append(cur)

        self.num_nodes = len(self.all_nodes)
        self.leaves = self.nodes_by_t[horizon]
        self.num_leaves = len(self.leaves)
        self.leaf_probs = np.array(
            [self.node_prob[(horizon, lf)] for lf in self.leaves], dtype=float
        )

        # Precompute conditional expectation matrix E_mat[node_pos, leaf_j]
        # such that M(node) = E_mat[node_pos] @ m_leaf
        self.E_mat = np.zeros((self.num_nodes, self.num_leaves), dtype=float)
        leaf_to_j = {lf: j for j, lf in enumerate(self.leaves)}
        self.leaf_ancestors: List[List[int]] = []
        for j, lf in enumerate(self.leaves):
            ancs = []
            for t in range(horizon + 1):
                pos = self.node_idx[(t, lf[: t + 1])]
                ancs.append(pos)
                self.E_mat[pos, j] = self.leaf_probs[j] / self.node_prob[(t, lf[: t + 1])]
            self.leaf_ancestors.append(ancs)

        # Precompute child conditional probabilities for Snell constraints
        self.children_info: List[Tuple[int, List[Tuple[int, float]]]] = []
        for t in range(horizon):
            for path in self.nodes_by_t[t]:
                p_pos = self.node_idx[(t, path)]
                ch = []
                for c_idx, cp in enumerate(self.branching_probs):
                    c_pos = self.node_idx[(t + 1, path + (c_idx,))]
                    ch.append((c_pos, cp))
                self.children_info.append((p_pos, ch))

        self.root_positions = [self.node_idx[(0, p)] for p in nodes_0]

    def solve_d_inf_and_dual_W(
        self, X: np.ndarray, fix_m0: bool = False
    ) -> Tuple[float, np.ndarray]:
        """Given X (length num_nodes), solve primal LP for d_{inf,1}(X, M_n)
        and extract exact dual witness w_node (length num_nodes) such that
        w_node @ X == d_{inf,1}(X, M_n) and w_node @ M == 0 for all M in M_n!
        """
        num_leaves = self.num_leaves
        n = self.n
        # Variables: [m_leaf (num_leaves), u_leaf (num_leaves)]
        n_vars = 2 * num_leaves
        c = np.zeros(n_vars)
        c[num_leaves:] = self.leaf_probs

        # Constraints: for each leaf j and t=0..n (anc = leaf_ancestors[j][t]):
        #   E_mat[anc] @ m - u_j <=  X[anc]   (row 2*(j*(n+1)+t))
        #  -E_mat[anc] @ m - u_j <= -X[anc]   (row 2*(j*(n+1)+t)+1)
        num_ub = 2 * num_leaves * (n + 1)
        A_ub = np.zeros((num_ub, n_vars), dtype=float)
        b_ub = np.zeros(num_ub, dtype=float)
        row_anc = np.empty(num_ub, dtype=np.int32)
        row_sign = np.empty(num_ub, dtype=float)

        idx = 0
        for j in range(num_leaves):
            for t in range(n + 1):
                anc = self.leaf_ancestors[j][t]
                r = self.E_mat[anc]
                xv = X[anc]
                A_ub[idx, :num_leaves] = r
                A_ub[idx, num_leaves + j] = -1.0
                b_ub[idx] = xv
                row_anc[idx] = anc
                row_sign[idx] = 1.0
                idx += 1

                A_ub[idx, :num_leaves] = -r
                A_ub[idx, num_leaves + j] = -1.0
                b_ub[idx] = -xv
                row_anc[idx] = anc
                row_sign[idx] = -1.0
                idx += 1

        A_eq = None
        b_eq = None
        if fix_m0:
            r_cnt = len(self.root_positions)
            A_eq = np.zeros((r_cnt, n_vars), dtype=float)
            b_eq = np.zeros(r_cnt, dtype=float)
            for k, rpos in enumerate(self.root_positions):
                A_eq[k, :num_leaves] = self.E_mat[rpos]
                b_eq[k] = X[rpos]

        bounds = [(None, None)] * num_leaves + [(0.0, None)] * num_leaves
        res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
        assert res.success, f"d_inf LP failed: {res.message}"

        # Dual objective is b_ub @ y_ub + (b_eq @ y_eq) = sum_anc w_node[anc] * X[anc]
        y_ub = np.asarray(res.ineqlin.marginals, dtype=float)
        w_node = np.zeros(self.num_nodes, dtype=float)
        np.add.at(w_node, row_anc, row_sign * y_ub)
        if fix_m0 and A_eq is not None:
            y_eq = np.asarray(res.eqlin.marginals, dtype=float)
            for k, rpos in enumerate(self.root_positions):
                w_node[rpos] += y_eq[k]

        dist = float(res.fun)
        dual_check = float(w_node @ X)
        assert abs(dist - dual_check) < 1e-7, f"Duality mismatch: {dist} vs {dual_check}"
        return dist, w_node

    def snell_gaps(self, X: np.ndarray) -> Tuple[float, float, float]:
        """Exact (sup_gap, inf_gap, max_abs_gap) on the tree."""
        U = X.copy()
        L = X.copy()
        for t in range(self.n - 1, -1, -1):
            for path in self.nodes_by_t[t]:
                p_pos = self.node_idx[(t, path)]
                cont_u = 0.0
                cont_l = 0.0
                for c_idx, cp in enumerate(self.branching_probs):
                    c_pos = self.node_idx[(t + 1, path + (c_idx,))]
                    cont_u += cp * U[c_pos]
                    cont_l += cp * L[c_pos]
                if cont_u > U[p_pos]:
                    U[p_pos] = cont_u
                if cont_l < L[p_pos]:
                    L[p_pos] = cont_l
        e_x0 = sum(self.root_probs[k] * X[pos] for k, pos in enumerate(self.root_positions))
        e_u0 = sum(self.root_probs[k] * U[pos] for k, pos in enumerate(self.root_positions))
        e_l0 = sum(self.root_probs[k] * L[pos] for k, pos in enumerate(self.root_positions))
        sup_gap = e_u0 - e_x0
        inf_gap = e_x0 - e_l0
        return sup_gap, inf_gap, max(sup_gap, inf_gap)

    def maximize_X_for_W(
        self,
        w_node: np.ndarray,
        norm_mode: str = "gamma",
        unit_bounded: bool = False,
    ) -> Tuple[float, np.ndarray]:
        """Maximize w_node @ X subject to:
        - norm_mode == 'gamma': Gamma(X) <= 1 (i.e. E[U_0 - X_0] <= 1 and E[X_0 - L_0] <= 1),
        - norm_mode == 'osc':   Osc(X) <= 1   (i.e. E[U_0 - L_0] <= 1),
        with X_0 fixed to 0 (valid WLOG when unconstrained; when unit_bounded=True, X in [-1, 1]).
        """
        N = self.num_nodes
        # Variables: [X (N), U (N), L (N)]
        n_vars = 3 * N
        c = np.zeros(n_vars)
        c[:N] = -w_node  # maximize w_node @ X

        A_ub = []
        b_ub = []

        # U >= X  =>  X - U <= 0
        # L <= X  =>  L - X <= 0
        for pos in range(N):
            row1 = np.zeros(n_vars)
            row1[pos] = 1.0
            row1[N + pos] = -1.0
            A_ub.append(row1)
            b_ub.append(0.0)

            row2 = np.zeros(n_vars)
            row2[pos] = -1.0
            row2[2 * N + pos] = 1.0
            A_ub.append(row2)
            b_ub.append(0.0)

        # Supermartingale U: sum_c cp * U_c - U_p <= 0
        # Submartingale L:   L_p - sum_c cp * L_c <= 0
        for p_pos, ch in self.children_info:
            row_u = np.zeros(n_vars)
            row_u[N + p_pos] = -1.0
            row_l = np.zeros(n_vars)
            row_l[2 * N + p_pos] = 1.0
            for c_pos, cp in ch:
                row_u[N + c_pos] = cp
                row_l[2 * N + c_pos] = -cp
            A_ub.append(row_u)
            b_ub.append(0.0)
            A_ub.append(row_l)
            b_ub.append(0.0)

        if norm_mode == "gamma":
            # E[U_0 - X_0] <= 1 and E[X_0 - L_0] <= 1
            r_up = np.zeros(n_vars)
            r_lo = np.zeros(n_vars)
            for k, rpos in enumerate(self.root_positions):
                rp = self.root_probs[k]
                r_up[N + rpos] = rp
                r_up[rpos] = -rp
                r_lo[rpos] = rp
                r_lo[2 * N + rpos] = -rp
            A_ub.append(r_up)
            b_ub.append(1.0)
            A_ub.append(r_lo)
            b_ub.append(1.0)
        elif norm_mode == "osc":
            # E[U_0 - L_0] <= 1
            r_osc = np.zeros(n_vars)
            for k, rpos in enumerate(self.root_positions):
                rp = self.root_probs[k]
                r_osc[N + rpos] = rp
                r_osc[2 * N + rpos] = -rp
            A_ub.append(r_osc)
            b_ub.append(1.0)
        else:
            raise ValueError(norm_mode)

        # To prevent unbounded martingale shifts in X (since w_node perp M_n),
        # restrict X to be purely predictable: X_0 = 0 on roots, and X_c identical across siblings!
        # Wait: when unit_bounded=True we do NOT restrict X to be predictable (just X in [-1, 1]);
        # when unit_bounded=False, restricting X to predictable (A_0=0, A_{t+1} in F_t) is 100% WLOG!
        A_eq = []
        b_eq = []
        if not unit_bounded:
            # Fix X_0 = 0 on all roots
            for rpos in self.root_positions:
                row = np.zeros(n_vars)
                row[rpos] = 1.0
                A_eq.append(row)
                b_eq.append(0.0)
            # Fix X(child_k) = X(child_0) for every parent (predictable A_{t+1} in F_t!)
            # Wait: let's double check! For a general process X = M + A, M_t is martingale,
            # A_0 = 0, A_{t+1} in F_t -> A is constant across children of the SAME parent!
            for p_pos, ch in self.children_info:
                c0 = ch[0][0]
                for c_pos, _ in ch[1:]:
                    row = np.zeros(n_vars)
                    row[c_pos] = 1.0
                    row[c0] = -1.0
                    A_eq.append(row)
                    b_eq.append(0.0)
            # Also add huge box [-1e4, 1e4] for numerical hygiene (never binding)
            bounds = [(-1e4, 1e4)] * n_vars
        else:
            bounds = [(-1.0, 1.0)] * N + [(-1.0, 1.0)] * N + [(-1.0, 1.0)] * N

        res = linprog(
            c,
            A_ub=np.array(A_ub, dtype=float),
            b_ub=np.array(b_ub, dtype=float),
            A_eq=np.array(A_eq, dtype=float) if A_eq else None,
            b_eq=np.array(b_eq, dtype=float) if b_eq else None,
            bounds=bounds,
            method="highs",
        )
        assert res.success, f"max_X LP failed: {res.message}"
        X_opt = res.x[:N]
        return float(-res.fun), X_opt


def search_tree(
    tree: TreeStructure,
    norm_mode: str = "gamma",
    fix_m0: bool = False,
    unit_bounded: bool = False,
    restarts: int = 30,
    seed: int = 42,
) -> Dict[str, Any]:
    rng = np.random.default_rng(seed)
    best_ratio = -1.0
    best_X = None

    for r in range(restarts):
        # Random initialization (mix of Gaussian, Rademacher, alternating, heavy-tailed)
        if r == 0:
            X = np.array([(-1.0) ** t for (t, _) in tree.all_nodes])
        elif r == 1:
            X = np.array([float(t) * (1.0 if p[-1] == 0 else -1.0) for (t, p) in tree.all_nodes])
        else:
            X = rng.normal(size=tree.num_nodes)
        if unit_bounded:
            X = np.clip(X, -1.0, 1.0)

        prev_val = -1.0
        for _ in range(25):
            dist, w_node = tree.solve_d_inf_and_dual_W(X, fix_m0=fix_m0)
            if np.linalg.norm(w_node) < 1e-12:
                break
            val, X_new = tree.maximize_X_for_W(
                w_node, norm_mode=norm_mode, unit_bounded=unit_bounded
            )
            X = X_new
            if val - prev_val < 1e-9:
                break
            prev_val = val

        # Final exact evaluation of ratio
        dist, _ = tree.solve_d_inf_and_dual_W(X, fix_m0=fix_m0)
        sup_g, inf_g, gamma = tree.snell_gaps(X)
        denom = gamma if norm_mode == "gamma" else (sup_g + inf_g)
        if denom > 1e-9:
            ratio = dist / denom
            if ratio > best_ratio:
                best_ratio = ratio
                best_X = X.copy()

    return {
        "n": tree.n,
        "branching": tree.branching_probs,
        "roots": tree.root_probs,
        "norm_mode": norm_mode,
        "fix_m0": fix_m0,
        "unit_bounded": unit_bounded,
        "best_ratio": round(best_ratio, 6),
        "best_X": best_X,
    }


def main() -> None:
    print("=== OP3 Discovery: Binary tree (0.5, 0.5), trivial F_0 ===")
    print(f"{'n':>2} | {'Phi(n) [Gamma]':>15} | {'Phi_Osc(n)':>12} | {'Phi_pin(n)':>12} | {'1+H_{n-1}':>10} | {'(n+1)/2':>10}")
    for n in range(1, 7):
        restarts = 40 if n <= 4 else (20 if n == 5 else 10)
        tree = TreeStructure(n, branching_probs=(0.5, 0.5), root_probs=(1.0,))
        r_gam = search_tree(tree, norm_mode="gamma", fix_m0=False, restarts=restarts, seed=100 + n)
        r_osc = search_tree(tree, norm_mode="osc", fix_m0=False, restarts=restarts, seed=200 + n)
        r_pin = search_tree(tree, norm_mode="gamma", fix_m0=True, restarts=restarts, seed=300 + n)
        harm = sum(1.0 / k for k in range(1, n + 1))
        print(
            f"{n:>2} | {r_gam['best_ratio']:>15.6f} | {r_osc['best_ratio']:>12.6f} | "
            f"{r_pin['best_ratio']:>12.6f} | {harm:>10.6f} | {(n+1)/2:>10.6f}"
        )

    print("\n=== Testing NON-UNIFORM branching & Ternary & Non-trivial F_0 at n=2, 3, 4 ===")
    for n in (2, 3, 4):
        configs = [
            ("binary(0.5,0.5)", (0.5, 0.5), (1.0,)),
            ("asym(0.2,0.8)", (0.2, 0.8), (1.0,)),
            ("asym(0.05,0.95)", (0.05, 0.95), (1.0,)),
            ("asym(0.01,0.99)", (0.01, 0.99), (1.0,)),
            ("ternary(1/3)", (1/3, 1/3, 1/3), (1.0,)),
            ("binary+F0(0.5,0.5)", (0.5, 0.5), (0.5, 0.5)),
        ]
        for label, br, rp in configs:
            if n == 4 and len(br) == 3:
                continue
            tree = TreeStructure(n, branching_probs=br, root_probs=rp)
            r_gam = search_tree(tree, norm_mode="gamma", fix_m0=False, restarts=25, seed=500 + n)
            r_osc = search_tree(tree, norm_mode="osc", fix_m0=False, restarts=25, seed=600 + n)
            print(f"n={n} {label:20s}: Phi(Gamma)={r_gam['best_ratio']:.6f}, Phi(Osc)={r_osc['best_ratio']:.6f}")


if __name__ == "__main__":
    main()
