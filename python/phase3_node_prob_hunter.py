"""Test whether ANY non-uniform / node-varying probability tree can beat the caterpillar
limits at n = 3 (Osc = 9/8 = 1.125, Triv = 7/4 = 1.75) and n = 4 (Osc = 23/16 = 1.4375, Triv = 19/8 = 2.375),
AND inspect the exact structure of the optimal martingale M_opt relative to (M^U, M^L, A^U, A^L)!
"""

from __future__ import annotations

from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

from op3_discovery import TreeStructure, search_tree


class GeneralProbTree:
    """Tree where EVERY internal node has its own arbitrary child probability distribution!"""

    def __init__(self, horizon: int, branching: int, node_child_probs: dict, root_probs=(1.0,)):
        self.n = horizon
        self.branching = branching
        self.branching_probs = []
        self.root_probs = list(root_probs)
        self.nodes_by_t = []
        self.node_prob = {}
        self.node_idx = {}
        self.all_nodes = []

        nodes_0 = [(i,) for i in range(len(self.root_probs))]
        self.nodes_by_t.append(nodes_0)
        for i, p in enumerate(nodes_0):
            key = (0, p)
            self.node_idx[key] = len(self.all_nodes)
            self.all_nodes.append(key)
            self.node_prob[key] = self.root_probs[i]

        self.children_info = []
        for t in range(horizon):
            cur = []
            for p_path in self.nodes_by_t[t]:
                p_pos = self.node_idx[(t, p_path)]
                p_parent = self.node_prob[(t, p_path)]
                cprobs = node_child_probs[(t, p_path)]
                ch = []
                for c_idx, cp in enumerate(cprobs):
                    c_path = p_path + (c_idx,)
                    cur.append(c_path)
                    key = (t + 1, c_path)
                    c_pos = len(self.all_nodes)
                    self.node_idx[key] = c_pos
                    self.all_nodes.append(key)
                    self.node_prob[key] = p_parent * cp
                    ch.append((c_pos, cp))
                self.children_info.append((p_pos, ch))
            self.nodes_by_t.append(cur)

        self.num_nodes = len(self.all_nodes)
        self.leaves = self.nodes_by_t[horizon]
        self.num_leaves = len(self.leaves)
        self.leaf_probs = np.array([self.node_prob[(horizon, lf)] for lf in self.leaves], dtype=float)
        self.root_positions = [self.node_idx[(0, p)] for p in nodes_0]

        self.E_mat = np.zeros((self.num_nodes, self.num_leaves), dtype=float)
        self.leaf_ancestors = []
        for j, lf in enumerate(self.leaves):
            ancs = []
            for t in range(horizon + 1):
                pos = self.node_idx[(t, lf[: t + 1])]
                ancs.append(pos)
                self.E_mat[pos, j] = self.leaf_probs[j] / self.node_prob[(t, lf[: t + 1])]
            self.leaf_ancestors.append(ancs)

    # Reuse exact LP methods from TreeStructure!
    solve_d_inf_and_dual_W = TreeStructure.solve_d_inf_and_dual_W
    maximize_X_for_W = TreeStructure.maximize_X_for_W

    def snell_gaps(self, X: np.ndarray):
        U = X.copy()
        L = X.copy()
        for p_pos, ch in reversed(self.children_info):
            cu = sum(cp * U[c_pos] for c_pos, cp in ch)
            cl = sum(cp * L[c_pos] for c_pos, cp in ch)
            if cu > U[p_pos]:
                U[p_pos] = cu
            if cl < L[p_pos]:
                L[p_pos] = cl
        e_x0 = sum(self.root_probs[k] * X[pos] for k, pos in enumerate(self.root_positions))
        e_u0 = sum(self.root_probs[k] * U[pos] for k, pos in enumerate(self.root_positions))
        e_l0 = sum(self.root_probs[k] * L[pos] for k, pos in enumerate(self.root_positions))
        return e_u0 - e_x0, e_x0 - e_l0, max(e_u0 - e_x0, e_x0 - e_l0)


def random_node_probs(horizon: int, branching: int, rng: np.random.Generator, alpha: float) -> dict:
    probs = {}
    nodes = [(0,)]
    for t in range(horizon):
        nxt = []
        for p in nodes:
            v = rng.dirichlet([alpha] * branching)
            v = np.maximum(v, 0.005)
            v /= np.sum(v)
            probs[(t, p)] = v.tolist()
            for c in range(branching):
                nxt.append(p + (c,))
        nodes = nxt
    return probs


def main() -> None:
    rng = np.random.default_rng(202633)
    for n, branching, n_trees, cat_osc, cat_triv in [
        (3, 2, 30, 9.0 / 8.0, 7.0 / 4.0),
        (3, 3, 15, 9.0 / 8.0, 7.0 / 4.0),
        (4, 2, 20, 23.0 / 16.0, 19.0 / 8.0),
    ]:
        best_osc = 0.0
        best_triv = 0.0
        for idx in range(n_trees):
            alpha = 0.15 if idx % 2 == 0 else 0.5
            np_dict = random_node_probs(n, branching, rng, alpha)
            tree = GeneralProbTree(n, branching, np_dict)
            r_o = search_tree(tree, norm_mode="osc", restarts=12, seed=100 * idx + n)
            r_g = search_tree(tree, norm_mode="gamma", restarts=12, seed=200 * idx + n)
            if r_o["best_ratio"] > best_osc:
                best_osc = r_o["best_ratio"]
            if r_g["best_ratio"] > best_triv:
                best_triv = r_g["best_ratio"]
        print(
            f"n={n}, b={branching} ({n_trees} random heterogeneous trees): "
            f"max Osc={best_osc:.6f} (cat={cat_osc:.6f}), "
            f"max Triv={best_triv:.6f} (cat={cat_triv:.6f})"
        )


if __name__ == "__main__":
    main()
