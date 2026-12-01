"""Deep search for OP3: can ANY tree beat the caterpillar (2/3)n / (1/3)n asymptotics,
and what is the exact global maximum of Phi(n) for n = 1, 2, 3, 4?
"""

from __future__ import annotations

from fractions import Fraction
import numpy as np

from op3_discovery import TreeStructure, search_tree


def run_deep_search() -> None:
    print("=== 1. Unit-bounded [-1,1] vs Unbounded on binary (0.5, 0.5) ===")
    for n in range(1, 6):
        tree = TreeStructure(n, branching_probs=(0.5, 0.5), root_probs=(1.0,))
        r_unb = search_tree(tree, norm_mode="gamma", unit_bounded=False, restarts=25, seed=10 + n)
        r_bnd = search_tree(tree, norm_mode="gamma", unit_bounded=True, restarts=25, seed=10 + n)
        print(f"n={n}: unbounded={r_unb['best_ratio']:.6f}, unit_bounded={r_bnd['best_ratio']:.6f}")

    print("\n=== 2. Non-trivial F_0 (0.5, 0.5) with asym branching (0.05, 0.95) ===")
    for n in range(1, 5):
        tree = TreeStructure(n, branching_probs=(0.05, 0.95), root_probs=(0.5, 0.5))
        r_gam = search_tree(tree, norm_mode="gamma", restarts=30, seed=20 + n)
        r_osc = search_tree(tree, norm_mode="osc", restarts=30, seed=30 + n)
        caterpillar_osc_lim = n / 3.0 + 1.0 / 9.0 + ((-1) ** (n - 1)) / (9.0 * (2 ** n))
        print(
            f"n={n}: Phi(Gamma)={r_gam['best_ratio']:.6f} (2*cat={2*caterpillar_osc_lim:.6f}), "
            f"Phi(Osc)={r_osc['best_ratio']:.6f} (cat={caterpillar_osc_lim:.6f})"
        )

    print("\n=== 3. Richer branching (ternary / 4-ary / extreme asym) at n=2, 3 ===")
    configs = [
        ("binary(0.01,0.99)", (0.01, 0.99), (1.0,)),
        ("ternary(0.05,0.05,0.90)", (0.05, 0.05, 0.90), (1.0,)),
        ("ternary(0.02,0.18,0.80)", (0.02, 0.18, 0.80), (1.0,)),
        ("4ary(0.02,0.02,0.02,0.94)", (0.02, 0.02, 0.02, 0.94), (1.0,)),
        ("4ary_unif(0.25^4)", (0.25, 0.25, 0.25, 0.25), (1.0,)),
        ("ternary+F0(0.5,0.5)", (0.05, 0.05, 0.90), (0.5, 0.5)),
    ]
    for n in (2, 3):
        caterpillar_osc_lim = n / 3.0 + 1.0 / 9.0 + ((-1) ** (n - 1)) / (9.0 * (2 ** n))
        caterpillar_gam_triv = (2 * n) / 3.0 - 5.0 / 18.0 + ((-1) ** (n - 1)) / (9.0 * (2 ** (n - 1)))
        print(f"--- n={n} (caterpillar limits: triv_Gamma={caterpillar_gam_triv:.6f}, gen_Gamma={2*caterpillar_osc_lim:.6f}, Osc={caterpillar_osc_lim:.6f}) ---")
        for label, br, rp in configs:
            if n == 3 and len(br) == 4:
                continue
            tree = TreeStructure(n, branching_probs=br, root_probs=rp)
            r_gam = search_tree(tree, norm_mode="gamma", restarts=35, seed=100 + n)
            r_osc = search_tree(tree, norm_mode="osc", restarts=35, seed=200 + n)
            print(f"  {label:28s}: Phi(Gamma)={r_gam['best_ratio']:.6f}, Phi(Osc)={r_osc['best_ratio']:.6f}")


if __name__ == "__main__":
    run_deep_search()
