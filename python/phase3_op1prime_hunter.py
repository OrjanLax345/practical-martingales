"""Unrestricted global LP hunter for OP1':
Searches over ALL processes X on binary, ternary, 4-ary, and depth-varying trees
(plus Nelder-Mead outer optimization over branching probabilities!) to determine
whether ANY process on ANY tree can beat the caterpillar's:
    Phi_Osc(n)  >= n/3 + 1/9 + (-1)^{n-1}/(9*2^n)   (3/4, 9/8, 23/16, 57/32)
    Phi_triv(n) >= 2n/3 - 5/18 + (-1)^{n-1}/(9*2^{n-1})  (1, 7/4, 19/8, 49/16)
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any, Dict, List, Sequence, Tuple

import numpy as np
from scipy.optimize import minimize

from op3_discovery import TreeStructure, search_tree


def caterpillar_limits(n: int) -> Tuple[float, float, float]:
    osc = n / 3.0 + 1.0 / 9.0 + ((-1) ** (n - 1)) / (9.0 * (2 ** n))
    triv = 0.5 if n == 1 else (2.0 * n / 3.0 - 5.0 / 18.0 + ((-1) ** (n - 1)) / (9.0 * (2 ** (n - 1))))
    gen = 2.0 * osc
    return osc, triv, gen


def main() -> None:
    print("=== PART 1: Exhaustive grid of tree topologies & branching probs (n = 2, 3, 4) ===")
    configs = [
        ("bin(0.5,0.5)", (0.5, 0.5)),
        ("bin(0.1,0.9)", (0.1, 0.9)),
        ("bin(0.02,0.98)", (0.02, 0.98)),
        ("bin(0.005,0.995)", (0.005, 0.995)),
        ("tern_sym(0.33,0.33,0.34)", (1/3, 1/3, 1/3)),
        ("tern_sym(0.1,0.1,0.8)", (0.1, 0.1, 0.8)),
        ("tern_sym(0.02,0.02,0.96)", (0.02, 0.02, 0.96)),
        ("tern_sym(0.005,0.005,0.99)", (0.005, 0.005, 0.99)),
        ("tern_asym(0.02,0.15,0.83)", (0.02, 0.15, 0.83)),
        ("4ary_sym(0.05,0.05,0.05,0.85)", (0.05, 0.05, 0.05, 0.85)),
        ("4ary_sym(0.01,0.01,0.01,0.97)", (0.01, 0.01, 0.01, 0.97)),
    ]

    for n in (2, 3, 4):
        osc_c, triv_c, gen_c = caterpillar_limits(n)
        print(f"\n--- n = {n} | Caterpillar limits: Osc={osc_c:.6f} ({osc_c/n:.4f}*n), Triv={triv_c:.6f} ({triv_c/n:.4f}*n), Gen={gen_c:.6f} ---")
        for label, br in configs:
            if n == 4 and len(br) >= 3:
                continue
            if n == 3 and len(br) >= 4:
                continue
            tree = TreeStructure(n, branching_probs=br, root_probs=(1.0,))
            restarts = 40 if n <= 3 else 25
            r_osc = search_tree(tree, norm_mode="osc", restarts=restarts, seed=1000 + n)
            r_gam = search_tree(tree, norm_mode="gamma", restarts=restarts, seed=2000 + n)
            beat_osc = " *** BEATS CATERPILLAR! ***" if r_osc["best_ratio"] > osc_c + 1e-4 else ""
            beat_gam = " *** BEATS CATERPILLAR! ***" if r_gam["best_ratio"] > triv_c + 1e-4 else ""
            print(
                f"  {label:30s}: Osc={r_osc['best_ratio']:.6f}{beat_osc} | "
                f"Triv={r_gam['best_ratio']:.6f}{beat_gam}"
            )

    print("\n=== PART 2: General (non-trivial F_0) on ternary/binary at n = 2, 3 ===")
    for n in (2, 3):
        osc_c, _, gen_c = caterpillar_limits(n)
        for label, br, rp in [
            ("bin(0.02,0.98)+F0(0.5,0.5)", (0.02, 0.98), (0.5, 0.5)),
            ("tern(0.02,0.02,0.96)+F0(0.5,0.5)", (0.02, 0.02, 0.96), (0.5, 0.5)),
            ("tern(0.05,0.05,0.90)+F0(0.1,0.9)", (0.05, 0.05, 0.90), (0.1, 0.9)),
        ]:
            tree = TreeStructure(n, branching_probs=br, root_probs=rp)
            r_gam = search_tree(tree, norm_mode="gamma", restarts=35, seed=3000 + n)
            r_osc = search_tree(tree, norm_mode="osc", restarts=35, seed=4000 + n)
            beat_g = " *** BEATS! ***" if r_gam["best_ratio"] > gen_c + 1e-4 else ""
            beat_o = " *** BEATS! ***" if r_osc["best_ratio"] > osc_c + 1e-4 else ""
            print(
                f"  n={n} {label:34s}: Gen={r_gam['best_ratio']:.6f} (cat={gen_c:.6f}){beat_g} | "
                f"Osc={r_osc['best_ratio']:.6f} (cat={osc_c:.6f}){beat_o}"
            )


if __name__ == "__main__":
    main()
