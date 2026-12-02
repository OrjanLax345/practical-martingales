"""Master Phase 5 reproducible experiment and verification runner (Peak A & Peak B).

Runs all Phase 5 exact rational verifications, LP cross-checks, and simulations
for both `notes/phase5_cftap.md` (Computational FTAP & LMSR Market Making) and
`notes/phase5_euclidean_exact.md` (Universal Banach-Space Geometry & H_5 n=3
Phase Transition), and writes the complete verified output to `results_phase5.json`.
"""

from __future__ import annotations

import json
from pathlib import Path
import platform
import time

import numpy as np
import scipy
import sympy

from verify_phase5 import run_all_phase5_banach, run_all_phase5_cftap


def main() -> None:
    t0 = time.perf_counter()
    cftap_res = run_all_phase5_cftap()
    t1 = time.perf_counter()
    banach_res = run_all_phase5_banach()
    t2 = time.perf_counter()

    all_ok = all(v.get("verified", False) for v in cftap_res.values()) and all(
        v.get("verified", False) for v in banach_res.values()
    )
    assert all_ok, "One or more Phase 5 verification modules did not report verified=True!"

    payload = {
        "metadata": {
            "python_version": platform.python_version(),
            "numpy_version": np.__version__,
            "scipy_version": scipy.__version__,
            "sympy_version": sympy.__version__,
            "phase5_cftap_runtime_sec": round(t1 - t0, 3),
            "phase5_banach_runtime_sec": round(t2 - t1, 3),
            "total_runtime_sec": round(t2 - t0, 3),
            "all_verified": True,
        },
        "phase5_cftap": cftap_res,
        "phase5_banach": banach_res,
    }

    out_path = Path(__file__).resolve().parent / "results_phase5.json"
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote verified Phase 5 results to {out_path} in {t2 - t0:.2f}s.")
    print(f"Phase 5 Peak A (CFTAP/LMSR) modules verified: {len(cftap_res)}")
    print(f"Phase 5 Peak B (Banach/H5) modules verified: {len(banach_res)}")


if __name__ == "__main__":
    main()
