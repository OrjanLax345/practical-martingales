"""Master Phase 4 reproducible experiment and verification runner (Frontiers A, B, C1, C2).

Runs all Phase 4 exact rational verifications, LP cross-checks, and adversarial
online simulations for both `notes/phase4_online_friction.md` and
`notes/phase4_lp_multidim.md`, and writes the complete verified output to
`results_phase4.json`.
"""

from __future__ import annotations

import json
from pathlib import Path
import platform
import time

import numpy as np
import scipy
import sympy

from verify_phase4 import (
    run_all_phase4_lp_multidim,
    run_all_phase4_online_friction,
)


def main() -> None:
    t0 = time.perf_counter()
    bc1_res = run_all_phase4_online_friction()
    t1 = time.perf_counter()
    ac2_res = run_all_phase4_lp_multidim()
    t2 = time.perf_counter()

    all_ok = all(v.get("verified", False) for v in bc1_res.values()) and all(
        v.get("verified", False) for v in ac2_res.values()
    )
    assert all_ok, "One or more Phase 4 verification modules did not report verified=True!"

    payload = {
        "metadata": {
            "python_version": platform.python_version(),
            "numpy_version": np.__version__,
            "scipy_version": scipy.__version__,
            "sympy_version": sympy.__version__,
            "phase4_online_friction_runtime_sec": round(t1 - t0, 3),
            "phase4_lp_multidim_runtime_sec": round(t2 - t1, 3),
            "total_runtime_sec": round(t2 - t0, 3),
            "all_verified": True,
        },
        "phase4_online_friction": bc1_res,
        "phase4_lp_multidim": ac2_res,
    }

    out_path = Path(__file__).resolve().parent / "results_phase4.json"
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote verified Phase 4 results to {out_path} in {t2 - t0:.2f}s.")
    print(f"Phase 4 Frontiers B & C1 modules verified: {len(bc1_res)}")
    print(f"Phase 4 Frontiers A & C2 modules verified: {len(ac2_res)}")


if __name__ == "__main__":
    main()
