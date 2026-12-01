"""Master Phase 3 reproducible experiment and verification runner (OP1', OP2', OP3', OP4').

Runs all Phase 3 exact rational verifications, LP cross-checks, and numerical
benchmarks for both `notes/phase3_positive.md` and `notes/phase3_op1prime.md`,
and writes the complete verified output to `results_phase3.json`.
"""

from __future__ import annotations

import json
from pathlib import Path
import platform
import time

import numpy as np
import scipy
import sympy

from verify_phase3 import run_all_phase3_op1prime, run_all_phase3_positive


def main() -> None:
    t0 = time.perf_counter()
    pos_res = run_all_phase3_positive()
    t1 = time.perf_counter()
    op1_res = run_all_phase3_op1prime()
    t2 = time.perf_counter()

    all_ok = all(v.get("verified", False) for v in pos_res.values()) and all(
        v.get("verified", False) for v in op1_res.values()
    )
    assert all_ok, "One or more Phase 3 verification modules did not report verified=True!"

    payload = {
        "metadata": {
            "python_version": platform.python_version(),
            "numpy_version": np.__version__,
            "scipy_version": scipy.__version__,
            "sympy_version": sympy.__version__,
            "phase3_positive_runtime_sec": round(t1 - t0, 3),
            "phase3_op1prime_runtime_sec": round(t2 - t1, 3),
            "total_runtime_sec": round(t2 - t0, 3),
            "all_verified": True,
        },
        "phase3_positive": pos_res,
        "phase3_op1prime": op1_res,
    }

    out_path = Path(__file__).resolve().parent / "results_phase3.json"
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote verified Phase 3 results to {out_path} in {t2 - t0:.2f}s.")
    print(f"Phase 3 positive modules verified: {len(pos_res)}")
    print(f"Phase 3 OP1'/burn-in modules verified: {len(op1_res)}")


if __name__ == "__main__":
    main()
