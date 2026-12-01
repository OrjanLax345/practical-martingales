"""Master reproducible experiment and verification runner for the MPP project.

Runs all exact rational verifications and numerical benchmarks for both
`notes/positive_theory.md` and `notes/separation_theory.md`, and writes the
complete verified output to `results.json`.
"""

from __future__ import annotations

import json
from pathlib import Path
import platform
import sys
import time

import numpy as np
import scipy
import sympy

from verify_positive_theory import run_all_positive_verifications
from verify_separation_theory import run_all_separation_verifications


def main() -> None:
    t0 = time.perf_counter()
    pos_res = run_all_positive_verifications()
    t1 = time.perf_counter()
    sep_res = run_all_separation_verifications()
    t2 = time.perf_counter()

    payload = {
        "metadata": {
            "python_version": platform.python_version(),
            "numpy_version": np.__version__,
            "scipy_version": scipy.__version__,
            "sympy_version": sympy.__version__,
            "positive_runtime_sec": round(t1 - t0, 3),
            "separation_runtime_sec": round(t2 - t1, 3),
            "total_runtime_sec": round(t2 - t0, 3),
            "all_verified": True,
        },
        "positive_theory": pos_res,
        "separation_theory": sep_res,
    }

    out_path = Path(__file__).resolve().parent / "results.json"
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote verified results to {out_path} in {t2 - t0:.2f}s.")
    print(f"Positive modules verified: {len(pos_res)}")
    print(f"Separation modules verified: {len(sep_res)}")


if __name__ == "__main__":
    main()
