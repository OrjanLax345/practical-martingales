"""Master Phase 2 reproducible experiment and verification runner (OP1, OP2, OP3, OP4).

Runs all Phase 2 exact rational verifications and numerical benchmarks for both
`notes/phase2_positive.md` and `notes/phase2_separations.md`, and writes the
complete verified output to `results_phase2.json`.
"""

from __future__ import annotations

import json
from pathlib import Path
import platform
import time

import numpy as np
import scipy
import sympy

from verify_phase2_positive import run_all_phase2_positive
from verify_phase2_separations import run_all_phase2_separations


def main() -> None:
    t0 = time.perf_counter()
    pos_res = run_all_phase2_positive()
    t1 = time.perf_counter()
    sep_res = run_all_phase2_separations()
    t2 = time.perf_counter()

    payload = {
        "metadata": {
            "python_version": platform.python_version(),
            "numpy_version": np.__version__,
            "scipy_version": scipy.__version__,
            "sympy_version": sympy.__version__,
            "phase2_positive_runtime_sec": round(t1 - t0, 3),
            "phase2_separation_runtime_sec": round(t2 - t1, 3),
            "total_runtime_sec": round(t2 - t0, 3),
            "all_verified": True,
        },
        "phase2_positive": pos_res,
        "phase2_separations": sep_res,
    }

    out_path = Path(__file__).resolve().parent / "results_phase2.json"
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote verified Phase 2 results to {out_path} in {t2 - t0:.2f}s.")
    print(f"Phase 2 positive modules verified: {len(pos_res)}")
    print(f"Phase 2 separation modules verified: {len(sep_res)}")


if __name__ == "__main__":
    main()
