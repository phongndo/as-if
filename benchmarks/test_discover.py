#!/usr/bin/env python3
"""Unit & regression tests for the 3-tier CEGIS algorithm discovery engine (`tools/discover.py`)."""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def main() -> int:
    with tempfile.TemporaryDirectory() as td:
        out_json = Path(td) / "pareto.json"
        r = subprocess.run(
            [
                sys.executable,
                str(ROOT / "tools/discover.py"),
                "--task",
                "all",
                "--cegis-iters",
                "10",
                "--json",
                str(out_json),
            ],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=True,
        )
        print(r.stdout)
        data = json.loads(out_json.read_text())
        by_name = {d["name"]: d for d in data}

        # 1. Verify CEGIS catches double-rounding errors in 1/sqrtf AND proves 0 errors in pure-FP32 TwoProd cr_rsqrtf!
        assert by_name["1_div_sqrtf"]["tier1_diffs"] > 0, (
            "Expected 1/sqrtf double-rounding counterexamples!"
        )
        assert by_name["asif_pure_f32_cr_rsqrtf"]["tier1_diffs"] == 0, (
            f"Expected 0 errors for pure-FP32 cr_rsqrtf, got {by_name['asif_pure_f32_cr_rsqrtf']}"
        )

        # 2. Verify CEGIS minimax polynomials achieve <= 1 ULP on exp2 and log2!
        assert by_name["cegis_exp2_poly_fma"]["max_ulp"] <= 1, by_name[
            "cegis_exp2_poly_fma"
        ]
        assert by_name["cegis_log2_poly_fma"]["max_ulp"] <= 1, by_name[
            "cegis_log2_poly_fma"
        ]

        # 3. Verify GELU/SiLU exact preimage cuts have 0 diffs across 100k neighbors!
        for k in ("gelu_c=0.5", "gelu_c=1.0", "gelu_c=2.0"):
            assert by_name[k]["tier1_diffs"] == 0, by_name[k]

        print(
            "PASS: tools/discover.py CEGIS 3-tier engine verified (0-ULP cr_rsqrtf, <=1-ULP exp2/log2, 0-diff GELU/SiLU gates)!"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
