"""Verify the AVX-512 sweep or renew it from a clean private build.

    python3 -B tests/oracle/vector_record.py --sweep 32

A standalone log cannot identify the source or flags of the binaries that ran.
The scalar and vector words must agree except for signs and payloads of quiet NaNs.
"""

import re
from pathlib import Path

from sweep_record import ORACLE, ORACLE_FLAGS, Driver, Sweep

NAMES = tuple(
    re.findall(
        r"^FUNCTION\((\w+)\)$", (ORACLE / "functions.inc").read_text(), re.MULTILINE
    )
)
if len(NAMES) != 100 or len(set(NAMES)) != 100:
    raise ValueError("expected 100 distinct binary32 functions")

# Match build/oracle-vector-sweep in tests/oracle/targets.mk.
BUILD = [
    *ORACLE_FLAGS, "-march=x86-64-v4", "-pthread", str(ORACLE / "vector_sweep.c"),
    "candidate.o", "-lm", "-o", "vector-sweep",
]  # fmt: skip
SWEEP = Sweep(
    label="AVX-512",
    archive=ORACLE / "evidence/avx512-full.json",
    sources=(
        Path("kernels/x86_64/math_core_avx512.h"),
        ORACLE / "vector_sweep.c",
        ORACLE / "vector_record.py",
    ),
    names=NAMES,
    drivers=(Driver("avx512", 16, BUILD, ["./vector-sweep"]),),
)

if __name__ == "__main__":
    count = SWEEP.main(__doc__)
    print(f"AVX-512 sweep covers {count} functions at the current sources")
