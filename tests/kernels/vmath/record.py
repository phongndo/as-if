"""Verify the all-word vector sweep or renew it from a clean private build.

    python3 -B tests/kernels/vmath/record.py --sweep 32

A standalone log cannot identify the source or flags of the binaries that ran.
All result words must agree, including the signs and payloads of quiet NaNs.
"""

import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from tests.oracle.sweep_record import Driver, Sweep

HERE = Path("tests/kernels/vmath")
KERNELS = Path("kernels/x86_64")
ISAS = {"avx2": ("x86-64-v3", 8), "avx512": ("x86-64-v4", 16)}
NAMES = tuple(
    re.findall(r"^  X\((\w+),", (HERE / "functions.h").read_text(), re.MULTILINE)
)
if NAMES != ("tanhf", "softplusf", "cbrtf", "erff", "geluf"):
    raise ValueError("unexpected vector function list")


def driver(isa):
    arch, lanes = ISAS[isa]
    # Match build/vmath/check-% in tests/kernels/vmath/targets.mk.
    build = [
        "clang", "-std=c11", "-O2", "-ffp-contract=off", "-fno-fast-math", "-Wall",
        "-Wextra", "-Werror", f"-march={arch}", "-pthread", f"{HERE}/check.c",
        "candidate.o", "-lm", "-o", f"check-{isa}",
    ]  # fmt: skip
    return Driver(isa, lanes, build, [f"./check-{isa}", "all"])


SWEEP = Sweep(
    label="AVX2 and AVX-512",
    archive=Path("tests/oracle/evidence/vmath-full.json"),
    sources=(
        *(KERNELS / f"vmath_{i}.{end}" for i in ISAS for end in ("h", "inc")),
        HERE / "check.c",
        HERE / "functions.h",
        HERE / "kernels.h",
        HERE / "record.py",
    ),
    names=NAMES,
    drivers=tuple(map(driver, ISAS)),
)

if __name__ == "__main__":
    count = SWEEP.main(__doc__)
    print(f"all 2^32 words checked for {count} kernels at the current sources")
