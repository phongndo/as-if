"""A real Clang observer can distinguish the two merges for a finite seed."""

import argparse
import subprocess
import tempfile
from pathlib import Path

import pin
from pin import require, run
from pin_status import probe


def observed():
    header = Path("kernels/x86_64/nv_q8_direct.h").read_text()
    initial = "\n    __m256 v = _mm256_setzero_ps();"
    final = "    *y = asif_nv_direct_finish(v);"
    require(header.count(initial) == header.count(final) == 1, "row source changed")
    # A finite float with the binary16 sNaN 0x7c01 in the high word.
    header = header.replace(initial, "\n    __m256 v = _mm256_set1_ps(0x1.02p121f);")
    header = header.replace(
        final,
        final
        + "\n    unsigned flags = _mm_getcsr(); memcpy(y+1, &flags, sizeof(flags));",
    )
    src = Path("benchmarks/nv_q8_direct.c").read_text()
    program = src.replace('#include "x86_64/nv_q8_direct.h"', header)
    require(program != src, "header substitution")
    return subprocess.check_output(
        [
            "clang",
            "-std=c11",
            "-O3",
            "-fno-fast-math",
            "-ffp-contract=off",
            "-fno-lto",
            "-march=znver5",
            "-Ikernels/x86_64",
            "-Ibenchmarks",
            "-fPIC",
            "-DROW",
            "-S",
            "-mllvm",
            "-stop-after=x86-compress-evex",
            "-xc",
            "-",
            "-o",
            "-",
        ],
        input=program,
        text=True,
    )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--native", action="store_true")
    a = p.parse_args()
    src = observed()
    old, candidate = run(src, False), run(src, True)
    require(
        old.count(pin.MERGE) == 2
        and old.count("VSTMXCSR") == 1
        and old.count(pin.ZERO) == 1,
        "expected observer and two accumulator dependencies",
    )
    require(old == candidate, "status-observed C row changed")
    print("PinMerge preserved the Clang status observer on a finite seed")
    if a.native:
        unsafe = old.replace(pin.MERGE, "VPINSRWrmi $xmm2")
        with tempfile.TemporaryDirectory(dir=pin.BUILD) as d:
            captures = [
                probe(Path(d), mir, "pin_row_status.c")
                for mir in (old, candidate, unsafe)
            ]
        require(
            captures == ["7d810000 00001f81\n"] * 2 + ["7d810000 00001f80\n"],
            ("finite seed", captures),
        )
        print("Clang row at 0x7d810000 distinguishes forced merges by MXCSR invalid")


if __name__ == "__main__":
    main()
