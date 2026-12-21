"""Compile and run both plugins together on and off the SSE2 boundary."""

import struct
import subprocess
import tempfile
from pathlib import Path

from ordered_llvm import HERE, PLUGIN, require, run
from signed_llvm import PLUGIN as SIGNED

HEADERS = """
#include "ordered_sum.h"
#include "square_mean.h"

float row_sum(const float *x, unsigned n) { return as_if_ordered_sum(x, n); }
float square_sum(const float *x, size_t n) { return (float)as_if_mean_serial_sum(x, n); }
float square_mean(const float *x, unsigned n) { return as_if_square_mean(x, n); }
"""


def headers(root, expected):
    # Keep each negative control independent. An error in the first
    # header should not hide a missing check in another.
    src = root / "ordered.c"
    src.write_text(HEADERS)
    obj = root / "headers.o"
    exe = root / "headers"
    for cc in ("clang", "gcc"):
        args = [cc, "-Ikernels", "-O3", "-ffp-contract=off", "-march=x86-64"]
        run(*args, "-c", src, "-o", obj)
        run(cc, "-march=x86-64", "-O2", HERE / "excess.c", obj, "-lm", "-o", exe)
        require(run(exe) == expected, (cc, "header arithmetic"))
        for name in ("ordered_sum", "square_mean", "one_plus"):
            result = subprocess.run(
                [*args, "-mno-sse2", "-E", "-x", "c", "-"],
                input=f'#include "{name}.h"\n'.encode(),
                check=False,
                capture_output=True,
                timeout=15,
            )
            require(
                result.returncode != 0
                and b"Ordered reductions on x86 require SSE2 arithmetic"
                in result.stderr,
                (
                    cc,
                    name,
                    "unverified x87 exclusion",
                    result.returncode,
                    result.stderr[:150],
                ),
            )


def main():
    expected = struct.pack("=5I", *([0x3F800000] * 4), 0x3D000000)
    extended = struct.pack("=5I", *([0x3F800001] * 4), 0x3D000001)
    results = {}
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        headers(root, expected)
        for arch in ("-msse2", "-mno-sse2"):
            for mode in ((), (PLUGIN, SIGNED), (SIGNED, PLUGIN)):
                args = [
                    "clang",
                    "-march=x86-64",
                    arch,
                    "-O3",
                    "-fno-math-errno",
                    "-ffp-contract=off",
                    "-fno-discard-value-names",
                    "-Xclang",
                    "-llvm-verify-each",
                    *(f"-fpass-plugin={p}" for p in mode),
                ]
                counts = []
                objects = []
                for name in ("ordered_mean", "ordered_sum"):
                    c, obj = HERE / (name + ".c"), root / (name + ".o")
                    ir = run(*args, "-S", "-emit-llvm", c, "-o", "-").decode()
                    counts.append(
                        (ir.count("ordered.stripes:"), ir.count("signed.stripes:"))
                    )
                    run(*args, "-c", c, "-o", obj)
                    objects.append(obj)
                exe = root / "check"
                run(
                    "clang",
                    "-march=x86-64",
                    "-O2",
                    HERE / "excess.c",
                    *objects,
                    "-lm",
                    "-o",
                    exe,
                )
                results[arch, mode] = (counts, run(exe))
    for (arch, mode), (counts, data) in results.items():
        on = arch == "-msse2" and mode
        require(
            counts == ([(3, 0), (0, 5)] if on else [(0, 0), (0, 0)]),
            ("wrong loops", arch, mode, counts, data.hex()),
        )
        require(
            data == results[arch, ()][1], ("changed result", arch, mode, data.hex())
        )
        require(
            data == expected if arch == "-msse2" else data in (expected, extended),
            ("unexpected rounding", arch, mode, data.hex()),
        )
    print("Ordered headers verified SSE2 and rejected x87 with Clang and GCC")
    print("Ordered targets checked both plugin orders and declined x87")
    print("x87 observer", results["-mno-sse2", ()][1].hex())


if __name__ == "__main__":
    main()
