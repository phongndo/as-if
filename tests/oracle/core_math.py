"""Compare the scalar math core with CORE-MATH on every binary32 input.

CORE-MATH is an independent, correctly rounded library. This repository does
not include it. Clone https://gitlab.inria.fr/core-math/core-math, then:

    python3 -B tests/oracle/core_math.py PATH_TO_CORE_MATH

The run compiles both libraries into separate objects and covers the 36
functions they share in round-to-nearest. NaN results only have to be quiet.
"""

import argparse
import os
import re
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
# fmt: off
NAMES = [
    "acos", "acosh", "acospi", "asin", "asinh", "asinpi", "atan", "atanh", "atanpi",
    "cbrt", "cos", "cosh", "cospi", "erf", "erfc", "exp", "exp10", "exp10m1",
    "exp2", "exp2m1", "expm1", "lgamma", "log", "log10", "log10p1", "log1p", "log2",
    "log2p1", "rsqrt", "sin", "sinh", "sinpi", "tan", "tanh", "tanpi", "tgamma",
]
# fmt: on
FLAGS = ["-O3", "-march=x86-64-v3", "-ffp-contract=off", "-fno-fast-math"]


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("checkout", type=Path)
    parser.add_argument(
        "--function", choices=[f"{n}f" for n in NAMES], help="default: all"
    )
    parser.add_argument("-j", type=int, default=os.cpu_count(), help="threads")
    args = parser.parse_args()
    source = args.checkout.resolve() / "src/binary32"
    git = ["git", "-C", str(args.checkout), "rev-parse", "HEAD"]
    print(
        "CORE-MATH",
        subprocess.run(git, check=True, capture_output=True, text=True).stdout.strip(),
    )
    names = [args.function.removesuffix("f")] if args.function else NAMES
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / "core_math_names.inc").write_text(
            "".join(f"FUNCTION({n}f)\n" for n in names)
        )
        (work / "candidate.c").write_text(
            f'#include "{HERE.parents[1]}/kernels/x86_64/math_core_cr.h"\n'
            "#define FUNCTION(name) float candidate_##name(float x) { return as_if_##name##_cr(x); }\n"
            '#include "core_math_names.inc"\n'
        )
        jobs = [work / "candidate.c", HERE / "core_math.c"]
        jobs += [source / n / f"{n}f.c" for n in names]
        objects = []
        builds = []
        for i, path in enumerate(jobs):
            objects.append(str(work / f"{i}.o"))
            cmd = [
                "clang",
                *FLAGS,
                "-w",
                f"-I{work}",
                "-c",
                str(path),
                "-o",
                objects[-1],
            ]
            builds.append(subprocess.Popen(cmd))
        codes = [build.wait() for build in builds]
        if any(codes):
            raise SystemExit("compilation failed")
        binary = str(work / "compare")
        subprocess.run(
            ["clang", *objects, "-lm", "-lpthread", "-o", binary], check=True
        )
        # A single wrong result must be caught before the real run counts.
        control = subprocess.run(
            [binary, str(args.j), "3f000001", f"{names[0]}f"],
            check=False,
            capture_output=True,
            text=True,
        )
        if control.returncode != 1 or not re.search(r"mismatches=1 ", control.stdout):
            raise SystemExit("the comparison missed a planted error")
        run = subprocess.run(
            [binary, str(args.j), "0", "all"],
            check=False,
            capture_output=True,
            text=True,
        )
        print(run.stdout + run.stderr, end="")
        if run.returncode or run.stdout.count(
            " inputs=4294967296 mismatches=0 signaling=0\n"
        ) != len(names):
            raise SystemExit("mismatch or incomplete run")
    print(f"CORE-MATH agrees on all 2^32 inputs of {len(names)} functions")


if __name__ == "__main__":
    main()
