"""Compare the functions of kernels/math64 with CORE-MATH on pseudorandom and hard inputs.

CORE-MATH is an independent, correctly rounded library. This repository does
not include it. Clone https://gitlab.inria.fr/core-math/core-math, then:

    python3 -B tests/oracle/core_math64.py PATH_TO_CORE_MATH [--inputs N] [NAME...]

Both have to give the same word, and NaN results only have to be quiet. The hard
inputs are the files NAME.wc of CORE-MATH, where a result is very close to a
midpoint. This is a sample: no run can cover 2^64 inputs. CORE-MATH has no fma
and no fmod, for neither format.
"""

import argparse
import os
import re
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
UNARY64 = [
    *[
        "cbrt",
        "rsqrt",
        "exp2",
        "exp",
        "exp10",
        "expm1",
        "log2",
        "log",
        "log10",
        "log1p",
    ],
    *[
        "sinpi",
        "cospi",
        "tanpi",
        "sin",
        "cos",
        "tan",
        "asinpi",
        "acospi",
        "atanpi",
        "asin",
        "acos",
    ],
    *["atan", "sinh", "cosh", "tanh", "asinh", "acosh", "atanh"],
]
BINARY64 = ["hypot", "atan2", "pow"]
BINARY32 = ["hypotf", "atan2f", "powf"]
FLAGS = ["-O3", "-march=native", "-ffp-contract=off", "-fno-fast-math"]
SEED = 20261223


def source(name, checkout):
    folder = checkout / ("src/binary32" if name in BINARY32 else "src/binary64")
    return folder / (name.removesuffix("f") if name in BINARY32 else name) / f"{name}.c"


def build(name, checkout, work):
    kind = (
        "BINARY32"
        if name in BINARY32
        else "BINARY64"
        if name in BINARY64
        else "UNARY64"
    )
    macros = [f"-DNAME={name}", f"-D{kind}", f'-DHEADER="kernels/math64/{name}.h"']
    ours, theirs = str(work / f"{name}-0.o"), str(work / f"{name}-1.o")
    # Nix's compiler wrapper drops -march=native without this.
    env = {k: v for k, v in os.environ.items() if k != "NIX_ENFORCE_NO_NATIVE"}
    for command in (
        [
            "-std=c11",
            "-Wall",
            *macros,
            f"-I{ROOT}",
            "-c",
            HERE / "core_math64.c",
            "-o",
            ours,
        ],
        ["-w", "-c", source(name, checkout), "-o", theirs],
        [ours, theirs, "-lm", "-lpthread", "-o", work / name],
    ):
        subprocess.run(["clang", *FLAGS, *map(str, command)], check=True, env=env)
    return work / name


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("checkout", type=Path)
    parser.add_argument("names", nargs="*", help="default: all that exist")
    parser.add_argument("--inputs", type=int, default=100_000_000)
    parser.add_argument("--seed", type=int, default=SEED)
    parser.add_argument("-j", type=int, default=os.cpu_count(), help="threads")
    args = parser.parse_args()
    known = [
        n
        for n in UNARY64 + BINARY64 + BINARY32
        if (ROOT / f"kernels/math64/{n}.h").exists()
    ]
    names = args.names or known
    if set(names) - set(known):
        raise SystemExit(f"unknown: {' '.join(sorted(set(names) - set(known)))}")
    git = ["git", "-C", str(args.checkout), "rev-parse", "HEAD"]
    head = subprocess.run(
        git, check=True, capture_output=True, text=True
    ).stdout.strip()
    print("CORE-MATH", head, flush=True)
    failed = []
    with tempfile.TemporaryDirectory() as tmp:
        for name in names:
            exe = build(name, args.checkout.resolve(), Path(tmp))

            def run(inputs, planted, hard, exe=exe):
                command = [
                    exe,
                    str(args.j),
                    str(inputs),
                    str(args.seed),
                    str(planted),
                    hard,
                ]
                return subprocess.run(
                    command, capture_output=True, text=True, check=False
                )

            # One wrong bit must be caught before the real run counts.
            control = run(1000, 500, "")
            if control.returncode != 1 or "mismatches=1\n" not in control.stdout:
                raise SystemExit(
                    f"{name}: the comparison missed a planted error\n{control.stdout}"
                )
            done = run(
                args.inputs, args.inputs, source(name, args.checkout).with_suffix(".wc")
            )
            print(f"{name} {done.stdout.strip()}", flush=True)
            if done.returncode or not re.search(
                rf"inputs={args.inputs} listed=[1-9]\d* mismatches=0$",
                done.stdout.strip(),
            ):
                failed.append(name)
    if failed:
        raise SystemExit(f"different or incomplete: {' '.join(failed)}")


if __name__ == "__main__":
    main()
