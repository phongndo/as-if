"""Run the tests in this directory against MPFR, and show that they can fail.

  python3 -B tests/kernels/math64/run.py [--scale N] [NAME...]     compare with MPFR
  python3 -B tests/kernels/math64/run.py --defects [NAME...]       plant defects

Each NAME.c is one program, for the header kernels/math64/NAME.h. Its first lines may hold defects:

  // defect: OLD => NEW
  // defect other.h: OLD => NEW

OLD must occur in the header exactly once. With NEW in its place, the program must report a wrong
result. A defect that survives, or that does not compile, is an error.
"""

import argparse
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
FLAGS = ["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-Wno-unused-function",
         "-Wno-unused-const-variable", "-ffp-contract=off", "-fno-fast-math"]  # fmt: skip


def mpfr():
    run = subprocess.run(
        ["pkg-config", "--cflags", "--libs", "mpfr"], capture_output=True, text=True, check=False
    )
    return run.stdout.split() if run.returncode == 0 else ["-lmpfr", "-lgmp"]


def build(name, tree, exe):
    fma = ["-mfma"] if platform.machine() == "x86_64" else []
    source = HERE / f"{name}.c"
    command = ["clang", *FLAGS, *fma, f"-I{tree}", source, *mpfr(), "-lm", "-o", exe]
    return subprocess.run(command, capture_output=True, text=True, check=False)


def defects(name):
    found = []
    for line in (HERE / f"{name}.c").read_text().splitlines():
        m = re.fullmatch(r"// defect(?: ([\w.]+))?: (.*?) => (.*)", line)
        if m:
            found.append((m[1] or f"{name}.h", m[2], m[3]))
    return found


def check(name, scale):
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / name
        made = build(name, ROOT, exe)
        if made.returncode:
            return 1, f"{name}: does not compile\n{made.stderr[-3000:]}"
        run = subprocess.run([exe, *([str(scale)] if scale else [])], capture_output=True, text=True,
                             check=False)  # fmt: skip
        return run.returncode, (run.stdout + run.stderr).strip()


def plant(name, header, old, new):
    text = (ROOT / "kernels/math64" / header).read_text()
    if text.count(old) != 1:
        return 1, f"{name}: {header} has {text.count(old)} copies of {old!r}"
    with tempfile.TemporaryDirectory() as tmp:
        tree = Path(tmp)
        shutil.copytree(ROOT / "kernels/math64", tree / "kernels/math64")
        shutil.copytree(HERE, tree / "tests/kernels/math64")
        (tree / "kernels/math64" / header).write_text(text.replace(old, new))
        exe = tree / name
        made = build(name, tree, exe)
        if made.returncode:
            return 1, f"{name}: the defect {new!r} does not compile\n{made.stderr[-1500:]}"
        try:
            run = subprocess.run([exe], capture_output=True, text=True, check=False, timeout=600)
        except subprocess.TimeoutExpired:
            return 1, f"{name}: the defect {new!r} runs too long"
        if run.returncode == 0:
            return 1, f"{name}: the defect {old!r} => {new!r} survives"
        if run.returncode != 1 or "differ" not in run.stdout:
            return 1, f"{name}: the defect {new!r} stops the program: {run.returncode}"
        return 0, f"{name}: found {old!r} => {new!r}"


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--defects", action="store_true")
    parser.add_argument("--scale", type=int, help="random inputs for each program")
    parser.add_argument("--jobs", type=int, default=min(4, os.cpu_count() or 1))
    parser.add_argument("names", nargs="*")
    args = parser.parse_args()
    names = args.names or sorted(p.stem for p in HERE.glob("*.c"))
    if not names:
        sys.exit("no tests")
    with ThreadPoolExecutor(args.jobs) as pool:
        if args.defects:
            todo = [(n, *d) for n in names for d in defects(n)]
            missing = {*names} - {n for n, *_ in todo}
            if missing:
                sys.exit(f"no planted defects in {sorted(missing)}")
            results = list(pool.map(lambda t: plant(*t), todo))
        else:
            results = list(pool.map(lambda n: check(n, args.scale), names))
    for code, text in results:
        print(text)
    bad = sum(code != 0 for code, _ in results)
    if bad:
        sys.exit(f"{bad} of {len(results)} failed")


if __name__ == "__main__":
    main()
