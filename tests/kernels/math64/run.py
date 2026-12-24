"""Run the tests in this directory against MPFR, and show that they can fail.

  python3 -B tests/kernels/math64/run.py [--scale N] [NAME...]     compare with MPFR
  python3 -B tests/kernels/math64/run.py --defects [NAME...]       plant defects
  python3 -B tests/kernels/math64/run.py --sanitize [NAME...]      stop at undefined behavior
  python3 -B tests/kernels/math64/run.py --sanitize --defects [NAME...]
  python3 -B tests/kernels/math64/run.py --modes [NAME...]         other rounding modes
  python3 -B tests/kernels/math64/run.py --modes --defects [NAME...]

Each NAME.c is one program, for the header kernels/math64/NAME.h. Its first lines may hold defects:

  // defect: OLD => NEW
  // defect other.h: OLD => NEW

OLD must occur in the header exactly once. With NEW in its place, the program must report a wrong
result. A defect that survives, or that does not compile, is an error.

The Lean model gives a value to operations that have none in C, so no theorem about it would notice
them. `--sanitize` runs the same tests with the sanitizers of Clang: shifts, signed overflow,
conversions, division by zero, arguments of builtins, indices and the memory of the limbs. Variables
without a value hold a pattern. A report stops the program and names the input. At the end comes the
list of the code in the headers that no test ran, about which this says nothing. The lines

  // undefined [REPORT]: OLD => NEW
  // undefined other.h [REPORT]: OLD => NEW

plant one undefined operation each, and the program, or Clang, must then print REPORT.

A caller may have changed the rounding mode, or the processor may flush subnormal numbers to zero.
The results are wrong then, but a function must not leave its tables and must return. `--modes`
builds the same programs with the sanitizers, and calls each public function for each of their
inputs in the 4 rounding modes, with and without flushing. It compares the results of the usual mode
only. A call that takes more than 10 seconds is an error. The lines

  // modes [REPORT]: OLD => NEW
  // modes other.h [REPORT]: OLD => NEW

plant an operation that is right in the usual mode, and the program must then print REPORT.
"""

import argparse
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
KERNELS = "kernels/math64"
FLAGS = ["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-Wno-unused-function",
         "-Wno-unused-const-variable", "-ffp-contract=off", "-fno-fast-math"]  # fmt: skip
# Nix passes -fno-strict-overflow, and signed overflow wraps then. -fno-wrapv makes it undefined
# again. Without it Clang leaves out the checks of signed overflow and of signed shifts.
SANITIZE = ["-fsanitize=undefined,address,float-cast-overflow,integer-divide-by-zero", "-fno-wrapv",
            "-fno-sanitize-recover=all", "-fno-omit-frame-pointer", "-g", "-DASIF_SANITIZE",
            "-Wconditional-uninitialized", "-ftrivial-auto-var-init=pattern"]  # fmt: skip
MODES = [*SANITIZE, "-DASIF_MODES"]
COVERAGE = ["-fprofile-instr-generate", "-fcoverage-mapping"]
# The headers handle a `calloc` that finds no memory. A report ends the program without a crash log.
OPTIONS = {"ASAN_OPTIONS": "allocator_may_return_null=1:abort_on_error=0",
           "UBSAN_OPTIONS": "abort_on_error=0:print_stacktrace=1"}  # fmt: skip


def mpfr():
    run = subprocess.run(
        ["pkg-config", "--cflags", "--libs", "mpfr"], capture_output=True, text=True, check=False
    )
    return run.stdout.split() if run.returncode == 0 else ["-lmpfr", "-lgmp"]


def public(name, tree=ROOT):
    """The public functions of a header: the result, the name and the arguments."""
    header = tree / KERNELS / f"{name}.h"
    text = header.read_text() if header.exists() else ""
    found = re.findall(r"^static inline (double|float) as_if_(\w+)_cr\(([^)]*)\)", text, re.MULTILINE)
    if {f for _, f, _ in found} != {*re.findall(r"\bas_if_(\w+)_cr\(", text)}:
        sys.exit(f"{name}.h: a public function that this program cannot read")
    return found


def table(name, tree):
    """The file that calls the public functions of a header for words, for `--modes`."""
    calls, rows = "", ""
    for result, f, arguments in public(name, tree):
        words = [
            f"asif_m64_u2d(w[{i}])" if a.split()[0] == "double" else f"asif_m64_u2f((uint32_t)w[{i}])"
            for i, a in enumerate(arguments.split(","))
        ]
        back = "asif_m64_d2u" if result == "double" else "asif_m64_f2u"
        calls += f"static uint64_t {f}_words(const uint64_t *w) {{\n"
        calls += f"    return {back}(as_if_{f}_cr({', '.join(words)}));\n}}\n"
        rows += f'    {{"{f}", {f}_words, 0}},\n'
    return f"""#define _DEFAULT_SOURCE
#include "tests/kernels/math64/modes.h"
#include "kernels/math64/{name}.h"
{calls}asif_function asif_functions[] = {{
{rows}}};
const size_t asif_function_count = sizeof asif_functions / sizeof *asif_functions;
"""


def build(name, tree, exe, more=()):
    fma = ["-mfma"] if platform.machine() == "x86_64" else []
    sources = [tree / "tests/kernels/math64" / f"{name}.c"]
    if more == MODES:
        sources.append(Path(f"{exe}-modes.c"))
        sources[1].write_text(table(name, tree))
    command = ["clang", *FLAGS, *more, *fma, f"-I{tree}", *sources, *mpfr(), "-lm", "-o", exe]
    return subprocess.run(command, capture_output=True, text=True, check=False)


def defects(name, word):
    """The planted changes of one kind: the header, the report, the old and the new text."""
    found = []
    for line in (HERE / f"{name}.c").read_text().splitlines():
        m = re.fullmatch(rf"// {word}(?: ([\w.]+))?(?: \[(.+?)\])?: (.*?) =>(?: (.*))?", line)
        if m:
            if (m[2] is None) != (word == "defect"):
                sys.exit(f"{name}: `undefined` and `modes` need a report, `defect` has none: {line}")
            found.append((m[1] or f"{name}.h", m[2], m[3], m[4] or ""))
        elif line.startswith(f"// {word}"):
            sys.exit(f"{name}: not a defect: {line}")
    return found


def check(name, scale, more):
    """The status and output of a test, and with `--sanitize` how often each piece of code ran."""
    ran = Counter()
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / name
        made = build(name, ROOT, exe, [*more, *COVERAGE] if more == SANITIZE else more)
        if made.returncode:
            return 1, f"{name}: does not compile\n{made.stderr[-3000:]}", ran
        env = os.environ | {"LLVM_PROFILE_FILE": f"{exe}.raw"} | (OPTIONS if more else {})
        run = subprocess.run(
            [exe, *([str(scale)] if scale else [])], capture_output=True, text=True, check=False, env=env
        )
        if more == SANITIZE and run.returncode == 0:
            ran = regions(exe)
        return run.returncode, (run.stdout + run.stderr).strip(), ran


def regions(exe):
    """How often each piece of code in the headers ran, by header, first and last place."""
    merge = ["llvm-profdata", "merge", "-sparse", f"{exe}.raw", "-o", f"{exe}.data"]
    subprocess.run(merge, check=True)
    shown = subprocess.run(
        ["llvm-cov", "export", exe, f"-instr-profile={exe}.data"], capture_output=True, check=True
    )
    ran = Counter()
    for function in json.loads(shown.stdout)["data"][0]["functions"]:
        for *place, count, file, _, kind in function["regions"]:
            path = Path(function["filenames"][file])
            if kind == 0 and path.parent == ROOT / KERNELS:
                ran[(path.name, *place)] += count
    return ran


def untested(ran):
    """The pieces of code that never ran, without those inside of others."""
    lines, last = [], None
    for name, *place in sorted(k for k, count in ran.items() if count == 0):
        first, end = (place[0], place[1]), (place[2], place[3])
        if last and last[0] == name and end <= last[1]:
            continue
        last = name, end
        text = (ROOT / KERNELS / name).read_text().splitlines()[first[0] - 1]
        text = text[first[1] - 1 : end[1] - 1 if end[0] == first[0] else None]
        lines.append(f"  {name}:{first[0]}: {text}")
    return lines


def plant(name, more, header, wanted, old, new):
    text = (ROOT / KERNELS / header).read_text()
    if text.count(old) != 1:
        return 1, f"{name}: {header} has {text.count(old)} copies of {old!r}"
    with tempfile.TemporaryDirectory() as tmp:
        tree = Path(tmp)
        shutil.copytree(ROOT / KERNELS, tree / KERNELS)
        shutil.copytree(HERE, tree / "tests/kernels/math64")
        (tree / KERNELS / header).write_text(text.replace(old, new))
        exe = tree / name
        made = build(name, tree, exe, more)
        if made.returncode:
            if more and wanted in made.stderr:
                return 0, f"{name}: Clang reports {wanted!r} for {old!r} => {new!r}"
            return 1, f"{name}: the defect {new!r} does not compile\n{made.stderr[-1500:]}"
        try:
            run = subprocess.run([exe], capture_output=True, text=True, check=False, timeout=600,
                                 env=os.environ | (OPTIONS if more else {}))  # fmt: skip
        except subprocess.TimeoutExpired:
            return 1, f"{name}: the defect {new!r} runs too long"
        if run.returncode == 0:
            return 1, f"{name}: the defect {old!r} => {new!r} survives"
        if more:
            shown = run.stdout + run.stderr
            if wanted not in shown:
                return 1, f"{name}: no report of {wanted!r} for {new!r}\n{shown[-1500:]}"
            at = re.search(r"at the input (.*)", shown)
            where = f"at {at[1]}" if at else "in the result"
            return 0, f"{name}: found {wanted!r} {where} for {old!r} => {new!r}"
        if run.returncode != 1 or "differ" not in run.stdout:
            return 1, f"{name}: the defect {new!r} stops the program: {run.returncode}"
        return 0, f"{name}: found {old!r} => {new!r}"


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--defects", action="store_true")
    kind = parser.add_mutually_exclusive_group()
    kind.add_argument("--sanitize", action="store_true")
    kind.add_argument("--modes", action="store_true")
    parser.add_argument("--scale", type=int, help="random inputs for each program")
    parser.add_argument("--jobs", type=int, default=min(4, os.cpu_count() or 1))
    parser.add_argument("names", nargs="*")
    args = parser.parse_args()
    names = args.names or sorted(p.stem for p in HERE.glob("*.c"))
    if args.modes and not args.names:
        names = sorted(p.stem for p in (ROOT / KERNELS).glob("*.h") if public(p.stem))
    if not names or args.modes and not all(map(public, names)):
        sys.exit("no tests, or no public function in one of them")
    if missing := [n for n in names if not (HERE / f"{n}.c").exists()]:
        sys.exit(f"no test for {missing}")
    more = SANITIZE if args.sanitize else MODES if args.modes else []
    ran = Counter()
    with ThreadPoolExecutor(args.jobs) as pool:
        if args.defects:
            word = "undefined" if args.sanitize else "modes" if args.modes else "defect"
            todo = [(n, more, *d) for n in names for d in defects(n, word)]
            missing = {*args.names} - {n for n, *_ in todo}
            if missing or not todo:
                sys.exit(f"no planted defects in {sorted(missing) or 'any test'}")
            results = list(pool.map(lambda t: plant(*t), todo))
        else:
            results = []
            for code, text, part in pool.map(lambda n: check(n, args.scale, more), names):
                results.append((code, text))
                ran.update(part)
    for code, text in results:
        print(text)
    if ran:
        never = untested(ran)
        print(f"{len(never)} pieces of code in {KERNELS} never ran here", *never, sep="\n")
    bad = sum(code != 0 for code, _ in results)
    if bad:
        sys.exit(f"{bad} of {len(results)} failed")


if __name__ == "__main__":
    main()
