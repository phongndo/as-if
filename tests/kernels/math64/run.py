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
  // defect [guesses]: OLD => NEW
  // defect [leak]: OLD => NEW

OLD must occur in the header exactly once. With NEW in its place, the program must report a wrong
result. The two annotated exceptions require zero result errors and instead a violated limit on
guesses or a positive count of unfreed arrays. A surviving or uncompilable defect is an error.

The Lean model gives a value to operations that have none in C, so no theorem about it would notice
them. `--sanitize` runs the same tests with the sanitizers of Clang: shifts, signed overflow,
conversions, division by zero, arguments of builtins, indices and the memory of the limbs. Variables
without a value hold a pattern. A runtime report includes the last recorded input. At the end comes the
list of outermost header regions with zero recorded coverage. Aborting child processes can
execute a region without flushing their profiles. The lines

  // undefined [REPORT]: OLD => NEW
  // undefined other.h [REPORT]: OLD => NEW

plant one undefined operation each, and the program, or Clang, must then print REPORT.

A caller may have changed the rounding mode, or the processor may flush subnormal numbers to zero.
The results are wrong then, but a function must not leave its tables and must return. `--modes`
builds the same programs with the sanitizers, and calls each public function for each of their
inputs in the 4 rounding modes, with and without flushing. It compares the results of the usual mode
only. A watchdog checks for progress on virtual CPU time. The lines

  // modes [REPORT]: OLD => NEW
  // modes other.h [REPORT]: OLD => NEW

plant a fault detected either during a public call in a non-default environment, or by the watchdog
in a named helper. A stalled helper says nothing about which environments reach it.
"""

import argparse
import hashlib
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

# Number of calls to the approximation in the default million-iteration
# panels, counting both draws where applicable and excluding bypasses.
TRIALS = {"cbrt": 1_980_250, "rsqrt": 1_948_739, "hypot": 1_000_000}
WATCHDOG = "no result within 10 seconds"
HELPERS = {
    "atan2f": "atan2_slow",
    "cospi": "the exact step after a wrong guess",
    "sin": "the exact step after a wrong guess",
}
STOPPED = re.compile(
    r"^stopped at the input ([\w .-]+)\(([0-9a-f]{1,16}(?:, [0-9a-f]{1,16}){0,7})\)"
    r"(?:, rounding ((?:to nearest|downward|upward|toward zero)(?:, without subnormal numbers)?))?$",
    re.MULTILINE,
)


def mpfr():
    run = subprocess.run(
        ["pkg-config", "--cflags", "--libs", "mpfr"],
        capture_output=True,
        text=True,
        check=False,
    )
    return run.stdout.split() if run.returncode == 0 else ["-lmpfr", "-lgmp"]


def public(name, tree=ROOT):
    """The public functions of a header: the result, the name and the arguments."""
    header = tree / KERNELS / f"{name}.h"
    text = header.read_text() if header.exists() else ""
    found = re.findall(
        r"^static inline (double|float) as_if_(\w+)_cr\(([^)]*)\)", text, re.MULTILINE
    )
    if {f for _, f, _ in found} != {*re.findall(r"\bas_if_(\w+)_cr\(", text)}:
        sys.exit(f"{name}.h: a public function that this program cannot read")
    return found


def table(name, tree):
    """The file that calls the public functions of a header for words, for `--modes`."""
    calls, rows = "", ""
    for result, f, arguments in public(name, tree):
        words = [
            f"asif_m64_u2d(w[{i}])"
            if a.split()[0] == "double"
            else f"asif_m64_u2f((uint32_t)w[{i}])"
            for i, a in enumerate(arguments.split(","))
        ]
        back = "asif_m64_d2u" if result == "double" else "asif_m64_f2u"
        calls += f"static uint64_t {f}_words(const uint64_t *w) {{\n"
        calls += f"    return {back}(as_if_{f}_cr({', '.join(words)}));\n}}\n"
        rows += f'    {{"{f}", {f}_words, 0, {{0}}}},\n'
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
    command = [
        "clang",
        *FLAGS,
        *more,
        *fma,
        f"-I{tree}",
        *sources,
        *mpfr(),
        "-lm",
        "-o",
        exe,
    ]
    return subprocess.run(command, capture_output=True, text=True, check=False)


def defects(name, word):
    """The planted changes of one kind: the header, the report, the old and the new text."""
    found = []
    for line in (HERE / f"{name}.c").read_text().splitlines():
        m = re.fullmatch(
            rf"// {word}(?: ([\w.]+))?(?: \[(.+?)\])?: (.*?) =>(?: (.*))?", line
        )
        if m:
            if word == "defect" and m[2] not in (None, "guesses", "leak"):
                sys.exit(f"{name}: unknown defect diagnostic: {line}")
            if word != "defect" and not m[2]:
                sys.exit(
                    f"{name}: `undefined` and `modes` need a report, `defect` has none: {line}"
                )
            found.append((m[1] or f"{name}.h", m[2] or "differ", m[3], m[4] or ""))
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
        env = (
            os.environ | {"LLVM_PROFILE_FILE": f"{exe}.raw"} | (OPTIONS if more else {})
        )
        run = subprocess.run(
            [exe, *([str(scale)] if scale else [])],
            capture_output=True,
            text=True,
            check=False,
            env=env,
        )
        if more == SANITIZE and run.returncode == 0:
            ran = regions(exe)
        return run.returncode, (run.stdout + run.stderr).strip(), ran


def regions(exe):
    """How often each piece of code in the headers ran, by header, first and last place."""
    merge = ["llvm-profdata", "merge", "-sparse", f"{exe}.raw", "-o", f"{exe}.data"]
    subprocess.run(merge, check=True)
    shown = subprocess.run(
        ["llvm-cov", "export", exe, f"-instr-profile={exe}.data"],
        capture_output=True,
        check=True,
    )
    ran = Counter()
    for function in json.loads(shown.stdout)["data"][0]["functions"]:
        for *place, count, file, _, kind in function["regions"]:
            path = Path(function["filenames"][file])
            if kind == 0 and path.parent == ROOT / KERNELS:
                ran[(path.name, *place)] += count
    return ran


def untested(ran):
    """Outermost source regions with zero recorded coverage."""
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


def comparisons(name, text):
    """A zero discrepancy report and unrelated errors must not kill a mutant."""
    match = re.findall(r"^(\w+): (\d+) of (\d+) inputs differ$", text, re.MULTILINE)
    if len(match) != 1 or match[0][0] != name:
        return None
    wrong, tested = map(int, match[0][1:])
    return (wrong, tested) if tested > 0 and wrong <= tested else None


def guesses(name, text, scale=None):
    reports = re.findall(
        r"^(\w+): (\d+) of (\d+) guesses missed, limit (\d+)$", text, re.MULTILINE
    )
    if len(reports) != 1 or reports[0][0] != name:
        return None
    missed, tried, limit = map(int, reports[0][1:])
    n = 1_000_000 if scale is None else scale
    if (
        name not in TRIALS
        or not 0 < tried <= 2 * n
        or missed > tried
        or limit != n // 1000
    ):
        return None
    if n == 1_000_000 and tried != TRIALS[name]:
        return None
    if name == "hypot" and tried != n:
        return None
    return missed, tried, limit


def observed_failure(name, status, text, wanted=None):
    """Attribute the failure to the check named at the edit site."""
    result = comparisons(name, text)
    if (
        status != 1
        or result is None
        or any(
            marker in text
            for marker in (
                "stopped at the input",
                "runtime error:",
                "ERROR: ",
                "no result within",
                "calls completed in",
                "inputs in each of",
            )
        )
    ):
        return False
    leaks = re.findall(
        r"^(\w+): (-?\d+) arrays of limbs are not free$", text, re.MULTILINE
    )
    if wanted == "leak":
        return (
            result[0] == 0
            and len(leaks) == 1
            and leaks[0][0] == name
            and int(leaks[0][1]) > 0
        )
    if leaks:
        return False
    if wanted == "guesses":
        counts = guesses(name, text)
        return result[0] == 0 and counts is not None and counts[0] > counts[2]
    return wanted in (None, "differ") and result[0] > 0


def uninitialized(header, status, stderr):
    """Only the intended Clang diagnostic can replace a runtime check."""
    errors = [line for line in stderr.splitlines() if "error:" in line]
    return (
        status == 1
        and len(errors) == 1
        and re.fullmatch(
            rf".*/kernels/math64/{re.escape(header)}:\d+:\d+: error: variable 'rest' "
            r".*\buninitialized\b.*\[-Werror,-W(?:conditional-)?uninitialized\]",
            errors[0],
        )
        is not None
    )


# Overrides for the current edits whose first fault has a helper as the
# last noted input. The sizes follow note/part in the test, not the ABI.
_NOTES = {
    "asinh": ("the exact step", (64,)),
    "atan_side": ("atanpi", (64, 32, 64, 32, 64, 32, 1)),
    "dd": ("asif_m64_dd_near", (64,)),
    "expm1": ("the core", (64,)),
    "hyper_side": ("ln 2", (64,)),
    "ln_side": ("ln_side", (1, 64, 32, 64, 32, 64, 32)),
    "log1p": ("the pair", (64,)),
    "log_dd": ("log_dd", (64, 64)),
    "pow_core": ("pow_exp", (64, 64)),
    "pow_near": ("pow_near", (64, 64)),
    "powf_near": ("powf_near", (32, 32)),
    "sinpi": ("asif_m64_to_fix", (64,)),
}

# In the order tested by WAYS, not just any nondefault mode.
_FLUSH = "to nearest, without subnormal numbers"
_FIRST_MODE = {
    "exp10": "downward",
    "log10": _FLUSH,
    "pow": _FLUSH,
    "powf": _FLUSH,
    "sinpi": "upward",
}


def valid_context(name, wanted, modes, stopped):
    """Validate the last *recorded* call, which can precede the failing operation."""
    label, text, way = stopped.groups()
    words = text.split(", ")
    if wanted == WATCHDOG:
        if not modes or way is not None or label != HELPERS.get(name):
            return False
        widths = (32, 32, 31) if name == "atan2f" else (64,)
    elif (
        not modes
        and name in _NOTES
        and (name != "expm1" or wanted.startswith("out of bounds"))
    ):
        expected, widths = _NOTES[name]
        if label != expected or way is not None:
            return False
    else:
        if label != name or (modes and name not in _FIRST_MODE):
            return False
        if way != (_FIRST_MODE[name] if modes else None):
            return False
        entries = [args for _, f, args in public(name) if f == name]
        if len(entries) != 1:
            return False
        widths = tuple(
            {"double": 64, "float": 32}[a.split()[0]] for a in entries[0].split(",")
        )
    return len(words) == len(widths) and all(
        w == format(int(w, 16), "x") and int(w, 16) < 1 << bits
        for w, bits in zip(words, widths, strict=True)
    )


def diagnosis(name, status, stdout, stderr, wanted, modes):
    """Identify the failing detector. Excerpts in stack traces do not count."""
    if status != 1 or stdout.count("stopped at the input") > 1:
        return None
    if wanted == "arrays of limbs are not free":
        # LeakSanitizer runs at exit. The final recorded input may be
        # unrelated to the allocation and cannot identify its cause.
        if modes or not observed_failure(name, status, stdout, "leak"):
            return None
        if stderr and (
            stderr.count("ERROR: ") != 1
            or not re.search(
                r"^==\d+==ERROR: LeakSanitizer: detected memory leaks$",
                stderr,
                re.MULTILINE,
            )
        ):
            return None
        if "runtime error:" in stderr or "ERROR: AddressSanitizer" in stderr:
            return None
        return "at exit"
    stopped = STOPPED.search(stdout)
    if stopped is None or not valid_context(name, wanted, modes, stopped):
        return None
    label, words, _ = stopped.groups()
    if modes and wanted == WATCHDOG:
        if stdout.splitlines() != [WATCHDOG, stopped[0]] or stderr:
            return None
        return f"in helper {label}({words})"
    reports = re.findall(
        r"^(?:.*/kernels/math64/\w+\.h:\d+:\d+: runtime error: "
        r"|==\d+==ERROR: AddressSanitizer: )(.+)$",
        stderr,
        re.MULTILINE,
    )
    if len(reports) != 1 or wanted not in reports[0]:
        return None
    if stderr.count("runtime error:") + stderr.count("ERROR: ") != 1:
        return None
    if "no result within" in stdout:
        return None
    return "with last input " + stopped[0].removeprefix("stopped at the input ")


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
            if (
                more == SANITIZE
                and wanted == "uninitialized"
                and uninitialized(header, made.returncode, made.stderr)
            ):
                return 0, f"{name}: Clang reports {wanted!r} for {old!r} => {new!r}"
            return (
                1,
                f"{name}: the defect {new!r} does not compile\n{made.stderr[-1500:]}",
            )
        try:
            run = subprocess.run([exe], capture_output=True, text=True, check=False, timeout=600,
                                 env=os.environ | (OPTIONS if more else {}))  # fmt: skip
        except subprocess.TimeoutExpired:
            return 1, f"{name}: the defect {new!r} runs too long"
        if run.returncode == 0:
            return 1, f"{name}: the defect {old!r} => {new!r} survives"
        if more and wanted != "differ":
            shown = run.stdout + run.stderr
            where = diagnosis(
                name, run.returncode, run.stdout, run.stderr, wanted, more == MODES
            )
            if where is None:
                return (
                    1,
                    f"{name}: no report of {wanted!r} for {new!r}\n{shown[-1500:]}",
                )
            if where == "at exit":
                check = "LeakSanitizer" if run.stderr else "counter only"
                where += " (" + " / ".join([*run.stdout.splitlines(), check]) + ")"
            return 0, f"{name}: found {wanted!r} {where} for {old!r} => {new!r}"
        if run.stderr or not observed_failure(name, run.returncode, run.stdout, wanted):
            return (
                1,
                (
                    f"{name}: expected {wanted} for {old!r} => {new!r}, "
                    f"status {run.returncode}\n{(run.stdout + run.stderr)[-1500:]}"
                ),
            )
        evidence = [
            line for line in run.stdout.splitlines() if line.startswith(f"{name}: ")
        ]
        return (
            0,
            f"{name}: found {wanted} for {old!r} => {new!r} ({' / '.join(evidence)})",
        )


def totals(names, results, modes, scale=None):
    """Count actual comparisons and completed calls, program by program."""
    rows = {}
    for name, (status, text) in zip(names, results, strict=True):
        if status or any(
            s in text
            for s in (
                "arrays of limbs are not free",
                "runtime error:",
                "ERROR: ",
                "stopped at the input",
                "calls completed in",
                "no result within",
            )
        ):
            raise ValueError(f"{name}: unexpected failure")
        result = comparisons(name, text)
        if name in TRIALS:
            guess = guesses(name, text, scale)
            if guess is None or guess[0] > guess[2]:
                raise ValueError(f"{name}: invalid guess panel")
        if result is None or result[0] or name in rows:
            raise ValueError(f"{name}: missing, duplicate or invalid comparison count")
        called = re.findall(
            r"^(\w+): (\d+) inputs in each of (\d+) environments$", text, re.MULTILINE
        )
        if modes:
            if (
                len(called) != 1
                or called[0][0] != name
                or called[0][2] != "8"
                or not 0 < int(called[0][1]) <= result[1]
            ):
                raise ValueError(f"{name}: incomplete rounding environments")
        elif called:
            raise ValueError(f"{name}: unexpected rounding environments")
        rows[name] = (result[1], int(called[0][1]) if modes else 0)
    return rows


def receipt(kind, records, count):
    """Bind each program's counts or each change, including the requested diagnostic."""
    data = json.dumps(sorted(records), separators=(",", ":")).encode()
    print(f"math64 {kind} {count} sha256={hashlib.sha256(data).hexdigest()}")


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
    if args.scale is not None and (args.scale <= 0 or args.defects):
        parser.error("--scale must be positive and is only for clean programs")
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
            for code, text, part in pool.map(
                lambda n: check(n, args.scale, more), names
            ):
                results.append((code, text))
                ran.update(part)
    for code, text in results:
        print(text)
    if ran:
        never = untested(ran)
        print(
            f"{len(never)} outermost regions in {KERNELS} have no recorded coverage",
            *never,
            sep="\n",
        )
    bad = sum(code != 0 for code, _ in results)
    if bad:
        sys.exit(f"{bad} of {len(results)} failed")
    if args.defects:
        records = [(name, *change) for name, _, *change in todo]
        if len(results) != len(set(records)) or len(results) != len(records):
            sys.exit("missing or duplicate planted defects")
        receipt(word, records, f"detected={len(records)}")
    else:
        rows = totals(names, results, args.modes, args.scale)
        inputs, calls = map(sum, zip(*rows.values()))
        label = (
            "environments" if args.modes else "sanitized" if args.sanitize else "mpfr"
        )
        receipt(
            label,
            rows.items(),
            f"programs={len(rows)} inputs={inputs} calls={8 * calls}",
        )


if __name__ == "__main__":
    main()
