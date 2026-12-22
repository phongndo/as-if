"""Sweep 64 functions against the second reference and keep a pinned record.

second.h evaluates the functions that CORE-MATH lacks with MPFR and GMP, by
identities that reference.h does not use. The record holds, for each function,
the full sweep, the measured margins and the planted errors that were caught.
Reading it needs neither MPFR nor time. It fails when a swept source changes:

    make oracle-second                # corpus and planted errors, under a minute
    make oracle-second-sweep          # all inputs, half an hour on 32 threads
    python3 -B tests/oracle/second_record.py
"""

import argparse
import hashlib
import json
import os
import re
import subprocess
from concurrent.futures import ThreadPoolExecutor
from datetime import UTC, datetime
from pathlib import Path

from cases import FUNCTIONS, SOURCE, corpus, corrections

HERE = Path("tests/oracle")
RECORD = HERE / "evidence/second-full.json"
PROGRAM = Path("build/oracle-second")
WIDE = Path("build/oracle-second-v4")  # The same source for a CPU with AVX-512.
FLAGS = "-std=c++20 -O3 -march=x86-64-v4 -fno-fast-math -ffp-contract=off -fno-lto"
SOURCES = (
    SOURCE,
    HERE / "candidate.c",
    HERE / "functions.inc",
    HERE / "second.cpp",
    HERE / "second.h",
    Path("tests/sweep_threads.h"),
)
# These 36 have a full comparison with CORE-MATH instead.
SHARED = set(
    re.findall(
        r'"(\w+)"',
        (HERE / "core_math.py").read_text().split("NAMES = [")[1].split("]")[0],
    )
)
NAMES = [name for name in FUNCTIONS if name[:-1] not in SHARED]
SAMPLES = 20000
SHARE = 0.5  # largest accepted observed error, as a share of the margin

# A zero of each sign, both ends of the subnormals, the least normal number, the
# largest finite one, both infinities, a NaN of each kind, one half, ordinary
# numbers, and large ones where only the direct Bessel path runs.
WORDS = (
    0x00000000, 0x80000000, 0x00000001, 0x80000001, 0x007FFFFF, 0x807FFFFF,
    0x00800000, 0x7F7FFFFF, 0xFF7FFFFF, 0x7F800000, 0xFF800000, 0x7FC00000,
    0x7F800001, 0x3F000000, 0x3F800001, 0x3DCCCCCD, 0xBDCCCCCD, 0x40490FDB,
    0xC0490FDB, 0x4B000001, 0x50123457,
)  # fmt: skip
TIE = ("hypot1f", 0x44FFFFFF)  # The exact value is a midpoint.


program = PROGRAM


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(*args, data=None, status=0):
    done = subprocess.run(
        [str(program), *map(str, args)],
        input=data,
        capture_output=True,
        text=True,
        check=False,
    )
    if done.returncode != status:
        raise SystemExit(
            f"{args}: status {done.returncode}\n{done.stdout}{done.stderr}"
        )
    return done.stdout


def tally(line):
    name, *fields = line.split()
    return name, {k: int(v) for k, v in (f.split("=") for f in fields)}


def planted(name):
    """Words of one function to corrupt, with the mask for each."""
    hard = [w for n, w, _ in corrections(SOURCE.read_text()) if n == name]
    words = [*WORDS, *hard[:3], *([TIE[1]] if name == TIE[0] else [])]
    clean = run("words", data="".join(f"{name} {w:08x}\n" for w in words))
    if clean != f"checked={len(words)} wrong=0 unresolved=0\n":
        raise SystemExit(f"{name}: {clean}")
    # One flipped low bit cannot turn a NaN into a number, so flip its exponent.
    loud = run("words", "1", data="".join(f"{name} {w:08x}\n" for w in words), status=1)
    numbers = {int(r.split()[1], 16) for r in loud.splitlines() if "got=" in r}
    return [(w, 1 if w in numbers else 0x7F800000) for w in words]


def controls(name):
    """Plant one error at a time in the sweep. Each must be the only one."""
    cases = planted(name)
    for word, mask in cases:
        out = tally(run("sweep", 1, name, f"{word:x}", f"{mask:x}", status=1))
        if out[1]["wrong"] != 1 or out[1]["inputs"] != 1 << 16 or out[1]["unresolved"]:
            raise SystemExit(f"{name} {word:08x}: planted error gave {out}")
    if name == NAMES[0] or name == TIE[0]:  # A block without an error passes.
        run("sweep", 1, name, f"{cases[-1][0]:x}", 0)
    return len(cases)


def quick(jobs):
    data = b"".join(corpus(32)).decode()
    rows = [r for r in data.splitlines() if r.split()[0] in NAMES]
    clean = run("words", data=data)
    if clean != f"checked={len(rows)} wrong=0 unresolved=0\n":
        raise SystemExit(clean)
    with ThreadPoolExecutor(jobs) as pool:
        caught = dict(zip(NAMES, pool.map(controls, NAMES)))
    print(
        f"{len(rows)} corpus rows agree, {sum(caught.values())} planted errors"
        f" caught in {len(caught)} functions",
        flush=True,
    )
    return len(rows), caught


def verify(record):
    if [r.split()[0] for r in record["sweeps"]] != NAMES:
        raise ValueError("the record does not hold the 64 functions")
    for row in record["sweeps"]:
        name, n = tally(row)
        if n["inputs"] != 1 << 32 or n["wrong"] or n["unresolved"] or n["signaling"]:
            raise ValueError(f"incomplete or failed sweep: {row}")
        if not n["nodes"]:
            raise ValueError(f"no reference value was computed: {row}")
        if record["planted"].get(name, 0) < len(WORDS):
            raise ValueError(f"too few planted errors: {name}")
    for name, row in zip(NAMES, record["margins"], strict=True):
        found = re.fullmatch(
            rf"{name} samples={SAMPLES} lost_bits=([\d.]+) polynomial=([\d.]+) wave=([\d.]+)",
            row,
        )
        if (
            not found
            or float(found[1]) > 40
            or max(map(float, found.group(2, 3))) > SHARE
        ):
            raise ValueError(f"bad margin: {row}")
    stale = [str(p) for p in SOURCES if record["sources"].get(str(p)) != sha(p)]
    if stale:
        raise ValueError(f"rerun the second-reference sweep for {stale}")


def rejects(record):
    try:
        verify(record)
    except ValueError:
        return True
    return False


def corrupted(record):
    sweeps, margins = record["sweeps"], record["margins"]
    yield record | {"sweeps": sweeps[1:]}
    for field in ("wrong", "unresolved", "signaling"):
        yield record | {
            "sweeps": [sweeps[0].replace(f"{field}=0", f"{field}=1"), *sweeps[1:]]
        }
    yield record | {"sweeps": [sweeps[0].replace("inputs=4", "inputs=3"), *sweeps[1:]]}
    yield record | {
        "margins": [
            re.sub(r"polynomial=\S+", "polynomial=0.9", margins[0]),
            *margins[1:],
        ]
    }
    yield record | {"planted": record["planted"] | {NAMES[0]: 0}}
    for path in SOURCES:
        yield record | {"sources": record["sources"] | {str(path): "0" * 64}}


def main():
    global program
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument(
        "--quick", action="store_true", help="corpus and planted errors"
    )
    parser.add_argument("--sweep", action="store_true", help="all inputs, then record")
    parser.add_argument("-j", type=int, default=os.cpu_count())
    args = parser.parse_args()
    if len(NAMES) != 64 or len(SHARED) != 36:
        raise SystemExit("the function lists do not split into 36 and 64")
    if args.quick:
        quick(args.j)
        return
    if args.sweep:
        program = WIDE
        rows, caught = quick(args.j)
        margins = run("check", SAMPLES, args.j).splitlines()
        sweeps = []
        for name in NAMES:
            sweeps.append(run("sweep", args.j, name).strip())
            print(sweeps[-1], flush=True)
        [cpu, *_] = re.findall(
            r"^model name\s*: (.*)$", Path("/proc/cpuinfo").read_text(), re.MULTILINE
        )
        clang = subprocess.check_output(["clang", "--version"], text=True).splitlines()[
            0
        ]
        mpfr = subprocess.check_output(
            ["pkg-config", "--modversion", "mpfr"], text=True
        )
        record = {
            "date": datetime.now(UTC).date().isoformat(),
            "compiler": clang,
            "flags": FLAGS,
            "mpfr": mpfr.strip(),
            "cpu": cpu,
            "sources": {str(p): sha(p) for p in SOURCES},
            "corpus": rows,
            "planted": caught,
            "margins": margins,
            "sweeps": sweeps,
        }
        verify(record)
        RECORD.write_text(json.dumps(record, indent=1) + "\n")
    record = json.loads(RECORD.read_text())
    verify(record)
    if not all(map(rejects, corrupted(record))):
        raise SystemExit("the reader accepted a corrupt record")
    mpfr = sum(tally(r)[1]["mpfr"] for r in record["sweeps"])
    print(
        f"The second reference covers {len(NAMES)} functions at the current sources,"
        f" {mpfr} inputs decided by MPFR alone"
    )


if __name__ == "__main__":
    main()
