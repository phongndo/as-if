"""Measure which left shifts would become inadmissible after changing signedness.

--sample checks the historical input sample, original object and control
diagnostics. --acquire DIR adds all words and saves the report in a new
directory. Only the original and instrumented unsigned C are executed.
"""

import argparse
import gzip
import json
import platform
import re
import subprocess
import tempfile
from pathlib import Path

import shift_rows
import shift_sites
from revisions import CURRENT, FLAGS, ORACLE, PLAN
from scalar_words import CFLAGS, check_revision, now, require, sha
from shift_sites import SCALAR

ERRORS = {
    "count32": "invalid shift site or count at site 0",
    "count64": "invalid shift site or count at site 0",
    "drop": "incomplete comparison",
    "repeat": "incorrect input position",
    "argument": "different call argument",
    "result": "exp2f 00000000 side=0 original=3f800000 observed=3f800001",
    "second": "sincosf 00000000 side=1 original=3f800000 observed=3f800001",
}
BAD_REPORTS = {
    "missing": "shift witness disagrees for cbrtf 3f000000",
    "spurious": "joint refers to a passing trace",
}
BUILT = ("candidate.o", "probe.o", "check", "signed.h", "shifted.h", "sites.h")


def sources():
    paths = [
        SCALAR,
        PLAN,
        Path("AsIf/MathCore/Source.lean"),
        Path("tests/sweep_threads.h"),
        *(
            ORACLE / file
            for file in (
                "candidate.c",
                "functions.inc",
                "lean_core.py",
                "revisions.py",
                "cases.py",
                "scalar_record.py",
                "scalar_words.py",
                "shift_rows.py",
                "shift_sites.py",
                "shift_predictions.py",
                "shift_probe.c",
                "shift_probe.h",
                "shift_run.cpp",
                "shift_sweep.py",
            )
        ),
    ]
    return {str(p.resolve().relative_to(shift_sites.ROOT)): sha(p) for p in paths}


def commands():
    return [
        [*CFLAGS, "-c", str(ORACLE / "candidate.c"), "-o", "@/candidate.o"],
        [*CFLAGS, "-I@", "-c", str(ORACLE / "shift_probe.c"), "-o", "@/probe.o"],
        [
            "clang++",
            "-std=c++20",
            *FLAGS,
            "-mfma",
            "-I@",
            "-pthread",
            str(ORACLE / "shift_run.cpp"),
            "@/candidate.o",
            "@/probe.o",
            "-lm",
            "-o",
            "@/check",
        ],
    ]


def binaries(out):
    return {name: sha(out / name) for name in BUILT}


def build(out):
    sites = shift_sites.prepare(out)
    for cmd in commands():
        subprocess.run([s.replace("@", str(out)) for s in cmd], check=True)
    identity = json.loads(PLAN.read_bytes())["builds"][CURRENT]["object"]
    require(sha(out / "candidate.o") == identity, "wrong scalar candidate object")
    return sites


def run(cmd, mode, inputs=None):
    return subprocess.check_output([*cmd, mode], input=inputs, text=True).splitlines()


def observe(cmd, mode, size):
    raw = run(cmd, mode)
    result = shift_rows.parse(raw, size, mode)
    probes = "".join(f"{i} {w:08x}\n" for i, w in sorted(result.witnesses))
    witnesses = run(cmd, "witness", probes)
    shift_rows.check_witnesses(result.witnesses, witnesses, size)
    print(
        f"{mode} entries={len(shift_rows.ENTRY)} sites={size} "
        f"traces={len(result.entries)} batches={len(result.batches)} "
        f"witnesses={len(witnesses)}",
        flush=True,
    )
    return {"raw": raw, "witnesses": witnesses}


def controls(cmd, size):
    checks = run(cmd, "controls")
    require(checks == [f"shift controls {size * 96 * 8}"], "wrong observer coverage")
    errors = {}
    trials = {}
    for mode, expected in ERRORS.items():
        # Exits while other workers are active used to race destruction
        # of the global row storage. Require the exact exit and diagnostic.
        trials[mode] = 32 if mode in {"argument", "repeat", "second"} else 1
        for _ in range(trials[mode]):
            p = subprocess.run(
                [*cmd, mode], text=True, capture_output=True, check=False
            )
            require(
                p.returncode == 1 and not p.stdout and p.stderr == expected + "\n",
                f"{mode} escaped or failed for another reason {p.stderr[-200:]}",
            )
            errors[mode] = p.stderr.strip()
    for mode, expected in BAD_REPORTS.items():
        trials[mode] = 1
        try:
            observe(cmd, mode, size)
        except ValueError as exc:
            if str(exc) != expected:
                raise
            errors[mode] = str(exc)
        else:
            raise ValueError(f"accepted {mode}")
    print(f"{checks[0]}, {len(errors)} faults rejected", flush=True)
    return {"passes": checks, "failures": errors, "trials": trials}


def measure(out, jobs, revision=None):
    start = now()
    before = sources()
    if revision:
        require(re.fullmatch("[0-9a-f]{40}", revision), "expected a full commit id")
        check_revision(revision, before)
    sites = build(out)
    made = binaries(out)
    cmd = [out / "check", str(jobs)]
    control = controls(cmd, len(sites))
    sample = observe(cmd, "sample", len(sites))
    if not revision:
        return
    report = {
        "schema": 1,
        "start": start,
        "revision": revision,
        "sources": before,
        "system": platform.platform(),
        "cpu": re.findall(
            r"^model name\s*: (.+)$", Path("/proc/cpuinfo").read_text(), re.MULTILINE
        )[0],
        "compiler": subprocess.check_output(
            ["clang", "--version"], text=True
        ).splitlines(),
        "commands": commands(),
        "built": made,
        "sites": sites,
        "control": control,
        "sample": sample,
        "sweep": now(),
        "command": ["@/check", str(jobs), "full"],
    }
    report["full"] = observe(cmd, "full", len(sites))
    report["end"] = now()
    require(sources() == before and binaries(out) == made, "measurement inputs changed")
    raw = (json.dumps(report, sort_keys=True) + "\n").encode()
    (out / "shifts.json.gz").write_bytes(gzip.compress(raw, mtime=0))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--sample", action="store_true")
    group.add_argument("--acquire", type=Path)
    parser.add_argument("--revision")
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    if not 1 <= args.jobs <= 256 or bool(args.acquire) != bool(args.revision):
        parser.error("use 1 to 256 jobs, and give --revision exactly with --acquire")
    if args.sample:
        with tempfile.TemporaryDirectory() as tmp:
            measure(Path(tmp), args.jobs)
    else:
        args.acquire.mkdir()
        measure(args.acquire, args.jobs, args.revision)


if __name__ == "__main__":
    main()
