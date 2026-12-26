"""Rebuild each indexed oracle and link its candidate into a raw comparator.

A compact chain of reverse diffs permits reproduction without Git history.
The source hashes cover every file read from this checkout by the old builds.
Compiler and library identity are tested indirectly by exact binary rebuilds.
"""

import argparse
import csv
import io
import json
import subprocess
import sys
import tempfile
from pathlib import Path

from ledgers import HERE, INDEX
from sweep import digest, line

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from tools.math32_history import before_shift

ORACLE = Path("tests/oracle")
SOURCES = (
    Path("kernels/x86_64/math_core_cr.h"),
    *(
        ORACLE / name
        for name in (
            "candidate.c",
            "functions.inc",
            "check.cpp",
            "domain.h",
            "reference.h",
            "ball.h",
        )
    ),
)
EVIDENCE = HERE.parent / "revisions"
BUILD = Path("build/oracle-revisions")
CURRENT = "be97eb62796bf71dfe7b5a824f68aca2c88b9e02"
CURRENT_BINARY = "d4012bb6cf239b4e5ad2679ababb0768b8be63022e86e774556561d225a26a6c"
PLAN = EVIDENCE / "builds.json"
FLAGS = [
    "-O2",
    "-Wall",
    "-Wextra",
    "-Werror",
    "-fno-fast-math",
    "-ffp-contract=off",
    "-fno-lto",
]


def index():
    raw = (HERE / "index.tsv").read_bytes()
    if digest(raw) != INDEX:
        raise ValueError("unreviewed oracle index")
    return list(csv.DictReader(io.StringIO(raw.decode("ascii")), delimiter="\t"))


def chain():
    binaries = {}
    for row in index():
        rev, oracle = row["revision"], row["binary"]
        if binaries.setdefault(rev, oracle) != oracle:
            raise ValueError("inconsistent binary within revision")
    return [(CURRENT, CURRENT_BINARY), *reversed(binaries.items())]


def source_hash(root):
    return digest(line({str(p): digest((root / p).read_bytes()) for p in SOURCES}))


def delta(rev):
    return EVIDENCE / f"{rev[:8]}.patch"


def program(rev):
    return BUILD / rev[:8]


def history(root):
    """Regenerate only the reverse diffs from local Git objects."""
    for i, (rev, _) in enumerate(chain()):
        patch = bytearray()
        for p in SOURCES:
            data = subprocess.check_output(["git", "show", f"{rev}:{p}"])
            if i:
                diff = subprocess.run(
                    ["diff", "-U0", "--label", p, "--label", p, root / p, "-"],
                    input=data,
                    stdout=subprocess.PIPE,
                    check=False,
                )
                if diff.returncode not in (0, 1):
                    diff.check_returncode()
                patch.extend(diff.stdout)
            elif data != before_shift(p, p.read_bytes()):
                raise ValueError(f"base revision differs at {p}")
            (root / p).parent.mkdir(parents=True, exist_ok=True)
            (root / p).write_bytes(data)
        if i:
            delta(rev).write_bytes(patch)


def sources(root):
    # The anchor in builds.json predates the unsigned cube-root shift.
    # The current candidate object is checked separately by cbrt_shift.py.
    for p in SOURCES:
        (root / p).parent.mkdir(parents=True, exist_ok=True)
        (root / p).write_bytes(before_shift(p, p.read_bytes()))
    for i, (rev, expected) in enumerate(chain()):
        if i:
            subprocess.run(
                ["patch", "-s", "--batch", "--fuzz=0", "-p0"],
                cwd=root,
                input=delta(rev).read_bytes(),
                check=True,
            )
        if (root / ORACLE / "functions.inc").read_bytes() != (
            ORACLE / "functions.inc"
        ).read_bytes():
            raise ValueError("dispatch order changed")
        yield rev, expected


def rebuild(root, run):
    if run:
        flint = subprocess.check_output(
            ["pkg-config", "--cflags", "--libs", "flint"], text=True
        ).split()
        BUILD.mkdir(exist_ok=True, parents=True)
        (root / "build").mkdir()
    records = {}
    for rev, expected in sources(root):
        entry = records[rev] = {"sources": source_hash(root), "oracle": expected}
        if not run:
            continue
        obj = Path("build/oracle-candidate.o")
        binary = Path("build/oracle")
        subprocess.run(
            [
                "clang",
                "-std=c11",
                *FLAGS,
                "-mfma",
                "-c",
                ORACLE / "candidate.c",
                "-o",
                obj,
            ],
            cwd=root,
            check=True,
        )
        subprocess.run(
            [
                "clang++",
                "-std=c++20",
                *FLAGS,
                ORACLE / "check.cpp",
                obj,
                *flint,
                "-lm",
                "-o",
                binary,
            ],
            cwd=root,
            check=True,
        )
        if digest((root / binary).read_bytes()) != expected:
            raise ValueError(f"failed to reproduce the indexed oracle {rev}")
        entry["object"] = digest((root / obj).read_bytes())
        print(f"{rev[:8]} reproduced oracle, candidate {entry['object']}", flush=True)
        if rev == CURRENT:
            (root / "current.o").write_bytes((root / obj).read_bytes())
            continue
        subprocess.run(
            [
                "llvm-objcopy",
                "--redefine-sym",
                "candidate=historical",
                root / obj,
                root / "old.o",
            ],
            check=True,
        )
        subprocess.run(
            [
                "clang",
                "-std=c11",
                *FLAGS,
                "-mfma",
                ORACLE / "compare.c",
                root / "old.o",
                root / "current.o",
                "-lm",
                "-o",
                root / "compare",
            ],
            check=True,
        )
        entry["comparator"] = digest((root / "compare").read_bytes())
        (root / "compare").replace(program(rev))
    return {
        "index": INDEX,
        "driver": digest((ORACLE / "compare.c").read_bytes()),
        "builds": records,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--from-git", action="store_true", help="regenerate reverse diffs first"
    )
    parser.add_argument(
        "--sources-only",
        action="store_true",
        help="verify the patch chain without compiling",
    )
    args = parser.parse_args()
    if args.from_git:
        with tempfile.TemporaryDirectory() as temp:
            history(Path(temp))
    BUILD.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=BUILD) as temp:
        actual = rebuild(Path(temp), not args.sources_only)
    if not args.sources_only:
        (BUILD / "builds.json").write_text(json.dumps(actual, indent=2) + "\n")
    expected = json.loads(PLAN.read_bytes())
    if args.sources_only:
        for entry in expected["builds"].values():
            entry.pop("object")
            entry.pop("comparator", None)
    if actual != expected:
        raise ValueError("rebuild differs from the reviewed experiment")
    print(
        "Matched reviewed source chain"
        if args.sources_only
        else "Matched reviewed builds"
    )


if __name__ == "__main__":
    main()
