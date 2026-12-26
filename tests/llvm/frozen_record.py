"""Bind the unmasked scalar comparisons to a second, masked Alive2 run.

Default mode checks archived observations offline. --reflect also rebuilds
every question and emits proofs for those same unmasked targets. --write
requires the .#alive shell and a plugin built from a clean revision.
"""

import argparse
import hashlib
import json
import platform
import re
import shutil
import subprocess
import tempfile
from datetime import UTC, datetime
from pathlib import Path

import frozen
import refine
import refine_passes
from refinement_record import unique_fields

ARCHIVE = Path("tests/llvm/evidence/frozen.json")
TIMEOUT = 60
COMMAND = (
    "make plugin && nix develop .#alive --command python3 -BO "
    "tests/llvm/frozen_record.py --write build/frozen.json"
)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def sources():
    return {
        name: digest(Path(name).read_bytes())
        for name in (
            "flake.lock",
            "flake.nix",
            "nix/alive2.nix",
            "tests/llvm/refine.py",
            "tests/llvm/refine_passes.py",
            "tests/llvm/refinement_record.py",
            "tests/llvm/roots.py",
            "tests/llvm/dynamic.py",
            "tests/llvm/difference.py",
            "tests/llvm/divide.py",
            "tests/llvm/comparison.py",
            "tests/llvm/frozen.py",
            "tests/llvm/frozen_record.py",
        )
    }


def plan():
    for q in refine_passes.undefined():
        yield q, q.name, q.defect
        if not q.planted:
            yield q, q.name + " split", "split"


def questions():
    modules, pairs = {}, {}
    for q, name, edit in plan():
        key = (q.fold, q.source)
        if key not in modules:
            modules[key] = refine.transform(q.source, f"{q.fold},instnamer")
        ir = modules[key]
        if edit == "split":
            ir, _ = frozen.split_read(frozen.contract(q), ir)
        elif edit == "unfrozen":
            ir = refine.drop_freeze(ir)
        elif edit == "nnan":
            ir = refine.once(*q.planted[1:], ir)
        elif edit:
            raise ValueError(f"unknown edit {edit}")
        before, after = refine_passes.poison(ir)
        bundle = json.dumps(
            [q.source, ir, before, after], separators=(",", ":")
        ).encode()
        require(name not in pairs, f"duplicate question {name}")
        pairs[name] = digest(bundle), before, after
    cases = [(q, modules[q.fold, q.source]) for q, _, edit in plan() if not edit]
    return cases, pairs


def require(ok, message):
    if not ok:
        raise ValueError(message)


def identity():
    """Check both sides of IR production and the subsequent solver run."""

    def command(*args):
        return subprocess.check_output(args, text=True).strip()

    def binary(name):
        path = shutil.which(name)
        if not path:
            raise ValueError(f"missing {name}, enter the .#alive shell")
        return digest(Path(path).read_bytes())

    inputs = sources()
    paths = [*inputs, "llvm", "kernels/x86_64/math_core_cr.h", "Makefile"]
    changes = command("git", "status", "--porcelain", "--", *paths)
    require(not changes, "uncommitted inputs to the solver run")
    return {
        "revision": command("git", "rev-parse", "HEAD"),
        "sources": inputs,
        "llvm": command("llvm-config", "--version"),
        "opt": binary("opt"),
        "solver": binary("alive-tv"),
        "plugin": digest(refine.PLUGIN.read_bytes()),
    }


def acquire(output):
    def now():
        return datetime.now(UTC).isoformat(timespec="microseconds")

    inputs = identity()
    record = {
        **inputs,
        "command": COMMAND,
        "smt_seconds": TIMEOUT,
        "host": platform.platform(),
        "cpu": next(
            line.split(":", 1)[1].strip()
            for line in Path("/proc/cpuinfo").read_text().splitlines()
            if line.startswith("model name")
        ),
        "python": platform.python_version(),
        "started": now(),
    }
    _, pairs = questions()
    require(identity() == inputs, "inputs changed while generating IR")
    results = []
    with tempfile.TemporaryDirectory(dir="build") as folder:
        for name, (bundle, before, after) in pairs.items():
            row = refine.settle(name, before, after, TIMEOUT, Path(folder), "z3")
            results.append({"bundle": bundle, **row})
            if row["verdict"] not in {"correct", "incorrect"}:
                print(name, row["verdict"], flush=True)
    require(identity() == inputs, "inputs changed during solver run")
    record.update(finished=now(), results=results)
    output.write_text(json.dumps(record, sort_keys=True, indent=2) + "\n")
    return pairs


def verify(record, pairs=None):
    fields = {
        "revision",
        "command",
        "sources",
        "smt_seconds",
        "host",
        "cpu",
        "python",
        "llvm",
        "opt",
        "solver",
        "plugin",
        "started",
        "finished",
        "results",
    }
    require(set(record) == fields, "archive fields")
    require(
        record["command"] == COMMAND
        and record["sources"] == sources()
        and re.fullmatch("[0-9a-f]{40}", record["revision"])
        and record["llvm"] == "23.1.5"
        and type(record["smt_seconds"]) is int
        and record["smt_seconds"] == TIMEOUT
        and all(
            re.fullmatch("[0-9a-f]{64}", record[k]) for k in ("opt", "solver", "plugin")
        )
        and all(
            isinstance(record[k], str) and record[k] for k in ("cpu", "host", "python")
        ),
        "solver inputs",
    )
    start, end = (datetime.fromisoformat(record[k]) for k in ("started", "finished"))
    require(start.tzinfo == end.tzinfo == UTC and start < end, "time order")
    expected = list(plan())
    rows = record["results"]
    require(len(expected) == len(rows) == 144, "query count")
    seen, answers = set(), []
    for (_, name, edit), row in zip(expected, rows, strict=True):
        answer = "incorrect" if edit in {"nnan", "unfrozen"} else "correct"
        require(
            row["query"] == name and row["verdict"] == answer,
            f"solver result for {name}",
        )
        key = row["bundle"]
        require(
            re.fullmatch("[0-9a-f]{64}", key) and key not in seen,
            "missing or duplicate IR",
        )
        if pairs is not None:
            require(key == pairs[name][0], f"changed IR for {name}")
        seen.add(key)
        answers.append({k: v for k, v in row.items() if k != "bundle"})
    refine.check_record(answers)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--reflect", action="store_true")
    group.add_argument("--write", type=Path)
    group.add_argument("--read", type=Path)
    args = parser.parse_args()
    pairs = None
    if args.write:
        pairs = acquire(args.write)
    elif args.reflect:
        cases, pairs = questions()
    data = (args.write or args.read or ARCHIVE).read_bytes()
    verify(json.loads(data, object_pairs_hook=unique_fields), pairs)
    if args.reflect:
        frozen.generate(cases)
    else:
        print(
            f"Frozen comparisons matched 68 poison checks, 68 split controls and 8 refutations sha256={digest(data)}"
        )


if __name__ == "__main__":
    main()
