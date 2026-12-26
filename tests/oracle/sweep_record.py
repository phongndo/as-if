"""Build, run and verify the binary32 SIMD sweeps from their source snapshots."""

import argparse
import fcntl
import hashlib
import json
import os
import re
import subprocess
import tempfile
from contextlib import contextmanager
from dataclasses import dataclass
from datetime import UTC, date, datetime
from pathlib import Path

ORACLE = Path("tests/oracle")
COMMON = (
    Path("kernels/x86_64/math_core_cr.h"),
    ORACLE / "candidate.c",
    ORACLE / "functions.inc",
    Path("tests/sweep_threads.h"),
    ORACLE / "sweep_record.py",
)

# Match build/oracle-candidate.o. Keep the scalar translation unit separate.
ORACLE_FLAGS = [
    "clang", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-fno-fast-math",
    "-ffp-contract=off", "-fno-lto",
]  # fmt: skip
SCALAR = [
    *ORACLE_FLAGS,
    "-mfma",
    "-c",
    str(ORACLE / "candidate.c"),
    "-o",
    "candidate.o",
]


def unique(items):
    data = dict(items)
    if len(data) != len(items):
        raise ValueError("duplicate key in sweep record")
    return data


@dataclass(frozen=True)
class Driver:
    isa: str
    lanes: int
    build: list[str]
    run: list[str]  # append the number of workers


@dataclass(frozen=True)
class Sweep:
    label: str
    archive: Path
    sources: tuple[Path, ...]
    names: tuple[str, ...]
    drivers: tuple[Driver, ...]

    def commands(self, threads):
        return [
            SCALAR,
            *(d.build for d in self.drivers),
            *([*d.run, str(threads)] for d in self.drivers),
        ]

    def hashes(self, root=Path(".")):
        return {
            str(p): hashlib.sha256((root / p).read_bytes()).hexdigest()
            for p in (*COMMON, *self.sources)
        }

    @contextmanager
    def workspace(self):
        Path("build").mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(
            prefix=self.archive.stem + "-", dir="build"
        ) as tmp:
            root = Path(tmp)
            for p in (*COMMON, *self.sources):
                (root / p).parent.mkdir(parents=True, exist_ok=True)
                (root / p).write_bytes(p.read_bytes())
            yield root

    def expected(self, threads):
        return [
            f"{name} {d.isa} all threads={threads} lanes={d.lanes} inputs={2**32} wrong=0"
            for d in self.drivers
            for name in self.names
        ]

    def verify(self, record):
        if not isinstance(record, dict) or set(record) != {
            "date",
            "base_revision",
            "compiler",
            "cpu",
            "threads",
            "commands",
            "sources",
            "results",
        }:
            raise ValueError("unexpected sweep record fields")
        threads = record.get("threads")
        if type(threads) is not int or not 1 <= threads <= 256:
            raise ValueError("invalid thread count, renew with --sweep THREADS")
        if record.get("commands") != self.commands(threads):
            raise ValueError("unexpected build or sweep commands")
        if record.get("results") != self.expected(threads):
            raise ValueError("the record is incomplete or reports a difference")
        for key in ("base_revision", "date", "cpu", "compiler"):
            value = record[key]
            if (
                not isinstance(value, str)
                or not value.strip()
                or len(value.splitlines()) != 1
            ):
                raise ValueError(f"invalid sweep metadata for {key}")
        if not re.fullmatch(r"[0-9a-f]{40}", record["base_revision"]):
            raise ValueError("invalid base revision")
        if "clang" not in record["compiler"]:
            raise ValueError("missing compiler")
        if date.fromisoformat(record["date"]).isoformat() != record["date"]:
            raise ValueError("invalid sweep date")
        old = record["sources"]
        if not isinstance(old, dict) or not old:
            raise ValueError("missing sweep source map")
        new = self.hashes()
        changed = sorted(
            name
            for name in old.keys() | new.keys()
            if name not in new or old.get(name) != new[name]
        )
        if changed:
            raise ValueError(
                f"rerun the exhaustive {self.label} sweep for {changed} with --sweep THREADS"
            )

    def corrupt(self, record):
        lines = record["results"]
        yield record | {"threads": 0}
        yield record | {"threads": True}
        yield record | {"unrecognized": 1}
        yield record | {"date": record["date"].replace("-", "")}
        yield record | {"compiler": ["clang"]}
        yield record | {"cpu": "  "}
        yield record | {"sources": record["sources"] | {"unknown.c": None}}
        yield record | {"sources": {}}
        yield record | {"commands": record["commands"][1:]}
        changed = [a.replace("contract=off", "contract=fast") for a in SCALAR]
        yield record | {"commands": [changed, *record["commands"][1:]]}
        yield record | {"base_revision": ""}
        yield record | {"results": lines[1:]}
        yield record | {"results": [lines[1], *lines[1:]]}
        for old, new in (
            ("wrong=0", "wrong=1"),
            (f"lanes={self.drivers[0].lanes}", "lanes=7"),
            ("4294967296", "4294967295"),
        ):
            yield record | {"results": [lines[0].replace(old, new), *lines[1:]]}
        for name in record["sources"]:
            yield record | {"sources": record["sources"] | {name: "0" * 64}}

    def check(self, path):
        record = json.loads(path.read_text(), object_pairs_hook=unique)
        self.verify(record)
        for bad in self.corrupt(record):
            try:
                self.verify(bad)
            except ValueError:
                continue
            raise ValueError("the check accepted a corrupt record")
        return len(record["results"])

    def execute(self, threads, root):
        revision = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True)
        clang = subprocess.check_output(["clang", "--version"], text=True)
        [cpu, *_] = re.findall(
            r"^model name\s*: (.*)$", Path("/proc/cpuinfo").read_text(), re.MULTILINE
        )
        sources = self.hashes(root)
        steps = self.commands(threads)
        for cmd in steps[: -len(self.drivers)]:
            print(" ".join(cmd), flush=True)
            subprocess.run(cmd, cwd=root, check=True)
        results = []
        for cmd in steps[-len(self.drivers) :]:
            print(" ".join(cmd), flush=True)
            lines = subprocess.check_output(cmd, cwd=root, text=True).splitlines()
            if len(lines) != len(self.names):
                raise ValueError(f"incomplete output from {cmd[0]}")
            results.extend(lines)
            print(*lines, sep="\n", flush=True)
        if sources != self.hashes(root):
            raise ValueError("the private build sources changed during the sweep")
        return {
            "date": datetime.now(UTC).date().isoformat(),
            "base_revision": revision.strip(),
            "compiler": clang.splitlines()[0],
            "cpu": cpu,
            "threads": threads,
            "commands": steps,
            "sources": sources,
            "results": results,
        }

    def renew(self, threads):
        Path("build").mkdir(exist_ok=True)
        with open("build/.sweep-record.lock", "a") as lock:
            try:
                fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                raise SystemExit("another SIMD sweep is writing a record") from None
            with self.workspace() as root:
                fresh = root / self.archive.name
                with fresh.open("w") as f:
                    json.dump(self.execute(threads, root), f, indent=1)
                    f.write("\n")
                    f.flush()
                    os.fsync(f.fileno())
                # Also check against the checkout before replacing any evidence.
                self.check(fresh)
                fresh.replace(self.archive)

    def main(self, help_text):
        parser = argparse.ArgumentParser(
            description=help_text, formatter_class=argparse.RawDescriptionHelpFormatter
        )
        parser.add_argument("--sweep", type=int, metavar="THREADS")
        threads = parser.parse_args().sweep
        if threads is not None:
            if not 1 <= threads <= 256:
                parser.error("THREADS must be in 1..256")
            self.renew(threads)
        return self.check(self.archive)
