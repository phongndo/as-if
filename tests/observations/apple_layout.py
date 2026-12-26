"""Repeat the apple.m experiment with every placement of three active logits.

The sweep in gaps.m found exactly one magnitude with a weight one step
below one on M5 Pro. Test whether the distinction survives sum association,
normalization and least-index selection. The host executable and shaders are
those of the pilot run. The portable analysis lives in apple_record.py.
"""

import argparse
import json
import os
import platform
import re
import struct
import sys
import tempfile
from datetime import UTC, datetime
from itertools import permutations
from pathlib import Path
from subprocess import run

sys.path.insert(0, str(Path.cwd()))
from tests.observations import apple
from tests.observations.apple import command, require

SINGLETON = 0xB3B17218
TAILS = (0xB5000000, 0xB4800000, 0xB5900000)


def cases():
    """Yield the three words and their positions before any tree operations."""
    for gap in (SINGLETON, SINGLETON - 1, SINGLETON + 1):
        lanes = range(16) if gap == SINGLETON else (0, 8, 4)
        for tail in TAILS:
            for positions in permutations(lanes, 3):
                yield (gap, 0, tail), positions


def rows():
    for values, positions in cases():
        x = [0xC3000000] * 16
        for i, v in zip(positions, values, strict=True):
            x[i] = v
        yield apple.INPUT.pack(*x)


def sources():
    path = "tests/observations/apple_layout.py"
    return apple.sources() | {path: apple.sha(Path(path))}


def encode(raw, width):
    # Compress equal byte positions across rows. Preserve every byte even
    # when an output disagrees with all the prospective simplifications.
    require(len(raw) % width == 0, "partial trace record")
    return apple.encode(b"".join(raw[k::width] for k in range(width)))


def acquire(path, revision):
    require(
        platform.system() == "Darwin" and platform.machine() == "arm64",
        "needs native Apple silicon",
    )
    require(re.fullmatch("[0-9a-f]{40}", revision), "need full workspace commit")
    require(not path.exists(), "refusing to overwrite an existing record")
    snapshot = sources()
    env = {
        "cpu": command("sysctl", "-n", "machdep.cpu.brand_string"),
        "arch": platform.machine(),
        "kernel": platform.release(),
        "compiler": command("xcrun", "clang", "--version"),
        "macos": command("sw_vers", "-productVersion"),
        "build": command("sw_vers", "-buildVersion"),
        "sdk": command("xcrun", "--sdk", "macosx", "--show-sdk-version"),
        "python": platform.python_version(),
    }
    stimuli = b"".join(rows())
    edges = struct.pack(f"<{len(apple.EDGES)}I", *apple.EDGES)
    path.parent.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=path.parent.resolve()) as name:
        work = Path(name)
        (work / "rows.bin").write_bytes(stimuli)
        (work / "edges.bin").write_bytes(edges)
        compile_cmd, execute = [
            [s.replace("$run", name) for s in cmd] for cmd in apple.COMMANDS
        ]
        run(compile_cmd, check=True)
        exe = Path(execute[0])
        binary = apple.sha(exe)
        utc = datetime.now(UTC).strftime("%Y-%m-%dT%H:%M:%SZ")
        run(execute, check=True)
        raw = {
            p.name: p.read_bytes()
            for p in work.iterdir()
            if p.suffix in (".rows", ".edges")
        }
        apple.unpack_rows(raw, len(stimuli) // apple.INPUT.size)
        record = {
            "schema": "apple-layout-1",
            "revision": revision,
            "utc": utc,
            "sources": snapshot,
            "commands": apple.COMMANDS,
            "executable_sha256": binary,
            "environment": env,
            "device": apple.read_json((work / "device.json").read_bytes()),
            "sweeps": {p: apple.read_sweep(work / f"{p}.raw") for p in apple.PORTS},
            "input_sha256": apple.digest(stimuli),
            "traces": {k: apple.digest(v) for k, v in raw.items()},
            "data": {
                k: encode(v, apple.INPUT.size if k == "flash.rows" else apple.ROW.size)
                if k.endswith(".rows")
                else apple.encode(v)
                for k, v in raw.items()
            },
        }
        require(
            sources() == snapshot
            and apple.sha(exe) == binary
            and (work / "rows.bin").read_bytes() == stimuli
            and (work / "edges.bin").read_bytes() == edges,
            "source, executable or inputs changed during acquisition",
        )
        candidate = work / "record.json"
        candidate.write_text(json.dumps(record, indent=1, sort_keys=True) + "\n")
        os.link(candidate, path)
        print(record["input_sha256"], path)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--acquire", type=Path, required=True)
    parser.add_argument("--revision", required=True)
    args = parser.parse_args()
    acquire(args.acquire, args.revision)
