"""Collect the two Metal gap sweeps from the checkout root on Apple silicon.

Keep the exact driver transcript, including refutations. gaps_record.py verifies
the transcript and reports the observations on any host without a Metal SDK.
"""

import argparse
import hashlib
import json
import os
import platform
import re
import subprocess
import tempfile
from datetime import UTC, datetime
from pathlib import Path

SOURCES = (
    "kernels/metal/asif_llm.metal",
    "tests/observations/gaps.h",
    "tests/observations/gaps.m",
    "tests/observations/gaps.metal",
    "tests/observations/gaps.py",
)
COMMANDS = [
    [
        "xcrun",
        "clang",
        "-arch",
        "arm64",
        "-mmacosx-version-min=15.0",
        "-std=c11",
        "-O3",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-fobjc-arc",
        "-fno-fast-math",
        "-ffp-contract=off",
        "-fno-lto",
        "-I.",
        "tests/observations/gaps.m",
        "-framework",
        "Foundation",
        "-framework",
        "Metal",
        "-o",
        "$run/gaps",
    ],
    ["$run/gaps"],
]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def sources():
    return {name: sha(Path(name).read_bytes()) for name in SOURCES}


def command(*args):
    return subprocess.check_output(args, text=True).strip().splitlines()[0]


def utc():
    return datetime.now(UTC).strftime("%Y-%m-%dT%H:%M:%SZ")


def acquire(path, revision):
    if platform.system() != "Darwin" or platform.machine() != "arm64":
        raise ValueError("needs native Apple silicon")
    if not re.fullmatch("[0-9a-f]{40}", revision):
        raise ValueError("need full lowercase workspace commit")
    if path.exists():
        raise FileExistsError(path)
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
    path.parent.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=path.parent.resolve()) as name:
        compile_cmd, run = [[s.replace("$run", name) for s in cmd] for cmd in COMMANDS]
        subprocess.run(compile_cmd, check=True)
        exe = Path(run[0])
        binary = sha(exe.read_bytes())
        start = utc()
        transcript = subprocess.check_output(run)
        record = {
            "schema": "metal-gaps-1",
            "revision": revision,
            "start": start,
            "end": utc(),
            "sources": snapshot,
            "commands": COMMANDS,
            "executable_sha256": binary,
            "environment": env,
            "stdout_sha256": sha(transcript),
            "stdout": transcript.decode("utf-8").splitlines(),
        }
        if sources() != snapshot or sha(exe.read_bytes()) != binary:
            raise ValueError("sources or executable changed during acquisition")
        if ("\n".join(record["stdout"]) + "\n").encode() != transcript:
            raise ValueError("incomplete transcript")
        candidate = Path(name) / "record.json"
        candidate.write_text(json.dumps(record, indent=1, sort_keys=True) + "\n")
        os.link(candidate, path)
        print(record["stdout_sha256"], path)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--acquire", type=Path, required=True)
    parser.add_argument("--revision", required=True)
    args = parser.parse_args()
    acquire(args.acquire, args.revision)
