"""Build the Apple word comparator and keep both complete transcripts.

Run from the project root on Apple silicon. The output directory must be
new. If anything fails, keep the directory to diagnose the partial run.
Check a finished capture with apple_direct.py before adding the record.
"""

import argparse
import gzip
import hashlib
import json
import platform
import re
import subprocess
import sys
from datetime import UTC, datetime
from pathlib import Path

FILES = (
    "tests/oracle/apple_capture.py",
    "tests/oracle/apple_direct.m",
    "tests/oracle/candidate.c",
    "tests/oracle/functions.inc",
    "kernels/x86_64/math_core_cr.h",
    "kernels/aarch64/math_core_neon.h",
    "kernels/metal/asif_math_core_cr.metal",
)
DRIVER = "xcrun --sdk macosx clang"
FLAGS = f"{DRIVER} -O2 -std=c11 -Wall -Wextra -Werror -fno-fast-math -ffp-contract=off -fno-lto"
COMPILE = (
    f"{FLAGS} -c tests/oracle/candidate.c -o scalar.o",
    (
        f"{FLAGS} -fobjc-arc -framework Foundation -framework Metal "
        "tests/oracle/apple_direct.m scalar.o -o direct"
    ),
)
RUN = ("./direct --controls", "./direct")


def canonical(data):
    return json.dumps(data, separators=(",", ":"), sort_keys=True).encode() + b"\n"


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def sources():
    return {name: sha(name) for name in FILES}


def now():
    return datetime.now(UTC).isoformat(timespec="microseconds")


def capture(directory, revision):
    if platform.system() != "Darwin" or platform.machine() != "arm64":
        raise ValueError("need Apple silicon and Metal")
    if not re.fullmatch(r"[0-9a-f]{40}", revision):
        raise ValueError("expected the full revision of the supplied sources")
    directory.mkdir(parents=True)
    files = sources()
    for name in files:
        path = directory / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(Path(name).read_bytes())

    def info(*args):
        return subprocess.check_output(args, text=True).strip().splitlines()[0]

    record = {
        "schema": 1,
        "revision": revision,
        "commands": [*COMPILE, *RUN],
        "sources": files,
        "compiler": info(*DRIVER.split(), "--version"),
        "sdk": info("xcrun", "--sdk", "macosx", "--show-sdk-version"),
        "os": info("sw_vers", "-productVersion"),
        "build": info("sw_vers", "-buildVersion"),
        "cpu": info("sysctl", "-n", "machdep.cpu.brand_string"),
        "python": sys.version.split()[0],
        "start": now(),
    }
    for command in COMPILE:
        subprocess.run(command.split(), cwd=directory, check=True)
    binary = directory / "direct"
    record["binary"] = sha(binary)
    lines = []
    for command, log, expected in zip(
        RUN, ("controls", "results"), (1, 0), strict=True
    ):
        path = directory / log
        with path.open("xb") as out, (directory / f"{log}.err").open("xb") as err:
            status = subprocess.run(
                command.split(), cwd=directory, stdout=out, stderr=err, check=False
            ).returncode
        if status != expected or (directory / f"{log}.err").stat().st_size:
            raise ValueError(f"{command} exited {status}, inspect {directory}")
        lines.append(path.read_bytes())
        if log == "controls":
            record["sweep"] = now()
    record["end"] = now()
    if sha(binary) != record["binary"] or files != {
        k: sha(directory / k) for k in files
    }:
        raise ValueError("changed binary or input during acquisition")
    packed = gzip.compress(canonical(record) + b"".join(lines), mtime=0)
    with (directory / "apple-direct.gz").open("xb") as out:
        out.write(packed)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path)
    p.add_argument("revision")
    args = p.parse_args()
    capture(args.directory, args.revision)


if __name__ == "__main__":
    main()
