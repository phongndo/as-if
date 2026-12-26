"""Collect the packet probe on Apple silicon in a fresh directory."""

import argparse
import json
import platform
import re
import subprocess
from pathlib import Path

from apple_capture import DRIVER, FLAGS, canonical, now, sha

FILES = (
    "tests/oracle/apple_capture.py",
    "tests/oracle/packet_capture.py",
    "tests/oracle/packet_metal.m",
    "tests/oracle/nan_packet.h",
    "tests/oracle/candidate.c",
    "tests/oracle/functions.inc",
    "kernels/x86_64/math_core_cr.h",
    "kernels/metal/asif_math_core_cr.metal",
)
COMPILE = (
    f"{FLAGS} -c tests/oracle/candidate.c -o scalar.o",
    f"{FLAGS} -fobjc-arc -framework Foundation -framework Metal tests/oracle/packet_metal.m scalar.o -o packets",
)
RUN = "./packets"


def sources(root):
    return {name: sha(root / name) for name in FILES}


def info(*args):
    return subprocess.check_output(args, text=True).strip().splitlines()[0]


def capture(directory, revision):
    if platform.system() != "Darwin" or platform.machine() != "arm64":
        raise ValueError("Apple silicon and Metal required")
    if not re.fullmatch(r"[a-f0-9]{40}", revision):
        raise ValueError("full revision required")
    directory.mkdir(parents=True)
    files = sources(Path.cwd())
    for path in FILES:
        dest = directory / path
        dest.parent.mkdir(exist_ok=True, parents=True)
        dest.write_bytes(Path(path).read_bytes())
    record = {
        "schema": 1,
        "revision": revision,
        "commands": [*COMPILE, RUN],
        "sources": files,
        "compiler": info(*DRIVER.split(), "--version"),
        "sdk": info("xcrun", "--sdk", "macosx", "--show-sdk-version"),
        "os": info("sw_vers", "-productVersion"),
        "build": info("sw_vers", "-buildVersion"),
        "cpu": info("sysctl", "-n", "machdep.cpu.brand_string"),
        "python": platform.python_version(),
        "start": now(),
    }
    for command in COMPILE:
        subprocess.run(command.split(), cwd=directory, check=True)

    def programs():
        return {name: sha(directory / name) for name in ("scalar.o", "packets")}

    record["binaries"] = programs()
    record["sweep"] = now()
    output = subprocess.check_output([RUN], cwd=directory).decode("ascii")
    record["end"] = now()
    if sources(directory) != files or programs() != record["binaries"]:
        raise ValueError("changed packet inputs or programs")
    record["stdout"] = output
    with (directory / "packet-metal.json").open("xb") as f:
        f.write(canonical(record))
    print(json.dumps({k: record[k] for k in ("revision", "start", "end", "stdout")}))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path)
    p.add_argument("revision")
    args = p.parse_args()
    capture(args.directory, args.revision)
