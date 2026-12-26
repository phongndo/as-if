"""Build and run the CUDA raw word experiment inside a private bundle."""

import hashlib
import json
import os
import platform
import re
import shutil
import subprocess
from datetime import UTC, datetime
from pathlib import Path

from math_core import FLAGS, qualify

CPU = [
    "gcc",
    "-std=c11",
    "-O2",
    "-fno-fast-math",
    "-ffp-contract=off",
    "-fno-lto",
    "-mfma",
    "-c",
    "tests/oracle/candidate.c",
    "-o",
    "cpu.o",
]
CUDA = [
    "nvcc",
    *FLAGS,
    "-arch=sm_75",
    "-Xcompiler=-ffp-contract=off",
    "nan_words.cu",
    "cpu.o",
    "-o",
    "compare",
]


def line(*args):
    return subprocess.check_output(args, text=True).strip().splitlines()[0]


def time():
    return datetime.now(UTC).isoformat(timespec="seconds")


def sha(name):
    return hashlib.sha256(Path(name).read_bytes()).hexdigest()


def main():
    start = time()
    (gpu,) = (
        subprocess.check_output(
            [
                "nvidia-smi",
                "--query-gpu=name,compute_cap,driver_version,pci.bus_id",
                "--format=csv,noheader",
            ],
            text=True,
        )
        .strip()
        .splitlines()
    )
    device, bus = gpu.rsplit(", ", 1)
    cores = Path("/proc/cpuinfo").read_text().strip().split("\n\n")
    if not device.startswith("Tesla T4, 7.5,") or not all(
        " fma " in (" " + c + " ") for c in cores
    ):
        raise ValueError("expected a T4 paired with x86 FMA")
    match = re.search(r"^model name\s*: (.+)", cores[0], re.MULTILINE)
    if match is None:
        raise ValueError("missing host CPU name")
    # The bundle transports basenames. Recreate candidate.c's original
    # include paths without rewriting either the C or the header.
    for path in (
        "tests/oracle/candidate.c",
        "tests/oracle/functions.inc",
        "kernels/x86_64/math_core_cr.h",
    ):
        target = Path(path)
        target.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(target.name, target)
    header = qualify(Path("math_core_cr.h").read_text())
    Path("math_core_device.h").write_text(header)
    for cmd in (CPU, CUDA):
        subprocess.run(cmd, check=True)
    info = {
        "start": start,
        "sweep": time(),
        "cpu": match[1],
        "device": device,
        "bus": bus.lower().zfill(16),
        "gcc": line("gcc", "--version"),
        "nvcc": subprocess.check_output(["nvcc", "--version"], text=True)
        .strip()
        .splitlines()[-1],
        "python": platform.python_version(),
        "commands": [CPU, CUDA, ["./compare"]],
        "digests": {
            name: sha(name) for name in ("math_core_device.h", "cpu.o", "compare")
        },
    }
    print("build", json.dumps(info, sort_keys=True), flush=True)
    subprocess.run(["./compare"], check=True, env={**os.environ, "LC_ALL": "C"})
    if any(sha(name) != expected for name, expected in info["digests"].items()):
        raise ValueError("changed executable or generated input")
    print("end", time(), flush=True)


if __name__ == "__main__":
    main()
