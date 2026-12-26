"""Build a clean binary32 port, run its full domain and record its controls.

Run from the repository root in an empty output directory. The coefficient
edit lives in a separate copy. The CUDA runner is tests/colab/math_core.py.
Use ports_record.py to compare a completed run to the other processors.
"""

import argparse
import hashlib
import json
import platform
import re
import subprocess
from datetime import UTC, datetime
from pathlib import Path

BASE = "tests/oracle"
SCALAR = "kernels/x86_64/math_core_cr.h"
NEON = "kernels/aarch64/math_core_neon.h"
METAL = "kernels/metal/asif_math_core_cr.metal"
COMMON = (f"{BASE}/functions.inc",)
CPU = (
    *COMMON,
    SCALAR,
    f"{BASE}/candidate.c",
    f"{BASE}/neon_sweep.c",
    "tests/sweep_threads.h",
)
SOURCES = {
    "x86-64": CPU,
    "neon": (*CPU, NEON),
    "metal": (*COMMON, METAL, f"{BASE}/metal_sweep.m"),
    "cuda": (*COMMON, SCALAR, "tests/colab/math_core.cu", "tests/colab/math_core.py"),
}
HERE = f"{BASE}/ports_run.py"
FLAGS = "-std=c11 -O2 -Wall -Wextra -Werror -fno-fast-math -ffp-contract=off -fno-lto"
APPLE = "xcrun --sdk macosx clang"
EDIT = {"neon": NEON, "metal": METAL}
OLD, NEW = b"0x3d690c3du", b"0x3d6d0c3du"


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def commands(port, n):
    """Working directory, command, expected exit code. Keep every fault."""
    if port == "metal":
        yield (
            "clean",
            (
                f"{APPLE} -O2 -fobjc-arc -framework Foundation -framework Metal "
                f"{BASE}/metal_sweep.m -o sweep"
            ),
            0,
        )
        yield "clean", "./sweep", 0
        for arg in (
            "softsignf 3f800000",
            "softsignf 80000000",
            "lgammaf 00000001",
            "eluf 7f800000",
        ):
            yield "clean", f"./sweep {arg}", 0
        yield "edit", "../clean/sweep atanhf", 0
        return
    arm = port == "neon"
    compiler = (APPLE if arm else "clang") + " " + FLAGS
    scalar = compiler if arm else compiler + " -mfma"
    sweep = f"{compiler} -pthread {BASE}/neon_sweep.c"
    yield "clean", f"{scalar} -c {BASE}/candidate.c -o scalar.o", 0
    yield "clean", f"{sweep} scalar.o -lm -o sweep", 0
    yield "clean", "./sweep --controls", 0
    yield "clean", f"./sweep {n}", 0
    if arm:
        yield "clean", f"./sweep {n} softsignf vector 3f800000", 1
        yield "clean", f"./sweep {n} erfinvf vector 3f000000", 1
    word = "80000000" if arm else "3f800000"
    yield "clean", f"./sweep {n} softsignf scalar {word}", int(arm)
    # Flipping the low bit turns +infinity into a signaling NaN.
    # Even the scalar build compares this invalid result against itself.
    yield "clean", f"./sweep {n} eluf scalar 7f800000", 1
    yield "clean", f"./sweep {n} softsignf signal 7f800001", 1
    if arm:
        yield "edit", f"{sweep} ../clean/scalar.o -lm -o sweep", 0
        yield "edit", f"./sweep {n} atanhf", 1


def inputs(port, edit=False):
    result = {p: Path(p).read_bytes() for p in SOURCES[port]}
    if edit:
        name = EDIT[port]
        if result[name].count(OLD) != 1:
            raise ValueError("the atanhf coefficient is not unique")
        result[name] = result[name].replace(OLD, NEW)
    return result


def line(args):
    return subprocess.check_output(args.split(), text=True).splitlines()[0]


def now():
    return datetime.now(UTC).isoformat(timespec="microseconds")


def run(port, directory, threads, revision):
    if not re.fullmatch("[0-9a-f]{40}", revision) or not 1 <= threads <= 256:
        raise ValueError("expected a full revision and 1 through 256 threads")
    if port == "x86-64":
        if (platform.system(), platform.machine()) != ("Linux", "x86_64"):
            raise ValueError("expected Linux x86-64")
        compiler = line("clang --version")
        device = next(
            row.split(":", 1)[1].strip()
            for row in Path("/proc/cpuinfo").read_text().splitlines()
            if row.startswith("model name")
        )
    else:
        if (platform.system(), platform.machine()) != ("Darwin", "arm64"):
            raise ValueError("expected Apple silicon")
        compiler = line(APPLE + " --version")
        device = (
            line("sysctl -n machdep.cpu.brand_string")
            + ", macOS "
            + line("sw_vers -productVersion")
            + " ("
            + line("sw_vers -buildVersion")
            + ")"
        )
    directory.mkdir(parents=True, exist_ok=False)
    snapshot = {}
    for copy in ("clean", "edit") if port in EDIT else ("clean",):
        for p, data in inputs(port, copy == "edit").items():
            path = directory / copy / p
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
            snapshot[path] = hashlib.sha256(data).hexdigest()
    start = now()
    meta = {
        "port": port,
        "revision": revision,
        "start": start,
        "runner": sha(HERE),
        "threads": threads,
        "commands": [],
        "binaries": {},
        "diagnostics": [],
    }
    results, controls = [], []
    for i, (copy, cmd, rc) in enumerate(commands(port, threads)):
        cwd = directory / copy
        print(now(), copy, cmd, flush=True)
        with (directory / f"{i}.log").open("xb") as stream:
            job = subprocess.run(
                cmd.split(),
                cwd=cwd,
                stdout=stream,
                stderr=subprocess.PIPE,
                text=True,
                check=False,
            )
        if job.returncode != rc:
            raise RuntimeError((cmd, rc, job.returncode, job.stderr))
        meta["commands"].append([copy, cmd, rc])
        meta["diagnostics"].append(job.stderr.splitlines())
        rows = (directory / f"{i}.log").read_text().splitlines()
        if " -o " in cmd:
            obj = cmd.split()[-1]
            snapshot[cwd / obj] = sha(cwd / obj)
            meta["binaries"][copy + "/" + obj] = snapshot[cwd / obj]
            if rows:
                raise ValueError(rows)
        elif cmd == "./sweep --controls":
            if rows != [
                "Port comparator checked 18 ordered pairs including identical signaling NaNs"
            ]:
                raise ValueError(rows)
        elif not results:
            if len(rows) != 100:
                raise ValueError("incomplete sweep")
            results.extend(rows)
        else:
            if len(rows) != 1:
                raise ValueError("expected one planted error")
            controls.extend(rows)
    meta["end"] = now()
    if any(sha(path) != value for path, value in snapshot.items()):
        raise ValueError("changed source or binary during sweep")
    record = {
        "date": start[:10],
        "compiler": compiler,
        "device": device,
        "sources": {p: snapshot[directory / "clean" / p] for p in SOURCES[port]},
        "controls": controls,
        "results": results,
        "capture": meta,
    }
    (directory / "capture.json").write_text(json.dumps(record, indent=1) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("port", choices=("x86-64", "neon", "metal"))
    parser.add_argument("directory", type=Path)
    parser.add_argument("revision")
    parser.add_argument("--threads", type=int, default=1)
    args = parser.parse_args()
    run(args.port, args.directory, args.threads, args.revision)
