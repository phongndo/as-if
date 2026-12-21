"""Time matching x86 dot paths on the original and prepacked GGUF data."""

import shutil
import subprocess
from pathlib import Path

import nv_q8 as q
from state import require
from trial import digest

ARMS = ("ggml", "x86", "pack", "row", "raw")
LIBRARIES = {n: Path(f"build/{n}.so") for n in ("nvqd", "nvqd-alt")}


def schedule():
    for seed in q.SEEDS:
        for projection in ("up", "down"):
            for case, copies in (("hot", 1), ("stream", 64)):
                for src, dst in (("ggml", "raw"), ("ggml", "row"), ("raw", "x86")):
                    yield seed, projection, case, copies, src, dst


def compiler():
    wrapper = Path(shutil.which("clang"))
    binary = Path(
        subprocess.check_output(["clang", "-print-prog-name=clang"], text=True).strip()
    ).resolve(strict=True)
    dependencies = subprocess.check_output(["ldd", binary], text=True)
    files = {"clang-wrapper": wrapper, "clang": binary}
    for name in ("libclang-cpp.so", "libLLVM.so"):
        paths = [
            line.split()[2]
            for line in dependencies.splitlines()
            if line.lstrip().startswith(name)
        ]
        require(len(paths) == 1, ("compiler library", name))
        files[name] = Path(paths[0])
    return {name: digest(p.read_bytes()) for name, p in files.items()}


def provenance():
    return compiler() | q.artifacts(
        ("timer", "ggml", "x86", "pack"),
        (
            "Makefile",
            "benchmarks/clock.h",
            "benchmarks/paired_evidence.py",
            "benchmarks/pairs.py",
            "benchmarks/record.py",
            "benchmarks/nv-q8-direct-plan.md",
            "benchmarks/nv_q8_direct.mk",
            "benchmarks/nv_q8_direct.py",
            "benchmarks/nv_q8_direct.c",
            "kernels/x86_64/nv_q8_direct.h",
            "tests/inference/inkling/state.py",
            "build/nvqd-row.o",
            "build/nvqd-raw.o",
        ),
    )


if __name__ == "__main__":
    q.main(__doc__, LIBRARIES, ARMS, schedule, provenance)
