"""Rebuild and replay the two-input norm census on Linux x86-64-v4.

Use make norm-cells-full in the checkout to produce build/norm-cells.json.
Optionally pass --table to keep the uncompressed stream for further checks.
"""

import argparse
import filecmp
import hashlib
import json
import os
import platform
import re
import shlex
import shutil
import subprocess
import tempfile
from pathlib import Path

import norm_check
import norm_loss
import norm_quick
from scalar_words import check_revision, now, require, sha

BASE = Path("tests/oracle")
FILES = (
    "norm-cells",
    "norm-view",
    "norm-packet.o",
    "norm-live",
    "norm-cross",
    "norm-mpfr",
)
BUILD = Path("build")


def sources():
    paths = [
        Path("kernels/hypot_midpoint.h"),
        Path("kernels/x86_64/hypot.h"),
        Path("tests/sweep_threads.h"),
        *(
            BASE / name
            for name in (
                "norm.mk",
                "norm_cells.cpp",
                "norm_mpfr.cpp",
                "norm_cross.cpp",
                "norm_view.cpp",
                "norm_live.cpp",
                "norm_packet.c",
                "norm_packet.h",
                "norm_rows.h",
                "norm_table.h",
                "norm_check.py",
                "norm_loss.py",
                "norm_quick.py",
                "norm_run.py",
                "scalar_words.py",
            )
        ),
    ]
    return {str(path): sha(path) for path in paths}


def commands(libs):
    flags = [
        "-O3",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-fno-fast-math",
        "-ffp-contract=off",
        "-fno-lto",
    ]
    cxx = ["clang++", "-std=c++20", *flags]
    native = "-march=x86-64-v4"
    return [
        [*cxx, str(BASE / "norm_cells.cpp"), *libs, "-pthread", "-o", "@/norm-cells"],
        [
            *cxx,
            native,
            "-fno-math-errno",
            str(BASE / "norm_cross.cpp"),
            "-pthread",
            "-o",
            "@/norm-cross",
        ],
        [*cxx, str(BASE / "norm_mpfr.cpp"), *libs, "-pthread", "-o", "@/norm-mpfr"],
        [*cxx, str(BASE / "norm_view.cpp"), "-o", "@/norm-view"],
        [
            "clang",
            "-std=c11",
            *flags,
            native,
            "-fno-math-errno",
            "-fno-builtin-hypotf",
            "-c",
            str(BASE / "norm_packet.c"),
            "-o",
            "@/norm-packet.o",
        ],
        [
            *cxx,
            native,
            str(BASE / "norm_live.cpp"),
            "@/norm-packet.o",
            "-lm",
            "-pthread",
            "-o",
            "@/norm-live",
        ],
    ]


def command(*args):
    return subprocess.check_output(args, text=True).strip()


def identity(directory):
    return {file: sha(directory / file) for file in FILES}


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def processor():
    require(
        platform.system() == "Linux" and platform.machine() == "x86_64",
        "need Linux x86-64",
    )
    cpu = Path("/proc/cpuinfo").read_text()
    models = re.findall(r"^model name\s*: (.*)$", cpu, re.MULTILINE)
    flags = re.findall(r"^flags\s*: (.*)$", cpu, re.MULTILINE)
    needed = {"avx512f", "avx512dq", "avx512cd", "avx512bw", "avx512vl", "fma"}
    require(
        len(set(models)) == 1
        and len(flags) == len(models)
        and all(needed <= set(s.split()) for s in flags),
        "need x86-64-v4",
    )
    return models[0]


def host_library(program):
    """Identify the libm actually linked with the runner."""
    matches = re.findall(
        r"^\s*libm\.so\.6 => (\S+) ", command("ldd", program), re.MULTILINE
    )
    require(len(matches) == 1, "expected one dynamic libm")
    symbols = command("nm", "-D", program)
    require(re.search(r"\bU hypotf@GLIBC_", symbols), "missing host hypotf call")
    return {"path": matches[0], "sha256": sha(matches[0])}


def acquire(revision, jobs, keep=None):
    cpu = processor()
    require(type(jobs) is int and 1 <= jobs <= 256, "worker count")
    inputs = sources()
    check_revision(revision, inputs)
    start = now()
    libs = shlex.split(command("pkg-config", "--cflags", "--libs", "flint", "mpfr"))
    with tempfile.TemporaryDirectory(dir=BUILD) as temp:
        directory = Path(temp)
        for cmd in commands(libs):
            subprocess.run([word.replace("@/", f"{temp}/") for word in cmd], check=True)
        binaries = identity(directory)
        require(identity(BUILD) == binaries, "clean rebuild disagrees with make")
        live = directory / "norm-live"
        host = host_library(live)
        for native in (False, True):
            norm_quick.quick(directory, native)
        table = directory / "pairs.bin"
        with table.open("xb") as output:
            cmd = [directory / "norm-cells", "24", str(jobs)]
            result = subprocess.run(
                cmd, stdout=output, stderr=subprocess.PIPE, text=True, check=False
            )
            require(result.returncode == 0, f"census failed {result.stderr}")
        census = result.stderr.strip()
        print(census, flush=True)
        table_hash = digest(table)
        second = directory / "cross.bin"
        with second.open("xb") as output:
            cmd = [directory / "norm-cross", "24", str(jobs)]
            result = subprocess.run(
                cmd, stdout=output, stderr=subprocess.PIPE, text=True, check=False
            )
            require(result.returncode == 0, f"cross-check failed {result.stderr}")
        cross = result.stderr.strip()
        print(cross, flush=True)
        require(filecmp.cmp(table, second, shallow=False), "independent streams differ")
        second.unlink()
        view = command(directory / "norm-view", table).splitlines()
        print(*view[-2:], sep="\n", flush=True)
        audit = command(directory / "norm-mpfr", table, str(jobs))
        print(audit, flush=True)
        runs = command(live, table, str(jobs))
        print(runs, flush=True)
        checks = {
            "triples": norm_check.pythagorean(),
            "visits": norm_check.visits(),
            "d11": norm_check.d11(),
            "endpoints": norm_check.endpoints(),
            "loss": norm_loss.loss(table),
        }
        print(checks, flush=True)
        require(
            table_hash == digest(table)
            and host == host_library(live)
            and identity(directory) == binaries
            and sources() == inputs,
            "changed during census",
        )
        if keep is not None:
            with keep.open("xb") as target, table.open("rb") as stream:
                shutil.copyfileobj(stream, target)
        return {
            "started": start,
            "finished": now(),
            "revision": revision,
            "cpu": cpu,
            "jobs": jobs,
            "compiler": command("clang", "--version").splitlines()[0],
            "cxx": command("clang++", "--version").splitlines()[0],
            "flint": command("pkg-config", "--modversion", "flint"),
            "libm": host,
            "glibc": os.confstr("CS_GNU_LIBC_VERSION"),
            "python": platform.python_version(),
            "build": commands(libs),
            "libraries": libs,
            "sources": inputs,
            "binaries": binaries,
            "census": census,
            "cross": cross,
            "table_sha256": table_hash,
            "table_bytes": table.stat().st_size,
            "view": view,
            "live": runs,
            "audit": audit,
            "mpfr": command("pkg-config", "--modversion", "mpfr"),
            "independent": checks,
        }


def encode(record):
    return (
        json.dumps(record, indent=2, sort_keys=True, allow_nan=False) + "\n"
    ).encode()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, required=True)
    parser.add_argument("--table", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    opts = parser.parse_args()
    report = acquire(command("git", "rev-parse", "HEAD"), opts.jobs, opts.table)
    opts.output.write_bytes(encode(report))
