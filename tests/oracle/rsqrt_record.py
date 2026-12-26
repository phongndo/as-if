"""Archive and verify a scalar and all-lane binary32 inverse-root sweep.

Run from the checkout root. The default reads the retained transcript.
Use --run PATH in a build slot to make a fresh candidate. Each comparison
runs in C. An offline replay can check counts and provenance, but cannot
repeat the arithmetic or certify a particular instruction selection.
"""

import argparse
import hashlib
import json
import platform
import re
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from datetime import UTC, datetime
from pathlib import Path

from sweep_record import unique

ARCHIVE = Path("tests/oracle/evidence/rsqrt-lanes.json")
SOURCE = "tests/kernels/rsqrt_cr.c"
HEADER = "kernels/x86_64/rsqrt_cr.h"
FLAGS = "-std=c11 -Wall -Wextra -Werror -O3 -fno-fast-math -ffp-contract=off -fno-lto"
NATIVE = f"env -u NIX_ENFORCE_NO_NATIVE clang {FLAGS} -march=native"
BUILDS = {
    "scalar": f"clang {FLAGS} -DRSQRT_TEST_SCALAR {SOURCE} -lm -o scalar",
    "vector": f"{NATIVE} {SOURCE} -lm -o vector",
}
# Repeat two historically easy-to-miss failures in separate binaries.
EDITS = {
    "shift": (HEADER, "_mm512_slli_epi32(k, 23)", "_mm512_slli_epi32(k, 22)"),
    "lane": (SOURCE, "(4 + i % 16)) | phase;", "(4 + i % 16));"),
}
RUNS = {
    "./shift": (1, ["rsqrt avx512 x=00800000 got=4f400000"]),
    "./lane --full-avx512 1": (1, ["rsqrt layout 1 ordinal=0 lane=1 word=00000010"]),
    "./vector --full-avx512 16": (2, []),
    "./scalar --full-avx512": (
        2,
        ["rsqrt full vector sweep requires the AVX-512 driver"],
    ),
    "./scalar --full": (0, ["rsqrt scalar raw words=4294967296 integer failures=0"]),
    **{
        f"./vector --full-avx512 {p}": (
            0,
            [
                f"rsqrt full phase={p} lanes=16",
                "rsqrt avx512 raw words=4294967296 integer failures=0",
            ],
        )
        for p in range(16)
    },
}


def require(ok, why):
    if not ok:
        raise ValueError(why)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def inputs():
    return {p: digest(Path(p).read_bytes()) for p in (SOURCE, HEADER)}


def build_command(name):
    return BUILDS.get(name, f"{NATIVE} {SOURCE} -lm -o {name}")


def sources(name):
    data = {p: Path(p).read_bytes() for p in (SOURCE, HEADER)}
    if name in EDITS:
        path, old, new = EDITS[name]
        text = data[path].decode()
        require(text.count(old) == 1, f"{name}: missing edit")
        data[path] = text.replace(old, new).encode()
    return data


def build(work, name):
    command = build_command(name)
    for path, data in sources(name).items():
        dest = work / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
    subprocess.run(command.split(), cwd=work, check=True)
    code = subprocess.check_output(["llvm-objdump", "-d", name], cwd=work)
    return {
        "build": command,
        "sources": {p: digest((work / p).read_bytes()) for p in (SOURCE, HEADER)},
        "sha256": digest((work / name).read_bytes()),
        "vrsqrt14ps": code.count(b"vrsqrt14ps"),
    }


def collect():
    base = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    for p, sha in inputs().items():
        require(
            digest(subprocess.check_output(["git", "show", f"{base}:{p}"])) == sha,
            f"commit the sources before collecting: {p}",
        )
    info = {
        "base": base,
        "start": datetime.now(UTC).isoformat(),
        "cpu": next(
            line.split(":", 1)[1].strip()
            for line in Path("/proc/cpuinfo").read_text().splitlines()
            if line.startswith("model name")
        ),
        "kernel": platform.release(),
        "machine": platform.machine(),
        "clang": subprocess.check_output(
            ["clang", "--version"], text=True
        ).splitlines()[0],
    }
    Path("build").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir="build") as tmp:
        work = Path(tmp)
        binaries = {k: build(work, k) for k in (*EDITS, *BUILDS)}

        def attempt(cmd):
            p = subprocess.run(
                cmd.split(),
                check=False,
                cwd=work,
                text=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
            )
            lines = p.stdout.splitlines()
            print(cmd, p.returncode, *lines, flush=True)
            require((p.returncode, lines) == RUNS[cmd], f"unexpected run: {cmd}")
            return {"command": cmd, "status": p.returncode, "output": lines}

        # Refuse a broken negative control before attempting the sweeps.
        runs = [attempt(cmd) for cmd, (status, _) in RUNS.items() if status]
        with ThreadPoolExecutor(max_workers=4) as pool:
            runs.extend(
                pool.map(
                    attempt, [cmd for cmd, (status, _) in RUNS.items() if not status]
                )
            )
    return dict(info, builds=binaries, runs=runs, end=datetime.now(UTC).isoformat())


def verify(record):
    require(
        set(record)
        == {
            "base",
            "start",
            "end",
            "cpu",
            "kernel",
            "machine",
            "clang",
            "builds",
            "runs",
        },
        "unexpected fields",
    )
    require(re.fullmatch("[0-9a-f]{40}", record["base"]), "base revision")
    start, end = map(datetime.fromisoformat, (record["start"], record["end"]))
    require(start.tzinfo == end.tzinfo == UTC and start < end, "timestamps")
    require(
        record["machine"] == "x86_64"
        and record["cpu"] == "AMD Ryzen 9 9950X 16-Core Processor"
        and record["kernel"] == "6.18.67"
        and record["clang"] == "clang version 23.1.5",
        "sweep host",
    )
    builds = record["builds"]
    require(set(builds) == BUILDS.keys() | EDITS.keys(), "missing build")
    hashes = set()
    for name, b in builds.items():
        expected = {path: digest(data) for path, data in sources(name).items()}
        require(
            b.keys() == {"build", "sources", "sha256", "vrsqrt14ps"}
            and b["sources"] == expected,
            f"{name}: sources",
        )
        require(b["build"] == build_command(name), f"{name}: command")
        require(
            type(b["vrsqrt14ps"]) is int
            and b["vrsqrt14ps"] >= 0
            and (b["vrsqrt14ps"] == 0) == (name == "scalar"),
            f"{name}: vector estimate",
        )
        require(
            re.fullmatch("[0-9a-f]{64}", b["sha256"]) and b["sha256"] not in hashes,
            f"{name}: executable",
        )
        hashes.add(b["sha256"])
    for (cmd, (status, lines)), r in zip(RUNS.items(), record["runs"], strict=True):
        require(
            type(r.get("status")) is int
            and r == {"command": cmd, "status": status, "output": lines},
            f"bad sweep or control: {cmd}",
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run", type=Path, help="write a new archive")
    path = parser.parse_args().run
    if path:
        if path.exists():
            raise SystemExit(f"choose a fresh path: {path}")
        record = collect()
        verify(record)
        with path.open("x") as f:
            json.dump(record, f, indent=2)
            f.write("\n")
    data = (path or ARCHIVE).read_bytes()
    record = json.loads(data, object_pairs_hook=unique)
    verify(record)
    print("Inverse root scalar=4294967296 avx512=68719476736 phases=16 controls=4")
    print("Inverse root archive", digest(data))


if __name__ == "__main__":
    main()
