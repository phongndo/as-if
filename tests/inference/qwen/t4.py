"""Shared private-runner device checks, code capture and output framing."""

import hashlib
import re
import struct
import subprocess
import zlib
from collections import Counter
from pathlib import Path

CHUNK = 6 << 20
COMPILER = [
    "nvcc",
    "-std=c++17",
    "-O3",
    "-arch=sm_75",
    "--fmad=false",
    "--ftz=false",
    "--prec-div=true",
    "--prec-sqrt=true",
    "-Xcompiler=-ffp-contract=off",
    "--keep",
]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def export(dest, label, data):
    packed = zlib.compress(data, 1)
    for i, start in enumerate(range(0, len(packed), CHUNK)):
        part = packed[start : start + CHUNK]
        name = f"asif-{label}.{i:02d}"
        with (dest / name).open("xb") as f:
            f.write(part)
        print("piece", name, len(part), digest(part), flush=True)
    print("file", label, len(data), digest(data), flush=True)


def build(dest, src, binary):
    args = [*COMPILER, src, "-lcublas", "-o", binary]
    print("compile", *args)
    subprocess.run(args, timeout=80, check=True)
    dump = subprocess.check_output(["cuobjdump", "--dump-sass", binary], timeout=30)
    ptx = Path(src).with_suffix(".ptx").read_bytes()
    print("code", binary, digest(Path(binary).read_bytes()), digest(ptx), digest(dump))
    export(dest, binary + "-code", struct.pack("<Q", len(ptx)) + ptx + dump)
    for block in dump.decode().split("Function : ")[1:]:
        title = block.splitlines()[0].strip()
        instructions = re.findall(
            r"/\*[0-9a-f]+\*/\s+(?:@!?P\w+\s+)?([A-Z][A-Z0-9_.]*)", block
        )
        counts = Counter(
            x
            for x in instructions
            if x.startswith(
                ("IDP", "IMAD", "SHFL", "FFMA", "FMUL", "FADD", "MUFU", "VOTE")
            )
        )
        print("sass", title, len(instructions), dict(counts))


def identify():
    info = subprocess.check_output(
        [
            "nvidia-smi",
            "--query-gpu=name,compute_cap,memory.total,driver_version",
            "--format=csv,noheader",
        ],
        text=True,
    ).strip()
    print("GPU", info)
    if not re.fullmatch(r"Tesla T4, 7\.5, \d+ MiB, [0-9.]+", info):
        raise ValueError("T4 required")
    for tool in ("nvcc", "g++"):
        subprocess.run([tool, "--version"], check=True)
