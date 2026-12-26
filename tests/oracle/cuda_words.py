"""Offline replay of raw T4 / x86 predictions for the NaN-message experiment.

The host driver counts overlapping predicates. A CPU word can reproduce
both a propagated payload and the canonical constant. Count that input
against both predictions. Keep raw equality separate from reconstruction.
"""

import argparse
import hashlib
import json
import re
import sys
from datetime import UTC, datetime
from pathlib import Path

import apple_direct as apple
import packet_record
from cases import FUNCTIONS

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from tests.colab import bundle, math_core

RECORD = Path("tests/oracle/evidence/nan-words-t4.txt")
ARCHIVE = "05034e9d00ea05df0288602c3d043cb459c6cb12aa8e5a7f8ea2cb3b92e3ad8c"
CPU = "gcc -std=c11 -O2 -fno-fast-math -ffp-contract=off -fno-lto -mfma -c tests/oracle/candidate.c -o cpu.o"
CUDA = "nvcc -std=c++17 -O3 --fmad=false --ftz=false --prec-div=true --prec-sqrt=true -arch=sm_75 -Xcompiler=-ffp-contract=off nan_words.cu cpu.o -o compare"
RUN = "./compare"
NAN = (1 << 23) - 1
SPAN = 1 << 28


def require(ok, message):
    if not ok:
        raise ValueError(message)


def rows():
    require(
        len(FUNCTIONS) == len(set(FUNCTIONS)) == 100
        and FUNCTIONS[2] == "sinf"
        and FUNCTIONS[10] == "logf",
        "CUDA word inventory",
    )
    for name in FUNCTIONS:
        if name not in {"logf", "sinf"}:
            n = 2 * NAN
            fixed = name in apple.FIXED
            host = (1, n) if fixed else (n, 1)
            device = (0, n) if fixed else (n, 0)
            # x=0x7fbfffff and x=0x7fffffff both quiet to the T4 marker.
            fields = (
                n,
                0,
                n,
                *host,
                *device,
                0,
                0,
                0 if fixed else n - 2,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
            )
            yield f"{name} 7f800001 " + " ".join(map(str, fields))
            continue
        for block in range(16):
            n = NAN if block in (7, 15) else 0
            positive = int(block == 7)
            # On sinf only infinities add markers. With the 15-bit batch
            # message only positive infinity decodes wrong.
            sine = name == "sinf"
            infinity = int(sine and n > 0)
            # For logf exclude negative zero, include negative infinity.
            domain = (
                infinity if sine else (0 if block < 8 else SPAN - n - int(block == 8))
            )
            fields = (
                SPAN,
                0,
                n,
                n,
                positive,
                n,
                0,
                0,
                0,
                n - 2 * positive + infinity,
                domain,
                0,
                0,
                infinity,
                0,
                infinity * positive,
                0,
                0,
            )
            yield f"{name} {block:x}0000000 " + " ".join(map(str, fields))


# Each row represents one synthetic input. The raw non-NaN marker,
# quietness, placement and reconstruction counters can fail independently.
CONTROLS = """nan ffc00001 1 0 1 1 0 1 0 0 0 1 0 0 0 0 0 0 0 0
domain fec00011 1 0 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0
input ffc00001 1 1 1 1 0 1 0 0 0 1 0 0 0 0 0 0 0 0
hole 00000000 1 0 0 0 0 0 0 0 0 1 0 0 0 0 1 1 1 1
signal ffc00001 1 0 1 0 0 0 0 1 1 0 0 0 0 0 0 0 0 0
lost ffc00001 1 0 1 0 0 1 0 0 0 1 0 0 0 0 0 1 1 1
common fec00011 1 0 0 0 0 0 0 0 0 0 1 1 1 0 0 0 0 0
marker fec00011 1 0 0 0 0 0 0 0 0 1 1 0 1 1 0 1 1 1
merged ffc00001 1 0 1 1 0 0 1 0 0 1 0 0 0 0 0 1 1 1
negative-zero 80000000 1 0 0 0 0 0 0 0 0 1 0 0 0 0 1 1 1 1
sin-plus 7f800000 1 0 0 0 0 0 0 0 0 1 1 0 0 1 0 1 0 0
sin-minus ff800000 1 0 0 0 0 0 0 0 0 1 1 0 0 1 0 0 0 0
sin-shared 7f800000 1 0 0 0 0 0 0 0 0 0 1 1 1 0 0 0 0 0
zero-fill 00000000 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
sin-hole 00000000 1 1 0 0 0 0 0 0 0 1 0 0 0 0 1 1 1 1
last-input ffffffff 1 1 1 1 0 1 0 0 0 1 0 0 0 0 0 0 0 0
last-output ffffffff 1 0 1 1 0 0 0 0 1 1 0 0 0 0 0 1 1 1
duplicate 20000000 1 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0""".splitlines()


def utc(text):
    stamp = datetime.fromisoformat(text)
    require(
        stamp.tzinfo == UTC and stamp.isoformat(timespec="seconds") == text,
        "invalid UTC",
    )
    return stamp


def read(data):
    header, line, *body, finish, end = data.decode("ascii").splitlines()
    require(data.endswith(b"\n") and b"\r" not in data, "invalid line endings")
    files = {
        path: hashlib.sha256(Path(path).read_bytes()).hexdigest()
        for path in bundle.BATCHES["nan-words"]
    }
    require(header == "ASIF " + json.dumps(files), "CUDA bundle source mismatch")
    require(line.startswith("build "), "missing CUDA build")
    meta = json.loads(line[6:])
    require(
        line == "build " + json.dumps(meta, sort_keys=True), "ambiguous build metadata"
    )
    require(
        meta.keys()
        == {
            "cpu",
            "device",
            "bus",
            "nvcc",
            "gcc",
            "digests",
            "start",
            "sweep",
            "commands",
            "python",
        },
        "CUDA build schema",
    )
    require(
        re.fullmatch(r"Tesla T4, 7\.5, [0-9]+(?:\.[0-9]+)+", meta["device"])
        and meta["cpu"].strip()
        and meta["gcc"].startswith("gcc ")
        and meta["nvcc"].startswith("Build cuda_")
        and re.fullmatch(r"3\.\d+\.\d+", meta["python"]),
        "CUDA host or device",
    )
    commands = [s.split() for s in (CPU, CUDA, RUN)]
    require(meta["commands"] == commands, "CUDA word commands")
    sha = meta["digests"]
    require(
        sha.keys() == {"math_core_device.h", "cpu.o", "compare"}
        and all(re.fullmatch("[0-9a-f]{64}", v) for v in sha.values()),
        "CUDA build identities",
    )
    dev = math_core.qualify(Path("kernels/x86_64/math_core_cr.h").read_text())
    require(
        sha["math_core_device.h"] == hashlib.sha256(dev.encode()).hexdigest(),
        "device source differs",
    )
    require(
        end == "ASIF END nan_words.py" and finish.startswith("end "), "CUDA run ending"
    )
    require(
        utc(meta["start"]) < utc(meta["sweep"]) < utc(finish[4:]),
        "wrong CUDA chronology",
    )
    runtime = body[len(CONTROLS)] if len(body) > len(CONTROLS) else ""
    bus = runtime.removeprefix("runtime 0 Tesla T4 7.5 ")
    require(
        re.fullmatch(r"[a-fA-F0-9]{4,8}:[a-fA-F0-9]{2}:[a-fA-F0-9]{2}\.[0-7]", bus)
        and bus.lower().zfill(16) == meta["bus"],
        "CUDA device identity",
    )
    expected = [
        *CONTROLS,
        f"runtime 0 Tesla T4 7.5 {bus}",
        "CUDA omitted launches checked at both endpoints",
        packet_record.prediction(sine=True),
        *rows(),
        "complete",
    ]
    require(
        len(expected) == 152 and len(body) == len(expected),
        "incomplete CUDA word comparisons",
    )
    for i, (observed, want) in enumerate(zip(body, expected, strict=True)):
        require(observed == want, f"CUDA words row {i} expected {want}, got {observed}")
    return meta


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("path", type=Path, nargs="?")
    p.add_argument("--host", action="store_true")
    args = p.parse_args()
    if args.host:
        require(
            args.path is not None
            and args.path.read_text().splitlines() == [*CONTROLS, "host controls only"],
            "host control rows",
        )
        print("CUDA raw word classifier checked 18 synthetic rows on the CPU")
        return
    data = (args.path or RECORD).read_bytes()
    meta = read(data)
    digest = hashlib.sha256(data).hexdigest()
    if args.path is None:
        require(digest == ARCHIVE, "archived CUDA word record changed")
    print(f"CUDA word record {meta['device']} sha256={digest}")
    print(f"CUDA words logf={16 * SPAN} sinf={16 * SPAN} other=98x{2 * NAN} NaNs")
    print("CUDA shared reconstruction errors batch15=1 batch16=0 low15=0")
    print(packet_record.prediction(sine=True))


if __name__ == "__main__":
    main()
