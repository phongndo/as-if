"""Matched timing of the two VEX source edits at the ggml row ABI."""

import ctypes as ct
import hashlib
import struct
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import TYPE_CHECKING

import nv_q8 as q
from nv_q8 import require
from nv_q8_direct import compiler
from reference_import import references
from trial import digest

if TYPE_CHECKING:
    from tests.llvm import pin
else:
    with references("llvm", "pin"):
        import pin

ARMS = ("ggml", "pack", "row", "merge")
LIBRARIES = {n: Path(f"build/{n}.so") for n in ("nvpm", "nvpm-alt")}


def schedule():
    for seed in q.SEEDS:
        for projection in ("up", "down"):
            for case, copies in (("hot", 1), ("stream", 64)):
                for src in ("row", "ggml"):
                    yield seed, projection, case, copies, src, "merge"


def data(path, name):
    with tempfile.TemporaryDirectory(dir="build") as d:
        out = Path(d) / "data"
        subprocess.run(
            ["llvm-objcopy", "--dump-section", f"{name}={out}", path, Path(d) / "copy"],
            check=True,
        )
        return out.read_bytes()


def address(path, name):
    records = subprocess.check_output(["llvm-objdump", "-h", path], text=True)
    (entry,) = [r.split() for r in records.splitlines() if r.split()[1:2] == [name]]
    return int(entry[3], 16)


def linked(path, names, codes):
    """The two functions can move independently. Check relocations too."""
    symbols = subprocess.check_output(["llvm-nm", "--defined-only", path], text=True)
    positions = {
        r[2]: int(r[0], 16)
        for line in symbols.splitlines()
        if len(r := line.split()) == 3 and r[1] == "T"
    }
    text = pin.section(path)
    constants = data(path, ".rodata")
    start, base = (address(path, s) for s in (".text", ".rodata"))
    original = Path("build/pin-row.o")
    scale = data(original, ".rodata.cst4")
    short = data(original, ".rodata.cst16")
    table = data(original, ".rodata")
    # RIP-relative displacements in the pinned unlinked object.
    loads = {
        0x54: scale,
        0x5E: short[:16],
        0x68: table[64:128],
        0x72: table[128:192],
        0x7C: table[192:256],
        0x86: table[256:320],
        0x90: short[16:],
    }
    require(scale == bytes.fromhex("00008077") and len(short) == 32, "constant pool")
    jumps = None
    for name, code in zip(names, codes, strict=True):
        where = positions[name]
        require(where % 64 == 0 and where >= start, "row alignment")
        image = bytearray(text[where - start : where - start + len(code)])
        targets = {}
        for k in (0xD, *loads, 0x1DA):
            target = where + k + 4 + struct.unpack_from("<i", image, k)[0]
            image[k : k + 4] = bytes(4)
            if k in loads:
                offset = target - base
                require(
                    offset >= 0
                    and constants[offset : offset + len(loads[k])] == loads[k],
                    ("relocated constant", name, hex(k)),
                )
            else:
                targets[k] = target
        require(image == code, ("linked text", name))
        require(jumps is None or targets == jumps, "different dispatch or abort")
        jumps = targets


def synthetic():
    tests = []
    h = hashlib.sha256()
    for tag, w, x in q.test_q8.synthetic():
        answer = q.q8_ref.reference(w, x)
        h.update(tag.encode() + q.test_q8.packet(w, x) + answer)
        m = len(w) // (len(x) // 68 * 36)
        require(q.ROWS % m == 0, "fixture rows")
        tests.append((tag, w * (q.ROWS // m), x, answer[4 * m :] * (q.ROWS // m)))
    require(h.hexdigest() == q.test_q8.SHA, "synthetic coverage")
    return tests


def verify_raw(name, tests, entries):
    for tag, w, x, expected in tests:
        raw = ct.create_string_buffer(b"!" + w)
        act = ct.create_string_buffer(b"!" + x)
        for entry in entries:
            guard = b"\x1f" * 4
            poison = expected.translate(bytes(reversed(range(256))))
            y = ct.create_string_buffer(guard + poison + guard)
            rows = entry(
                None,
                ct.byref(raw, 1),
                None,
                ct.byref(act, 1),
                ct.byref(y, 4),
                len(x) // 17,
                1,
            )
            require(
                rows == q.ROWS
                and y.raw == guard + expected + guard + b"\x00"
                and raw.raw == b"!" + w + b"\x00"
                and act.raw == b"!" + x + b"\x00",
                (name, tag, entry.__name__),
            )


def test():
    """No model or ggml library. Check the actual timed functions."""
    _, codes = pin.objects()
    tests = synthetic()
    for name, path in LIBRARIES.items():
        linked(path, ("row", "merge"), codes)
        lib = q.load(path, ARMS)
        verify_raw(name, tests, (lib.row, lib.merge))
        print(
            "PinMerge linked row results, guards, alignment and constants verified",
            name,
        )


def provenance():
    _, codes = pin.objects()
    for path in LIBRARIES.values():
        linked(path, ("row", "merge"), codes)
    return build_info(("timer", "ggml", "pack"))


def build_info(objects):
    tools = {
        name: digest(q.executable(name).read_bytes())
        for name in ("llc", "llvm-objcopy")
    }
    return (
        tools
        | compiler()
        | q.artifacts(
            objects,
            (
                "Makefile",
                "llvm/PinMerge.cpp",
                "llvm/pin.mk",
                "llvm/targets.mk",
                "benchmarks/clock.h",
                "benchmarks/paired_evidence.py",
                "benchmarks/pairs.py",
                "benchmarks/record.py",
                "benchmarks/nv-q8-direct-plan.md",
                "benchmarks/pin-merge-plan.md",
                "benchmarks/nv_q8_direct.mk",
                "benchmarks/nv_q8_direct.py",
                "benchmarks/nv_q8_direct.c",
                "benchmarks/pin_merge.mk",
                "benchmarks/pin_merge.py",
                "kernels/x86_64/nv_q8_direct.h",
                "tests/inference/inkling/state.py",
                "tests/llvm/pin.py",
                "build/PinMerge.so",
                "build/nvqd-row.o",
                *(f"build/pin-{i}.mir" for i in ("base", "row", "merge")),
                *(
                    f"build/pin-{i}.o"
                    for i in ("row", "merge", "aligned-row", "aligned-merge")
                ),
            ),
        )
    )


if __name__ == "__main__":
    if sys.argv[1:] == ["--controls"]:
        test()
    else:
        q.main(__doc__, LIBRARIES, ARMS, schedule, provenance)
