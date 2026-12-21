"""Time ordinary RMSNorm source with two compilers and one opt-in LLVM pass."""

import argparse
import ctypes as ct
import json
import os
import random
import re
import struct
from pathlib import Path

import mean
from paired_evidence import counters
from record import digest, require
from trial import Buffer, Session, command

LAYOUTS = ("ordered", "ordered-alt")
COMPILED = ("stock", "prepared", "gcc", "optimized")
SOURCES = [
    "benchmarks/ordered.py",
    "benchmarks/ordered_prepare.cpp",
    "benchmarks/ordered_wrap.c",
    "benchmarks/ordered_scale.c",
    "benchmarks/ordered.mk",
    "benchmarks/ordered-plan.md",
    "kernels/observed_scale.h",
    "llvm/OrderedMean.cpp",
    "llvm/ordered.mk",
    "llvm/targets.mk",
    "Makefile",
    "tests/llvm/ordered_mean.c",
    "build/OrderedMean.so",
    "build/PrepareOnly.so",
    "build/loop-scale.o",
]


def schedule():
    for seed in mean.SEEDS:
        for case in (
            "d0",
            "d1",
            "one",
            "short",
            "head",
            "wide",
            "odd",
            "stream",
            "mixed",
            "cliff",
            "merged",
        ):
            for base in ("stock", "gcc", "guarded"):
                yield seed, case, base, "optimized"
            if case in ("d0", "d1", "one", "wide", "stream"):
                yield seed, case, "ggml", "optimized"
            if case not in ("one", "stream"):
                yield seed, case, "tile8", "optimized"
            if case in ("d0", "short", "wide", "cliff", "merged"):
                yield seed, case, "optimized", "observed"
            if case == "merged":
                yield seed, case, "tile8", "observed"


def extra(wide, cliff):
    # Insert 16 difficult rows at pseudorandom positions without
    # changing the other 112. Input and output are copied together.
    width = 2304 * 4
    require(
        wide.sizes == [(2304, 128)] and cliff.sizes == [(2304, 16)], "mixture extent"
    )

    def splice(a, b):
        out = bytearray(a)
        positions = random.Random("ordered-mixed").sample(range(128), 16)
        for j, i in enumerate(positions):
            out[i * width : (i + 1) * width] = b[j * width : (j + 1) * width]
        return bytes(out)

    mixed = mean.Work(
        wide.sizes, splice(wide.x, cliff.x), splice(wide.y, cliff.y), 0, 112
    )

    # All nonzero inputs in the cliff witness stay normal on division by four.
    def quarter(w):
        mag = w & 0x7FFFFFFF
        if mag == 0:
            return w
        require(3 << 23 <= mag < 255 << 23, "quartering loses bits")
        return w - (2 << 23)

    q = b"".join(
        struct.pack("<I", quarter(w)) for (w,) in struct.iter_unpack("<I", cliff.x)
    )
    merged = mean.Work(cliff.sizes, q, mean.answer(q, 2304), 0, 0)
    return {"mixed": mixed, "merged": merged}


def workloads(root):
    result = mean.workloads(root)
    for seed in mean.SEEDS:
        for name, w in extra(result[seed, "wide"], result[seed, "cliff"]).items():
            result[seed, name] = w
    return result


def files():
    names = (
        SOURCES
        + [f"build/adapt-{name}.o" for name in COMPILED]
        + [
            f"build/loop-{name}.o{suffix}"
            for name in COMPILED
            for suffix in ("", ".orig", ".body")
        ]
    )
    return mean.artifacts() | {p: digest(Path(p).read_bytes()) for p in names}


def inspect_code(lib, name):
    body = [Path(f"build/loop-{a}.o.body").read_bytes() for a in COMPILED]
    require(
        body[0] == body[1] and len(set(body)) == 3 and all(body), "preparation control"
    )
    path = f"build/{name}.so"

    def asm(sym):
        return command(
            "llvm-objdump", "-d", "-M", "intel", f"--disassemble-symbols={sym}", path
        )

    for a in COMPILED:
        text = asm("loop_" + a)
        require("vaddsd" in text and "vdivsd" in text, ("missing serial", a))
        require(
            ("vaddpd" in text and "vdivpd" in text) == (a == "optimized"),
            ("speculation", a),
        )
        require(
            re.search(r"jmp\s+0x[0-9a-f]+ <loop_" + a + r">", asm(a)), ("adapter", a)
        )
    require(re.search(r"call\s+r\d+", asm("measure")), "indirect call")
    addrs = [mean.address(getattr(lib, a)) for a in (*mean.ARMS, "observed", *COMPILED)]
    require(
        len(set(addrs)) == len(addrs)
        and addrs == sorted(addrs, reverse=name.endswith("-alt")),
        "linked order",
    )


def check(lib, obj, cases):
    lib.scale_accepts.argtypes = [mean.PTR, ct.c_uint32, ct.c_uint32]
    lib.scale_accepts.restype = mean.SIZE
    seen = set()
    for (seed, key), w in cases.items():
        if id(w) in seen:
            continue
        seen.add(id(w))
        mean.invoke(lib, obj, w)
        size = len(w.x)
        x, y = Buffer(size, w.offset), Buffer(size, w.offset)
        x.view[:] = w.x
        count = len(w.sizes)
        g = lib.prepare(x.ptr, y.ptr, w.shape(), count, size // 4)
        try:
            hits = offset = 0
            for n, m in w.sizes:
                hits += lib.scale_accepts(mean.address(x.ptr) + offset, n, m)
                offset += 4 * n * m
            require(
                hits == (16 if key == "merged" else w.hits),
                ("scale guard", seed, key, hits),
            )
            poison = w.y.translate(bytes(reversed(range(256))))
            for arm in (*COMPILED, "observed"):
                y.view[:] = poison
                lib.measure(getattr(lib, arm), g, count, 1)
                require(
                    x.view == w.x and y.view == w.y,
                    ("compiled preflight", arm, key, seed),
                )
        finally:
            lib.release(g)
        print("checked", seed, key, "mean", w.hits, "scale", hits, flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cpu", type=int, choices=(14,), default=14)
    p.add_argument(
        "--fixture", type=Path, default=Path(".local/lead/inkling/ink-cpu24")
    )
    how = p.add_mutually_exclusive_group(required=True)
    how.add_argument("--check", action="store_true")
    how.add_argument("--layout", choices=LAYOUTS)
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    require(
        bool(args.out) == bool(args.layout)
        and os.environ.get("OMP_NUM_THREADS") == "1",
        "layout/out/OMP",
    )
    os.sched_setaffinity(0, {args.cpu})
    obj = mean.runtime()
    items = workloads(args.fixture)
    before = files()
    for name in LAYOUTS if args.check else (args.layout,):
        lib = mean.load(name)
        inspect_code(lib, name)
        check(lib, obj, items)
        if args.check:
            continue
        session = Session(args.out, args.cpu, [Path(f"build/{name}.so")], False)
        session.metadata["artifacts"] = before
        session.metadata["gcc"] = command("gcc", "--version").splitlines()[0]
        for seed, case, base, candidate in schedule():
            mean.invoke(
                lib,
                obj,
                items[seed, case],
                (session, name, seed, case, base, candidate),
            )
        require(
            list(session.metadata["runs"])
            == [f"{name}-{c}-{b}-vs-{a}-s{s}" for s, c, b, a in schedule()],
            "schedule",
        )
        require(before == files(), "artifacts changed")
        session.finish(verify=counters)
    if args.check:
        print(
            json.dumps(
                {
                    f"{s}/{k}": [len(w.x) // 4, w.source(), digest(w.y)]
                    for (s, k), w in items.items()
                    if k in ("mixed", "merged")
                },
                sort_keys=True,
            )
        )


if __name__ == "__main__":
    main()
