"""Paired trials for host-equivalent and directly rounded exponential arrays."""

import argparse
import ctypes as ct
import json
import mmap
import os
import random
import re
import struct
import subprocess
from pathlib import Path

import exp_build as build
import rows_reference as fp
from paired_evidence import counters
from record import digest, require
from trial import Buffer, Session, command

SEEDS = (11, 29, 47)
CASES = ("compact", "short", "offset", "d0", "d1", "stress", "stream")
IDS = {
    "d0": "82831013a379ef60d689852df618f0d5c164f71343827fc98737ea4b45771070",
    "d1": "07a6750fb74ca0df404f3da0c98905e66f0e1340c7fa4f4c641cba674c286c6f",
}
FIXTURE = Path(".local/lead/inkling/ink-cpu24")
CALL = ct.CFUNCTYPE(None, ct.c_void_p, ct.c_void_p, ct.c_size_t)
LIBM = ct.CDLL("libm.so.6")
LIBM.expf.argtypes = (ct.c_float,)
LIBM.expf.restype = ct.c_float


def pairs(case):
    yield "host", "fma8"
    yield "wide8", "rn8x8"
    if case != "stream":
        yield "core", "rn8x8"
        yield "old16", "rn8x8"
        yield "host", "fma4"
        yield "wide4", "rn4x2"
    if case in ("compact", "d0"):
        for b in ("via64", "rn8x1", "rn8x2", "rn8x4", "rn8x16", "rn8x32"):
            yield b, "rn8x8"
        yield "rn4x1", "rn4x2"
        yield "rn4x8", "rn4x2"
        yield "mvec8", "mvec16"


def schedule():
    for seed in SEEDS:
        for case in CASES:
            for a, b in pairs(case):
                yield seed, case, a, b


def contract(name):
    if name in ("host", "fma4", "fma8"):
        return "host"
    return "relaxed" if name.startswith("mvec") else "rn"


class Truth:
    def __init__(self):
        self.maps = {}

    def __call__(self, u):
        a = u & 0x7FFFFFFF
        if a > 0x7F800000:
            return u | 0x400000
        if a >= 0x43000000:
            return 0 if u >> 31 else 0x7F800000
        if a < 0x32800000:
            return 0x3F800000
        key = u & 0xFF800000
        if key not in self.maps:
            with (build.TRUTH / f"{key:08x}.u32").open("rb") as f:
                self.maps[key] = mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ)
        return struct.unpack_from("<I", self.maps[key], 4 * (u - key))[0]

    def close(self):
        for view in self.maps.values():
            view.close()


def fixture(case, seed, home):
    rng = random.Random(f"expf/{seed}/{case}")
    if case in IDS:
        raw = (home / f"plain-{case}.f32").read_bytes()
        require(len(raw) == 200058 * 4 and digest(raw) == IDS[case], "logit identity")
        logits = list(map(fp.integer, memoryview(raw).cast("I")))
        peak = max(logits)
        return fp.packed([fp.rn(x - peak) for x in logits] + [0xFF800000] * 6)
    if case == "stress":
        edge = [
            0,
            1,
            0x7FFFFF,
            0x800000,
            0x33000000,
            0x42B17217,
            0x42B17218,
            0x42B17219,
            0x42AEAC50,
            0x42CFF1B4,
            0x42CFF1B5,
            0x7F7FFFFF,
            0x7F800000,
            0x7F800001,
            0x7FC00042,
            0x7FFFFFFF,
        ]
        words = [i | sign for sign in (0, 1 << 31) for i in edge]
        for row in (build.TEST / "sites.txt").read_text().splitlines()[1:]:
            words.append(int(row.split()[2], 16))
        words.extend((0x4202422F, 0xC27C65D9, 0xBE000000, 0xBE3C5000))
        x = (words * 32)[:4096]
        require(len(x) == 4096, "stress")
        rng.shuffle(x)
        return fp.packed(x)
    n = {"compact": 4096, "short": 16, "offset": 4112, "stream": 65536}[case]
    return struct.pack(
        f"<{n}f", *(-(rng.getrandbits(24) + 1) * 2**-20 for _ in range(n))
    )


def materialize(case, x, truth):
    words = memoryview(x).cast("I")
    correct = fp.packed([truth(u) for u in words])
    host = struct.pack(
        f"<{len(words)}f", *(LIBM.expf(v) for v in memoryview(x).cast("f"))
    )
    repeats = 160 if case == "stream" else 1
    return x * repeats, {"rn": correct * repeats, "host": host * repeats}


def pointer(fn):
    return ct.cast(fn, ct.c_void_p).value


def assembly(path, name):
    return command(
        "llvm-objdump",
        "--no-show-raw-insn",
        "-d",
        "--disassemble-symbols=" + name,
        str(path),
    )


def load(layout):
    path = build.BIN / f"{layout}.so"
    lib = ct.CDLL(str(path))
    lib.exp_measure.restype = ct.c_uint64
    lib.exp_measure.argtypes = (
        CALL,
        ct.c_void_p,
        ct.c_void_p,
        ct.c_size_t,
        ct.c_size_t,
    )
    code = assembly(path, "exp_measure")
    sections = code.split("<clock_gettime@plt>")
    require(len(sections) == 3, "clock sites")
    inner = sections[1]
    require(
        len(re.findall(r"\bcallq\s+\*%", inner)) == 1
        and re.search(
            r"callq\s+\*%.*?\bjne\s+0x[0-9a-f]+ <exp_measure\+", inner, re.DOTALL
        ),
        "missing repeated array calls",
    )
    symbols = {}
    for row in command("llvm-nm", "--defined-only", str(path)).splitlines():
        a, _, key = row.split()
        symbols[key] = int(a, 16)
    start = pointer(lib.exp_measure)
    require(start is not None, "timer")
    ops = {}
    for name in sorted({v for _, _, a, b in schedule() for v in (a, b)}):
        symbol = "run_" + name
        ops[name] = CALL((symbol, lib))
        require(
            pointer(ops[name]) == start + symbols[symbol] - symbols["exp_measure"],
            f"wrong function address {name}",
        )
    require(len({pointer(fn) for fn in ops.values()}) == len(ops), "aliased arms")
    for arm, callee in (
        ("host", "expf@plt"),
        ("via64", "exp@plt"),
        ("core", "cr_expf"),
        ("wide4", "_ZGVdN4v_exp@plt"),
        ("wide8", "_ZGVeN8v_exp@plt"),
        ("mvec8", "_ZGVdN8v_expf@plt"),
        ("mvec16", "_ZGVeN16v_expf@plt"),
    ):
        require(f"<{callee}>" in assembly(path, "run_" + arm), f"lost {callee}")
    for arm in ("rn8x8", "fma8"):
        code = assembly(path, "run_" + arm)
        require(
            "vperm" in code
            and "vfm" in code
            and "vcvtpd2ps" in code
            and "callq" not in code
            and "gather" not in code,
            arm,
        )
    x, y = Buffer(64), Buffer(64)
    calls = []

    def count(a, b, n):
        calls.append((a, b, n))

    for reps in (1, 2, 7):
        calls.clear()
        lib.exp_measure(CALL(count), x.ptr, y.ptr, 16, reps)
        require(calls == [(x.ptr.value, y.ptr.value, 16)] * reps, "wrong call count")
    return lib, ops


REFERENCE = Path("benchmarks/exp-reference.json")
SOURCES = (
    "benchmarks/exp-plan.md",
    "benchmarks/exp_trial.py",
    "benchmarks/trial.py",
    "benchmarks/pairs.py",
    "benchmarks/record.py",
    "benchmarks/paired_evidence.py",
    "benchmarks/rows_reference.py",
    "benchmarks/reference_import.py",
    "tests/kernels/square_mean_ref.py",
    "tests/kernels/expf/sites.txt",
    str(build.NATIVE),
)


def artifacts():
    data = json.loads(build.NATIVE.read_bytes())
    info = build.identity()
    require(build.report(info) == data, "native preflight or inputs changed")
    return {
        **info["sources"],
        **info["images"],
        **info["libraries"],
        "core.c": build.CORE,
        **{s: build.file_hash(s) for s in SOURCES},
    }


class Work:
    def __init__(self, case, tile, truth):
        x, self.expected = materialize(case, tile, truth)
        self.n = len(x) // 4
        self.source = digest(x)
        offset = 4 if case == "offset" else 0
        self.x, self.y = (Buffer(len(x), offset) for _ in range(2))
        self.x.view[:] = x
        self.arms = sorted({op for a, b in pairs(case) for op in (a, b)})
        self.case = case

    def check(self, lib, ops):
        for op in self.arms:
            key = contract(op)
            self.y.clear(0xA5)
            self.invoke(lib, ops, op, 1)
            actual = bytes(self.y.view)
            if key == "relaxed" and key not in self.expected:
                self.expected[key] = actual
            if actual != self.expected[key]:
                pos = next(
                    i // 4
                    for i, (p, q) in enumerate(
                        zip(actual, self.expected[key], strict=True)
                    )
                    if p != q
                )
                raise ValueError(f"{self.case} {op} mismatch at word {pos}")
            require(
                digest(self.x.view) == self.source, f"modified input {self.case} {op}"
            )
        return {
            "n": self.n,
            "input": self.source,
            **{k: digest(b) for k, b in self.expected.items()},
        }

    def invoke(self, lib, ops, name, reps):
        return lib.exp_measure(ops[name], self.x.ptr, self.y.ptr, self.n, reps)


def prepare(root):
    subprocess.run(
        ["python3", "-BO", build.TEST / "generate.py", "--verify"], check=True
    )
    truth = Truth()
    try:
        items = {}
        for seed in SEEDS:
            for case in CASES:
                if case in IDS and seed != SEEDS[0]:
                    items[seed, case] = items[SEEDS[0], case]
                else:
                    items[seed, case] = Work(case, fixture(case, seed, root), truth)
        return items
    finally:
        truth.close()


def preflight(work, lib, ops):
    data = {f"{s}/{c}": item.check(lib, ops) for (s, c), item in work.items()}
    return (json.dumps(data, sort_keys=True, indent=2) + "\n").encode()


def session(args, arms, work, before):
    name = args.layout
    lib, ops = arms
    session = Session(args.out, 14, [build.BIN / f"{name}.so"], False)
    session.metadata["artifacts"] = {
        **before,
        str(REFERENCE): build.file_hash(REFERENCE),
    }
    session.metadata["gcc"] = command("gcc", "--version").splitlines()[0]
    for seed, case, a, b in schedule():
        w = work[seed, case]
        key = contract(a)
        require(key == contract(b), "different contracts")

        def measure(arm, reps, task=w):
            return task.invoke(lib, ops, arm, reps)

        session.pair(
            name, seed, case, w.source, w.expected[key], w.y, a, b, measure, units=w.n
        )
        require(digest(w.x.view) == w.source, "timed input changed")
    require(
        list(session.metadata["runs"])
        == [f"{name}-{c}-{a}-vs-{b}-s{s}" for s, c, a, b in schedule()],
        "order",
    )
    require(
        artifacts() == before
        and build.file_hash(REFERENCE) == session.metadata["artifacts"][str(REFERENCE)],
        "artifacts changed during timing",
    )
    session.finish(verify=counters)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fixture", type=Path, default=FIXTURE)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--check", action="store_true")
    action.add_argument("--layout", choices=build.LAYOUTS)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    require(args.check or args.out is not None, "missing output")
    os.sched_setaffinity(0, {14})
    before = artifacts()
    work = prepare(args.fixture)
    report = None
    for name in build.LAYOUTS if args.check else (args.layout,):
        arms = load(name)
        data = preflight(work, *arms)
        if report is None:
            report = data
        require(data == report and before == artifacts(), "inconsistent preflight")
        print("Verified", name, digest(data), flush=True)
        if not args.check:
            require(data == REFERENCE.read_bytes(), "different references")
            session(args, arms, work, before)
    if args.check:
        if REFERENCE.exists():
            require(REFERENCE.read_bytes() == report, "different references")
        if args.out:
            with args.out.open("xb") as f:
                f.write(report)


if __name__ == "__main__":
    main()
