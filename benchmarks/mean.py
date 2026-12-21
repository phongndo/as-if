"""Single-threaded CPU RMSNorm. Compare operators on identical prebuilt descriptors."""

import argparse
import ctypes as ct
import hashlib
import os
import random
import shutil
import struct
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
from typing import TYPE_CHECKING

from paired_evidence import counters
from record import require
from reference_import import references
from trial import Buffer, Session, digest

if TYPE_CHECKING:
    from tests.kernels import square_mean
    from tests.kernels.square_mean_ref import reference
else:
    with references("kernels", "ordered_sq", "square_mean", "square_mean_ref"):
        import square_mean
        from square_mean_ref import reference

BACKEND = "4d3ca8ed63e17340d8bd2364b5819a5e6598d50960b5c801dc86ef382a56e857"
BASE = "458a43fdf8ce14b2a6c1665cc8d044ae7e2f0d08f495a8ac78d7d9367949a78e"
ABI = "b9d78326a718c78caadb2d64663026853f3995587bbce6faf1a35baf1057cbc1"
TRACE = "7c40e6e45f5adc06835ba45abac85a1a81f14e5e7db5cdf14ec91475776999b2"
TAPS = {
    "d0": "248152084b02721680ac8577b578b36ff356daaef394476f3c52e44bb0667343",
    "d1": "20f69aa1ad0b562c2d89520bea2a29a8bedd13ffb3c00979af3580092789444b",
}
DRIVER = "benchmarks/mean.py"
SEEDS = (11, 29, 47)
LAYOUTS = ("mean", "mean-alt")
ARMS = ("serial", "tile8", "tile16", "guarded")
PTR, SIZE = ct.c_void_p, ct.c_size_t
CALL = ct.CFUNCTYPE(None, PTR, PTR)
SOURCES = [
    DRIVER,
    "benchmarks/mean_bench.h",
    "benchmarks/mean.mk",
    "benchmarks/mean_timer.c",
    "benchmarks/mean_operator.c",
    "benchmarks/clock.h",
    "benchmarks/mean-plan.md",
    "benchmarks/trial.py",
    "benchmarks/pairs.py",
    "benchmarks/reference_import.py",
    "benchmarks/paired_evidence.py",
    "benchmarks/record.py",
    "kernels/square_mean.h",
    "tests/kernels/square_mean_ref.py",
    "tests/kernels/ordered_sq.py",
    "tests/kernels/square_mean.py",
]


def schedule():
    for seed in SEEDS:
        for case, bases in (
            ("d0", ("ggml", "serial", "tile8")),
            ("d1", ("ggml", "tile8")),
            ("one", ("ggml", "serial")),
            ("short", ("serial", "tile8", "tile16")),
            ("head", ("serial", "tile8", "tile16")),
            ("wide", ("ggml", "serial", "tile8", "tile16")),
            ("odd", ("serial", "tile8", "tile16")),
            ("cliff", ("ggml", "serial", "tile8")),
            ("stream", ("serial",)),
        ):
            for base in bases:
                yield seed, case, base, "guarded"


@dataclass
class Work:
    sizes: list[tuple[int, int]]
    x: bytes
    y: bytes
    offset: int
    hits: int

    def __post_init__(self):
        require(0 < len(self.sizes) <= 400 and self.offset in (0, 4), "node list")
        require(
            all(0 < n <= 65536 and 0 < m <= 1024 for n, m in self.sizes), "tensor shape"
        )
        require(
            len(self.x) == len(self.y) == 4 * sum(n * m for n, m in self.sizes),
            "stream size",
        )

    def shape(self):
        return b"".join(struct.pack("<II", n, m) for n, m in self.sizes)

    def source(self):
        h = hashlib.sha256(struct.pack("<II", self.offset, len(self.sizes)))
        h.update(self.shape())
        h.update(self.x)
        return h.hexdigest()


def answer(x, n):
    rows = struct.iter_unpack(f"<{n}I", x)
    return b"".join(struct.pack(f"<{n}I", *reference(row)[2]) for row in rows)


def capture(root, step):
    log = (root / "trace.log").read_bytes()
    table = (root / f"tap-{step}.rms").read_bytes()
    require(
        digest(log) == TRACE and digest(table) == TAPS[step], "Apple RMSNorm capture"
    )
    off = 0
    sizes, inputs, outputs = [], [], []
    for line in log.decode("ascii").splitlines():
        if not line.startswith(f"rms tap-{step} "):
            continue
        f = line.split()
        require(
            int(f[2]) == len(sizes) and f[5] == f[7] == "CPU" and f[12] == "358637bd",
            "capture row",
        )
        n, m = int(f[9]), int(f[10])
        count = 4 * n * m
        x, y = table[off : off + count], table[off + count : off + 2 * count]
        require(answer(x, n) == y, f"integer oracle {step} {len(sizes)}")
        off += 2 * count
        inputs.append(x)
        outputs.append(y)
        sizes.append((n, m))
    require(
        off == len(table)
        and Counter(sizes) == {(2304, 1): 256, (2304, 2): 96, (128, 8): 48},
        "capture coverage",
    )
    return Work(sizes, b"".join(inputs), b"".join(outputs), 0, 832)


def synthetic(case, seed):
    n, m, copies = {
        "one": (2304, 1, 1),
        "short": (32, 128, 1),
        "head": (128, 128, 1),
        "wide": (2304, 128, 1),
        "odd": (2309, 131, 1),
        "cliff": (2304, 16, 1),
        "stream": (4096, 512, 5),
    }[case]
    rng = random.Random(f"{seed}:{case}")
    rows, results = [], []
    # The streaming input cycles 64 rows with a different phase per
    # descriptor. All copies occupy distinct storage.
    for _ in range(min(64, m) if case == "stream" else m):
        if case == "cliff":
            row = [w ^ (rng.getrandbits(1) << 31) for w in square_mean.boundary(n)]
        else:
            row = [
                rng.randrange(115 << 23, 129 << 23) | (rng.getrandbits(1) << 31)
                for _ in range(n)
            ]
        data = struct.pack(f"<{n}I", *row)
        rows.append(data)
        results.append(answer(data, n))

    def pack(values):
        return b"".join(
            values[(i + j) % len(values)] for i in range(copies) for j in range(m)
        )

    return Work(
        [(n, m)] * copies,
        pack(rows),
        pack(results),
        4 if case == "odd" else 0,
        0 if case == "cliff" else m * copies,
    )


def workloads(root):
    cases = {}
    for step in TAPS:
        job = capture(root, step)
        for seed in SEEDS:
            cases[seed, step] = job
    for seed, name, _, _ in schedule():
        if (seed, name) not in cases:
            cases[seed, name] = synthetic(name, seed)
    return cases


def artifacts():
    paths = SOURCES + [f"build/mean-{arm}.o" for arm in ("timer", *ARMS)]
    abi = digest(Path("build/mean-abi/ggml.h").read_bytes())
    require(abi == ABI, "ggml.h changed")
    return {p: digest(Path(p).read_bytes()) for p in paths} | {
        "ggml.h": abi,
        "libggml-cpu-zen4.so": BACKEND,
        "libggml-base.so": BASE,
        "trace": TRACE,
        **TAPS,
    }


def runtime():
    name = shutil.which("llama-cli")
    if not name:
        raise ValueError("need the pinned llama.cpp CPU installation")
    d = Path(name).resolve().parent
    cpu = (d / "libggml-cpu-zen4.so").resolve(strict=True)
    base = (d.parent / "lib/libggml-base.so").resolve(strict=True)
    require(
        digest(cpu.read_bytes()) == BACKEND and digest(base.read_bytes()) == BASE,
        "CPU library identity",
    )
    obj = ct.CDLL(str(cpu))
    obj.ggml_cpu_init.argtypes = []
    obj.ggml_cpu_init.restype = None
    obj.ggml_cpu_init()
    mapped = {
        Path(line.split()[-1])
        for line in Path("/proc/self/maps").read_text().splitlines()
        if "/libggml-base.so" in line or "/libggml-cpu-" in line
    }
    require(mapped == {cpu, base}, "unexpected loaded library")
    return obj


def address(ptr):
    value = ct.cast(ptr, PTR).value
    if value is None:
        raise ValueError("null benchmark pointer")
    return value


def load(name):
    path = Path("build") / (name + ".so")
    lib = ct.CDLL(str(path.resolve(strict=True)))
    lib.prepare.argtypes = [PTR, PTR, PTR, SIZE, SIZE]
    lib.prepare.restype = PTR
    lib.release.argtypes = [PTR]
    lib.release.restype = None
    lib.measure.argtypes = [PTR, PTR, SIZE, SIZE]
    lib.measure.restype = ct.c_uint64
    lib.accepted.argtypes = [PTR, SIZE, SIZE]
    lib.accepted.restype = SIZE
    addresses = [address(getattr(lib, arm)) for arm in ARMS]
    require(
        len(set(addresses)) == len(ARMS)
        and addresses == sorted(addresses, reverse=name.endswith("-alt")),
        "link order",
    )
    return lib


def confirm_order(lib, g, count):
    # Timed kernels may write the correct bytes once and omit later
    # repeats. Validate both loops on the same function-pointer timer.
    visited = []

    def observe(_params, dst):
        visited.append(dst)

    calls = CALL(observe)
    expected = [g + 336 + 672 * j for j in range(count)]
    for reps in (1, 2, 7):
        visited.clear()
        lib.measure(calls, g, count, reps)
        require(
            visited == expected * reps, "timer dropped, reordered or repeated a node"
        )


def invoke(lib, obj, work, pair=None):
    count, words = len(work.sizes), len(work.x) // 4
    x = Buffer(4 * words, work.offset)
    y = Buffer(4 * words, work.offset)
    x.view[:] = work.x
    shape = work.shape()
    g = lib.prepare(x.ptr, y.ptr, shape, count, words)

    def call(arm, reps):
        op = obj.ggml_compute_forward_rms_norm if arm == "ggml" else getattr(lib, arm)
        return lib.measure(op, g, count, reps)

    try:
        if pair is None:
            confirm_order(lib, g, count)
            offset = 0
            hits = 0
            for n, m in work.sizes:
                hits += lib.accepted(address(x.ptr) + offset, n, m)
                offset += 4 * n * m
            require(hits == work.hits, ("guard count", hits, work.hits))
            poison = work.y.translate(bytes(reversed(range(256))))
            for arm in ("ggml", *ARMS):
                y.view[:] = poison
                call(arm, 1)
                if y.view != work.y:
                    i = next(
                        j
                        for j in range(0, len(work.y), 4)
                        if y.view[j : j + 4] != work.y[j : j + 4]
                    )
                    raise ValueError(
                        (
                            "preflight",
                            arm,
                            i,
                            y.view[i : i + 4].hex(),
                            work.y[i : i + 4].hex(),
                        )
                    )
                require(x.view == work.x, f"{arm} changed its input")
        else:
            session, name, seed, case, base, candidate = pair
            session.pair(
                name,
                seed,
                case,
                work.source(),
                work.y,
                y,
                base,
                candidate,
                call,
                units=words,
            )
        require(x.view == work.x, "input changed")
    finally:
        lib.release(g)


def check(lib, obj, cases):
    seen = set()
    for (seed, name), work in cases.items():
        if id(work) not in seen:
            invoke(lib, obj, work)
            print("checked", seed, name, work.hits, flush=True)
        seen.add(id(work))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cpu", type=int, choices=(14,), default=14)
    parser.add_argument(
        "--fixture", type=Path, default=Path(".local/lead/inkling/ink-cpu24")
    )
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--check", action="store_true")
    group.add_argument("--layout", choices=LAYOUTS)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    require(
        bool(args.out) == bool(args.layout)
        and os.environ.get("OMP_NUM_THREADS") == "1",
        "layout, out or OMP",
    )
    os.sched_setaffinity(0, {args.cpu})
    obj = runtime()
    libs = {name: load(name) for name in LAYOUTS}
    cases = workloads(args.fixture)
    if args.check:
        for lib in libs.values():
            check(lib, obj, cases)
        return
    name = args.layout
    lib = libs[name]
    before = artifacts()
    check(lib, obj, cases)
    session = Session(args.out, args.cpu, [Path(f"build/{name}.so")], False)
    session.metadata["artifacts"] = before
    for seed, case, base, candidate in schedule():
        invoke(
            lib, obj, cases[seed, case], (session, name, seed, case, base, candidate)
        )
    require(
        list(session.metadata["runs"])
        == [f"{name}-{c}-{b}-vs-{a}-s{s}" for s, c, b, a in schedule()],
        "run schedule",
    )
    require(before == artifacts(), "source or object drift")
    session.finish(verify=counters)


if __name__ == "__main__":
    main()
