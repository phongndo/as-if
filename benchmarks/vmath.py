"""Time the correctly rounded vector kernels against SLEEF, libmvec and glibc.

See vmath-plan.md. --check compares every output without timing.

The arms round differently, so their outputs differ. trial.py wants one expected
output for both. Each timed call therefore writes to a private buffer that was
filled with wrong bytes. It must then hold this arm's own frozen output, which for
the kernels is the scalar core's. Only after that comparison the common bytes go to
the harness. The manifest records how many words each library rounds wrongly.
"""

import argparse
import ctypes as ct
import os
import random
import shutil
from array import array
from pathlib import Path

from trial import Buffer, Session, digest

BUILD = Path("build")
FRESH = BUILD / "fresh-vmath"
LIBS = [BUILD / "bench-vmath.so", BUILD / "bench-vmath-alt.so"]
SEEDS = (11, 29, 47)
ISAS = ("avx2", "avx512")
# Function: the half width of its core range, and its baselines.
FUNCTIONS = {
    "tanhf": (5, ("sleef_u10", "sleef_u35", "libmvec", "scalar")),
    "softplusf": (10, ("sleef_u10", "libmvec", "scalar")),
    "cbrtf": (100, ("sleef_u10", "sleef_u35", "libmvec", "scalar")),
    "erff": (4, ("sleef_u10", "libmvec", "scalar")),
    "geluf": (5, ("sleef_u10", "sleef_erfc", "libmvec", "scalar")),
}
# This repository's older vector core exists for AVX-512 only.
EXTRA = {"avx2": (), "avx512": ("core",)}
# Kind of input and length. The first is the primary one.
WORKLOADS = (
    ("normal", 4096),
    ("core", 4096),
    ("small", 4096),
    ("subnormal", 4096),
    ("special", 4096),
    ("normal", 16),
    ("normal", 100),
    ("normal", 1024),
    ("normal", 65536),
)
# NaN, infinity, zero and the largest finite values.
SPECIAL = (
    0x7FC00000, 0xFFC00001, 0x7F800000, 0xFF800000,
    0x00000000, 0x80000000, 0x7F7FFFFF, 0xFF7FFFFF,
)  # fmt: skip


def inputs(function, kind, count, seed):
    rng, width = (
        random.Random(f"{function} {kind} {count} {seed}"),
        FUNCTIONS[function][0],
    )
    if kind in ("subnormal", "special"):
        words = (
            (rng.choice(SPECIAL) for _ in range(count))
            if kind == "special"
            else (rng.getrandbits(32) & 0x807FFFFF for _ in range(count))
        )
        return array("I", words).tobytes()
    draw = {
        "normal": lambda: rng.gauss(0, 1),
        "core": lambda: rng.uniform(-width, width),
        "small": lambda: rng.uniform(-0.1, 0.1),
    }[kind]
    return array("f", (draw() for _ in range(count))).tobytes()


def baselines(function, isa):
    return FUNCTIONS[function][1] + EXTRA[isa]


def bind(path):
    lib = ct.CDLL(str(path.resolve()))
    size, ptr, text = ct.c_size_t, ct.c_void_p, ct.c_char_p
    for isa in ISAS:
        f = getattr(lib, f"vmath_measure_{isa}")
        f.argtypes, f.restype = [text, text, ptr, ptr, size, size, size], ct.c_uint64
    lib.vmath_expected.argtypes = [text, ptr, ptr, size]
    lib.vmath_expected.restype = ct.c_int
    lib.vmath_compare.argtypes = [ptr, ptr, size, ptr]
    lib.vmath_compare.restype = None
    return lib


class Work:
    """One function, input and length. Holds the frozen output of every arm."""

    def __init__(self, lib, isa, function, kind, n, seed):
        self.lib, self.function, self.n = lib, function.encode(), n
        self.rows = max(1, 4096 // n)
        self.count = n * self.rows
        self.time = getattr(lib, f"vmath_measure_{isa}")
        self.name = f"{function}-{isa}-{kind}-{n}x{self.rows}"
        self.x, self.want, self.own, self.dst = (
            Buffer(4 * self.count) for _ in range(4)
        )
        self.x.view[:] = inputs(function, kind, self.count, seed)
        if lib.vmath_expected(self.function, self.want.ptr, self.x.ptr, self.count):
            raise ValueError(f"no scalar {function}")
        self.frozen, self.differences = {}, {}
        for arm in ("kernel", *baselines(function, isa)):
            self.own.clear(0xA5)
            self.call(arm, 1)
            self.frozen[arm] = bytes(self.own.view)
            found = (ct.c_uint64 * 3)()
            lib.vmath_compare(self.want.ptr, self.own.ptr, self.count, found)
            self.differences[arm] = dict(zip(("words", "nan", "steps"), found))
        for arm in ("kernel", *EXTRA[isa]):
            if self.frozen[arm] != self.want.view:
                raise ValueError(f"{self.name}: {arm} differs from the scalar core")

    def call(self, arm, reps):
        t = self.time(
            self.function,
            arm.encode(),
            self.own.ptr,
            self.x.ptr,
            self.n,
            self.rows,
            reps,
        )
        if not t:
            raise ValueError(f"no arm {arm} of {self.name}")
        return t

    def measure(self, arm, reps):
        frozen = self.frozen[arm]
        self.own.view[:] = frozen.translate(bytes(reversed(range(256))))
        elapsed = self.call(arm, reps)
        if self.own.view != frozen:
            raise ValueError(f"{self.name}: {arm} changed its output")
        self.dst.view[:] = self.want.view
        return elapsed


def fresh():
    """Copy each library once per seed. See exact-reduce-v3-plan.md."""
    shutil.rmtree(FRESH, ignore_errors=True)
    FRESH.mkdir()
    copies = {}
    for path in LIBS:
        for seed in SEEDS:
            to = FRESH / f"{path.stem}-s{seed}.so"
            with to.open("xb") as f:
                f.write(path.read_bytes())
                f.flush()
                os.fsync(f.fileno())
            copies[path.stem, seed] = to
    return copies


def main():
    p = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    p.add_argument("--check", action="store_true")
    p.add_argument("--out", type=Path)
    p.add_argument("--cpu", type=int)
    p.add_argument("--exploratory", action="store_true")
    a = p.parse_args()
    if a.check == bool(a.out) or (a.out and a.cpu is None):
        p.error("use --check, or --out with --cpu")
    if "avx512dq" not in Path("/proc/cpuinfo").read_text():
        p.error("needs AVX-512")
    copies, session, total = fresh(), None, {}
    if a.out:
        session = Session(a.out, a.cpu, list(copies.values()), a.exploratory)
        session.metadata["differences"] = {}
        session.metadata["artifacts"] = {
            str(f.relative_to(BUILD)): digest(f.read_bytes())
            for f in sorted((BUILD / "vmath").glob("*.o"))
        }
    for (stem, seed), path in copies.items():
        lib = bind(path)
        for function in FUNCTIONS:
            for isa in ISAS:
                for kind, n in WORKLOADS:
                    w = Work(lib, isa, function, kind, n, seed)
                    if session is None:
                        for arm in ("kernel", *baselines(function, isa)):
                            w.measure(arm, 2)
                            if kind == "core":
                                words, count = total.get((function, isa, arm), (0, 0))
                                words += w.differences[arm]["words"]
                                total[function, isa, arm] = words, count + w.count
                        continue
                    session.metadata["differences"][f"{stem}-{w.name}-s{seed}"] = (
                        w.differences
                    )
                    for base in baselines(function, isa):
                        session.pair(
                            stem, seed, w.name, digest(bytes(w.x.view)), w.want.view, w.dst,
                            base, "kernel", w.measure, units=w.count,
                        )  # fmt: skip
    if session:
        session.finish()
        return
    for (function, isa, arm), (words, count) in total.items():
        print(
            f"{function:10}{isa:8}{arm:11}{words / count:8.2%} of the core inputs misrounded"
        )
    print("every kernel output equals the scalar core, every arm repeats its output")


if __name__ == "__main__":
    main()
