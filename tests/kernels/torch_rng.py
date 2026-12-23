"""Compare the block random kernels with those of the unmodified PyTorch wheel.

calls    runs drawn sequences of calls with both kernels and compares every byte and the generator state,
         then crafted draws at the limits, which random ones do not reach, normal_ without finite
         arguments, and restored states whose two counters do not fit together.
inputs   runs all 2^24 values of a 24-bit draw through crafted generator states.
defects  plants an error in the patched headers, one at a time. The first two must catch each.

Run with the Python of the wheel, after benchmarks/pytorch/build-rng.sh:
  build/torch-rng/venv/bin/python -B tests/kernels/torch_rng.py calls
"""

import argparse
import hashlib
import importlib.util
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import numpy as np  # ty: ignore[import-not-found]
import torch  # ty: ignore[import-not-found]

ROOT = Path(__file__).resolve().parents[2]
BUILD = Path(os.environ.get("OUT", "build/torch-rng")).resolve()
FLOATS = [torch.float32, torch.float64, torch.bfloat16, torch.float16]
INTS = [torch.int64, torch.int32, torch.int16, torch.int8, torch.uint8, torch.bool]
EXACT = {torch.float32: 24, torch.float64: 53, torch.bfloat16: 8, torch.float16: 11}
BLOCKS = "ATen/native/cpu/BlockRandom.h"
# On AVX-512 the wheel runs its AVX2 kernels, so those are the reference there.
CAPABILITIES = ("DEFAULT", "AVX2", "AVX512")[
    : {"AVX2": 2, "AVX512": 3}.get(torch.backends.cpu.get_cpu_capability(), 1)
]
TEMPLATES = "ATen/native/cpu/DistributionTemplates.h"
# Two threads and a jump on almost every call, however small
FORCED = "-DATEN_RANDOM_GRAIN=512 -DATEN_RANDOM_JUMP=1"
# Name, header, text, replacement, build with FORCED
DEFECTS = (
    ("the last state word uses another word", BLOCKS, "  p[N - 1] = p[M - 1] ^ twist(p[N - 1], p[0]);",
     "  p[N - 1] = p[M - 1] ^ twist(p[N - 1], p[1]);", False),
    ("a refresh one word early", BLOCKS, "  if (d.left_ == 1) {", "  if (d.left_ <= 2) {", False),
    ("the cursor off by one after a refresh", BLOCKS, "d.left_ = MERSENNE_STATE_N + 1;\n", "d.left_ = MERSENNE_STATE_N;\n", False),
    ("the cursor lags a word", BLOCKS, "    take(d, k);", "    take(d, k - 1);", False),
    ("a pair across a refresh loses a word", BLOCKS, "      v[0] = next64(d);", "      next32(d);\n      v[0] = next64(d);", False),
    ("the second word is the high half", BLOCKS, "      v[i] = (x << 32) | (x >> 32);", "      v[i] = x;", False),
    ("no clamp", BLOCKS, "return value == to_scalar ? from_scalar : value;", "return value;", False),
    ("the last 16 normals are not drawn again", TEMPLATES, "  if (size % 16 != 0) { // Recompute the last 16 values.\n    alignas",
     "  if (false) {\n    alignas", False),
    ("the rest is not drawn before them", TEMPLATES, "      uniform.row(state, buf, size % 16);", "", False),
    ("the multiplier of the remainder is one too small", BLOCKS, "<< 32) / d + 1);", "<< 32) / d);", False),
    ("two words only above 2^28", BLOCKS, "range >= 1ULL << 28;", "range > 1ULL << 28;", False),
    ("the limit of bernoulli rounds down", BLOCKS, "std::ceil(p * 0x1p53)", "std::floor(p * 0x1p53)", False),
    ("a thread starts one word late", BLOCKS, "discard(part, from * per);", "discard(part, from * per + (t == 1));", True),
    ("the state after the first part", BLOCKS, "      if (to == n) {", "      if (from == 0) {", True),
    ("a jump one block too far", BLOCKS, "jump(d, refreshes - 1);", "jump(d, refreshes);", True),
    ("a wrong characteristic polynomial", BLOCKS, "    p[0] ^= MATRIX_A >> 31;", "    p[0] ^= 0;", True),
    ("the AVX-512 cosine takes its sign from the next octant", TEMPLATES, "imm4 = _mm512_sub_epi32(imm4, ki(2));",
     "imm4 = _mm512_sub_epi32(imm4, ki(0));", False),
    ("another last coefficient of the AVX-512 logarithm", TEMPLATES, "3.3333331174E-1f", "3.3333334327E-1f", False),
    ("arguments that are not finite take the blocks", TEMPLATES, "        if (std::isfinite(static_cast<opmath_t>(mean)) && ",
     "        if (true || ", False),
    ("a place inside the block computed from left", BLOCKS, "  if (refreshes == 0) {", "  if (false) {", True),
)  # fmt: skip


def load(path):
    spec = importlib.util.spec_from_file_location("rng", path)
    if spec is None or spec.loader is None:
        raise ValueError(path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def words(t):
    return t.contiguous().view(-1).view(torch.uint8)


class Draw:
    """Random calls: function, type, range, size and memory layout."""

    def __init__(self, seed):
        self.r = np.random.default_rng(seed)

    def below(self, n):
        return int(self.r.integers(n))

    def between(self, low, high):
        return int(self.r.integers(low, high))

    def normal(self):
        return float(self.r.standard_normal())

    def size(self):
        kind = self.below(10)
        if kind < 3:
            return self.below(40)
        if kind < 6:  # around the ends of the generator's and the kernel's blocks
            block = (16, 312, 624, 2048)[self.below(4)]
            return max(0, self.between(1, 9) * block + self.between(-2, 3))
        return self.between(1, 5000 if kind < 9 else 60000)

    def layout(self, n):
        """The shape of a buffer and a view of it: whole, offset, strided, transposed, narrow, permuted."""
        kind = self.below(8)
        if kind <= 2:
            return (n,), lambda b: b
        if kind == 3:
            o = self.between(1, 9)
            return (n + o + 3,), lambda b: b[o : o + n]
        if kind == 4:
            s = self.between(2, 5)
            return (n * s + 1,), lambda b: b[1::s] if n else b[:0]
        rows = self.between(1, 40)
        if kind == 5:
            return (rows, n // rows + 1), lambda b: b.t()
        if kind == 6:
            return (rows, n // rows + 4), lambda b: b[:, 1:-2]
        a, c = self.between(1, 6), self.between(1, 8)
        return (a, c, n // (a * c) + 2), lambda b: b.permute(2, 0, 1)[:-1]

    def interval(self, dtype):
        info, kind = torch.finfo(dtype), self.below(9)
        top = min(info.max, 1e308)
        if kind <= 1:
            return 0.0, 1.0
        if kind == 2:
            b = abs(self.normal())
            return -b, b
        if kind == 3:  # subnormal
            return 0.0, info.tiny * float(self.r.random()) * 4
        if kind == 4:  # empty
            x = self.normal() * 10.0 ** self.between(-3, 4)
            return x, x
        if kind == 5:
            return -top / 2.0, top / 2.0
        if kind == 6:  # few values, so results round up to the end and are clamped
            x = float(self.between(1, 5))
            return x, x + float(self.between(1, 6)) * info.eps
        if kind == 7:
            x, y = sorted((self.normal(), self.normal()))
            return x, y
        return -abs(self.normal()) * info.tiny, 0.0

    def integers(self, dtype):
        if dtype.is_floating_point:
            low, high = (
                -(2 ** min(torch.finfo(dtype).bits // 2 - 2, 20)),
                2 ** EXACT[dtype],
            )
        elif dtype == torch.bool:
            low, high = 0, 1
        else:
            low, high = torch.iinfo(dtype).min, torch.iinfo(dtype).max
        width = high - low
        span = self.below(2**62) % 2 ** (self.below(max(1, width.bit_length())) + 1)
        span = max(1, min(width, span + self.below(2)))
        if (
            self.below(10) == 0 and width > 2**28 + 1
        ):  # one word per number below 2^28, else two
            span = 2**28 + self.between(-1, 2)
        base = low if self.below(5) == 0 else min(0, high - span)
        if self.below(3) == 0 and high - span > low:
            base = max(low, min(high - span, self.between(-1000, 1000)))
        return base, base + span

    def call(self):
        kind = self.below(8)
        dtype = (FLOATS if kind <= 3 else FLOATS + INTS)[
            self.below(4 if kind <= 3 else 10)
        ]
        if kind <= 1:
            a, b = self.interval(dtype)
            return (
                dtype,
                f"uniform_({a!r}, {b!r})",
                lambda x, g: x.uniform_(a, b, generator=g),
            )
        if kind <= 3:
            a, b = (0.0, 1.0) if self.below(2) else (self.normal(), abs(self.normal()))
            return (
                dtype,
                f"normal_({a!r}, {b!r})",
                lambda x, g: x.normal_(a, b, generator=g),
            )
        if kind == 4:
            return dtype, "random_()", lambda x, g: x.random_(generator=g)
        if kind <= 6:
            a, b = self.integers(dtype)
            return (
                dtype,
                f"random_({a}, {b})",
                lambda x, g: x.random_(a, b, generator=g),
            )
        a = (0.0, 1.0, 0.5, 0.1, float(self.r.random()))[self.below(5)]
        return dtype, f"bernoulli_({a!r})", lambda x, g: x.bernoulli_(a, generator=g)

    def plan(self, large):
        steps = []
        for _ in range(self.between(1, 8)):
            if large:
                n = self.between(10**6, 10**7)
                shape, view = (n,), lambda b: b
            else:
                shape, view = self.layout(self.size())
            steps.append((*self.call(), shape, view))
        return steps


def run(module, kernels, state, plan):
    """The whole buffer and the generator state after each call."""
    module.use(kernels)
    g = torch.Generator()
    g.set_state(state)
    for dtype, _, call, shape, view in plan:
        buffer = torch.full(shape, 1, dtype=dtype)
        call(view(buffer), g)
        yield words(buffer), g.get_state()


def calls(module, capability, seed, trials, large, seconds, threads=1):
    torch.set_num_threads(threads)
    draw, begin, count, numbers = Draw(seed), time.monotonic(), 0, 0
    for trial in range(trials):
        g = torch.Generator()
        g.manual_seed(draw.below(2**62))
        if draw.below(3):  # start inside a block
            torch.empty(draw.between(1, 1300), dtype=torch.int32).random_(generator=g)
        plan = draw.plan(trial < large)
        both = (
            run(module, f"{k}-{capability}", g.get_state(), plan)
            for k in ("stock", "block")
        )
        for step, want, got in zip(plan, *map(list, both), strict=True):
            count, numbers = count + 1, numbers + want[0].numel() // step[0].itemsize
            if not (torch.equal(want[0], got[0]) and torch.equal(want[1], got[1])):
                bad = int((want[0] != got[0]).sum())
                print(f"  {step[1]} {step[0]} {step[3]} in plan {trial}: {bad} bytes differ, "
                      f"state equal: {torch.equal(want[1], got[1])}")  # fmt: skip
                return False
        if time.monotonic() - begin > seconds:
            break
    print(
        f"  {capability}: {trial + 1} plans, {count} calls, {numbers} numbers and all states equal, {threads} threads"
    )
    return True


def untemper(y):
    y = y ^ (y >> np.uint32(18))
    y = y ^ ((y << np.uint32(15)) & np.uint32(0xEFC60000))
    x = y
    for _ in range(4):
        x = y ^ ((x << np.uint32(7)) & np.uint32(0x9D2C5680))
    y = x
    for _ in range(2):
        x = y ^ (x >> np.uint32(11))
    return x


def place(state, left, index):
    """Sets the counters of CPUGeneratorImplStateLegacy: the words left, plus one, and the next word."""
    state[..., 8:12] = np.frombuffer(np.int32(left).tobytes(), np.uint8)
    state[..., 16:24] = np.frombuffer(np.uint64(index).tobytes(), np.uint8)


def crafted(draws, r):
    """Generator states whose next 608 outputs are the rows of draws, a uint32 array."""
    state = np.tile(torch.Generator().get_state().numpy(), (len(draws), 1))
    place(state, 624, 1)
    full = np.zeros((len(draws), 624), np.uint64)
    full[:, 1:609] = untemper(draws)
    full[:, 609:] = r.integers(0, 2**32, (len(draws), 15))
    state[:, 24 : 24 + 8 * 624] = full.view(np.uint8).reshape(len(draws), -1)
    return torch.from_numpy(state)


def edges(module, capability, seed=7, trials=1500):
    """Draws beside the limit of bernoulli_, the ends of a double and the multiples of a divisor."""
    torch.set_num_threads(1)
    r = np.random.default_rng(seed)
    top, few = 2**53, np.array([-2, -1, 0, 1, 2])
    for trial in range(trials):
        wide = trial % 3 < 2
        if trial % 3 == 0:
            p = float(r.random() * 2.0 ** -r.integers(0, 60))
            middle = int(p * 2.0**53)
            name, call = (
                f"bernoulli_({p!r})",
                lambda x, g, p=p: x.bernoulli_(p, generator=g),
            )
        elif trial % 3 == 1:
            low, high = sorted(r.standard_normal(2) * 10.0 ** r.integers(-300, 300))
            if trial % 2:  # few values, so some round up to the end
                high = (
                    np.nextafter(low, np.inf)
                    if trial % 4 == 1
                    else low + abs(low) * 1e-15
                )
            middle = 2 ** int(r.integers(0, 54))
            name = f"uniform_({low!r}, {high!r})"
            call = lambda x, g, a=low, b=high: x.uniform_(a, b, generator=g)
        else:
            d = int(r.integers(1, 2 ** r.integers(1, 29)))
            name, call = (
                f"random_(0, {d})",
                lambda x, g, d=d: x.random_(0, d, generator=g),
            )
        if wide:
            values = np.concatenate([middle + few, few % top, r.integers(0, top, 6)])
            m = np.clip(r.choice(values, 304), 0, top - 1).astype(np.uint64)
            near = m | (r.integers(0, 2**11, 304, dtype=np.uint64) << np.uint64(53))
            draws = np.stack([near >> np.uint64(32), near & np.uint64(0xFFFFFFFF)], 1)
            draws, count = draws.reshape(1, 608).astype(np.uint32), 304
        else:
            values = r.integers(0, 2**32 // d + 1, 608) * d + r.choice(few, 608)
            values[::4] = (2**32 // d) * d + r.choice(few, 152)
            draws, count = np.clip(values, 0, 2**32 - 1).astype(np.uint32)[None], 608
        dtype = torch.int64 if not wide else torch.float64
        state, out = crafted(draws, r)[0], []
        for kernels in ("stock", "block"):
            module.use(f"{kernels}-{capability}")
            x, g = torch.empty(count, dtype=dtype), torch.Generator()
            g.set_state(state)
            call(x, g)
            out.append((words(x), g.get_state()))
        if not all(map(torch.equal, *out)):
            print(
                f"  {name}: {int((out[0][0] != out[1][0]).sum())} bytes differ on crafted draws"
            )
            return False
    print(f"  {capability}: {trials} crafted states equal")
    return True


def infinite(module, capability, threads):
    """normal_ with arguments that are not finite, or so large that results are not."""
    torch.set_num_threads(threads)
    nan, inf = float("nan"), float("inf")
    for mean, std in (
        *((nan, 1), (-nan, 1), (nan, 0), (nan, inf), (0, inf), (inf, 1), (inf, inf)),
        *((-inf, inf), (1e300, 1), (1e300, 1e300), (3e38, 3e38), (-3e38, 1e38)),
    ):
        for dtype in FLOATS:
            for size in (1, 15, 16, 17, 32, 33, 100, 2064, 5000):
                out = []
                for kernels in ("stock", "block"):
                    module.use(f"{kernels}-{capability}")
                    x, g = torch.empty(size, dtype=dtype), torch.Generator()
                    x.normal_(mean, std, generator=g.manual_seed(size))
                    out.append((words(x), g.get_state()))
                if not all(map(torch.equal, *out)):
                    bad = int((out[0][0] != out[1][0]).sum())
                    print(
                        f"  normal_({mean}, {std}) {dtype} ({size},): {bad} bytes differ"
                    )
                    return False
    print(
        f"  {capability}: normal_ equal for 12 pairs of arguments that are not finite or huge"
    )
    return True


def restored(module, capability, threads, seed=9, trials=2000):
    """States from set_state whose next word is not where the number of words left says, inside the array."""
    torch.set_num_threads(threads)
    draw = Draw(seed)
    for trial in range(trials):
        left = draw.between(500, 624) if draw.below(2) else draw.between(1, 624)
        state = torch.Generator().manual_seed(trial).get_state()
        place(state.numpy(), left, draw.below(625 - left if left > 1 else 625))
        plan = []
        for _ in range(2):
            large = draw.below(40) == 0
            n = draw.between(2**18, 2**20) if large else draw.between(1, 1300)
            plan.append((*draw.call(), (n,), lambda b: b))
        both = (
            run(module, f"{k}-{capability}", state, plan) for k in ("stock", "block")
        )
        for step, want, got in zip(plan, *map(list, both), strict=True):
            if not (torch.equal(want[0], got[0]) and torch.equal(want[1], got[1])):
                bad = int((want[0] != got[0]).sum())
                print(
                    f"  {step[1]} {step[0]} {step[3]} from a restored state, {left} left: {bad} bytes differ"
                )
                return False
    print(f"  {capability}: {trials} restored states equal, {threads} threads")
    return True


def inputs(module, capability, seed=5):
    """Every 24-bit value, 608 per generator state. normal_ sees each value as first and as second uniform."""
    torch.set_num_threads(1)
    r, size = np.random.default_rng(seed), 2**24
    rows = -(-size // 608)
    low = (
        (np.arange(rows * 608, dtype=np.uint64) % size)
        .astype(np.uint32)
        .reshape(rows, 608)
    )
    other = r.permutation(size).astype(np.uint32)[low]
    high = r.integers(0, 256, low.shape, dtype=np.uint32) << np.uint32(24)
    second = np.tile(np.arange(16) >= 8, 38)
    first = np.where(second, other, low), np.where(second, low, other)
    passed = True
    for draws, tests in (
        (low, [(f"uniform_({a:.4g}, {b:.4g})", d, lambda x, g, a=a, b=b: x.uniform_(a, b, generator=g))
               for d in (torch.float32, torch.bfloat16, torch.float16)
               for a, b in ((0.0, 1.0), (-1 / 41, 1 / 41), (-1 / 3, 2 / 7), (1.0, 1.0 + 3 * torch.finfo(d).eps))]),
        *((w, [(f"normal_(0, {s}) {part}", d, lambda x, g, s=s: x.normal_(0, s, generator=g))
               for d in (torch.float32, torch.bfloat16, torch.float16)])
          for w, s, part in ((first[0], 1.0, "a"), (first[1], 0.02, "b"))),
    ):  # fmt: skip
        states = crafted(draws | high, r)
        for name, dtype, call in tests:
            out = []
            for kernels in ("stock", "block"):
                module.use(f"{kernels}-{capability}")
                x, g = torch.empty((rows, 608), dtype=dtype), torch.Generator()
                for row, s in zip(x, states, strict=True):
                    g.set_state(
                        s.clone()
                    )  # pytorch issue 207738: a view with an offset crashes
                    call(row, g)
                out.append(words(x))
            bad = int((out[0] != out[1]).sum())
            passed &= not bad and not x.isnan().any()
            if bad:
                print(f"  {capability} {name} {dtype}: {bad} bytes differ")
    print(
        f"  {capability}: all 2^24 inputs {'equal' if passed else 'NOT equal'} in 18 cases"
    )
    return passed


def current(path):
    """The module of build-rng.sh, unless it is older than its sources."""
    for line in (BUILD / "rng.sha256").read_text().splitlines()[1:]:
        sha, name = line.split()
        file = (BUILD if name.endswith(".so") else ROOT / "benchmarks/pytorch") / name
        if hashlib.sha256(file.read_bytes()).hexdigest() != sha:
            raise ValueError(f"{name} changed, run benchmarks/pytorch/build-rng.sh")
    return path


def build(headers, modules, extra):
    subprocess.run(
        [ROOT / "benchmarks/pytorch/build-rng.sh"], check=True, capture_output=True,
        env={**os.environ, "OUT": str(BUILD), "HEADERS": str(headers), "MODULES": str(modules), "EXTRA": extra},
    )  # fmt: skip


def defects(only, part):
    chosen = [d for d in DEFECTS if only in d[0]]
    if part is not None:
        chosen = chosen[part::2]
    for name, file, old, new, forced in chosen:
        capability = "AVX512" if "AVX-512" in name else "AVX2"
        with tempfile.TemporaryDirectory(dir=BUILD) as t:
            headers = Path(t) / "headers"
            shutil.copytree(BUILD / "headers", headers)
            text = (headers / file).read_text()
            if text.count(old) != 1:
                raise ValueError(f"{name}: {text.count(old)} places")
            (headers / file).write_text(text.replace(old, new))
            build(headers, t, FORCED if forced else "")
            p = subprocess.run(
                [sys.executable, "-B", __file__, "calls", "--module", f"{t}/rng.so", "--capability", capability,
                 "--threads", str(1 + forced), "--large", "0"], capture_output=True, text=True, check=False,
            )  # fmt: skip
        if p.returncode != 3:
            raise ValueError(f"not caught: {name}\n{p.stdout}{p.stderr}")
        print(f"caught: {name}\n{p.stdout.rstrip()}", flush=True)
    print(f"{len(chosen)} planted defects caught")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("suite", choices=("calls", "inputs", "forced", "defects"))
    p.add_argument("--module", type=Path, help="another one than that of build-rng.sh")
    p.add_argument("--capability", nargs="*", default=CAPABILITIES)
    p.add_argument("--trials", type=int, default=3000)
    p.add_argument(
        "--large", type=int, default=4, help="plans of 10^6 to 10^7 numbers per call"
    )
    p.add_argument("--seconds", type=float, default=60)
    p.add_argument("--threads", type=int, default=1)
    p.add_argument("--seed", type=int, default=1)
    p.add_argument(
        "--only", default="", help="plant the defects whose name contains this"
    )
    p.add_argument("--part", type=int, choices=(0, 1), help="plant every second one")
    a = p.parse_args()
    if a.module is None:
        a.module = current(BUILD / "rng.so")
    if a.suite == "defects":
        defects(a.only, a.part)
        return
    if a.suite == "forced":  # threads and jumps on small tensors too
        with tempfile.TemporaryDirectory(dir=BUILD) as t:
            build(BUILD / "headers", t, FORCED)
            module = load(f"{t}/rng.so")
            a.threads = 2
    else:
        module = load(a.module)
    for capability in a.capability:
        if a.suite == "inputs":
            passed = inputs(module, capability)
        else:
            passed = calls(
                module, capability, a.seed, a.trials, a.large, a.seconds, a.threads
            )
            passed = passed and edges(module, capability)
            passed = passed and infinite(module, capability, a.threads)
            passed = passed and restored(module, capability, a.threads)
        if not passed:
            raise SystemExit(3)


if __name__ == "__main__":
    main()
