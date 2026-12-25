"""Compare the block random kernels with those of the unmodified PyTorch wheel.

calls     runs drawn sequences of calls with both kernels and compares every byte and the generator state,
          then crafted draws at the limits, which random ones do not reach, normal_ without finite
          arguments, restored states whose two counters do not fit together, and tensors at odd addresses.
inputs    runs all 2^24 values of a 24-bit draw through crafted generator states.
refused   calls with arguments that raise an error, on both sides of each limit. Error and state must be equal.
fork      draws in a child of fork() after the parent used PyTorch's threads, with a time limit.
flush     sets torch.set_flush_denormal before and after the threads start. Then it shows an expected difference:
          after normal_ with a NaN mean NumPy reports an exception flag that the wheel does not leave.
macro     runs calls and refused on builds with FBCODE_CAFFE2, against PyTorch's own source built the same way.
own       runs calls against PyTorch's unpatched source, compiled the same way into a module of its own. Before that it
          looks for functions of which the linker keeps one copy for several kernels. Only known ones may be there.
sanitize  runs calls on a build with ASan and UBSan, against a module of the unpatched source with the same options.
          A planted overflow and a planted read past the end, which no comparison shows, must both be reported.
defects   plants an error in the patched headers, one at a time. The suite named with it must catch it.

Run with the Python of the wheel, after benchmarks/pytorch/build-rng.sh:
  build/torch-rng/venv/bin/python -B tests/kernels/torch_rng.py calls
"""

import argparse
import hashlib
import importlib.util
import os
import random
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
import warnings
from pathlib import Path

import numpy as np  # ty: ignore[import-not-found]
import torch  # ty: ignore[import-not-found]

ROOT = Path(__file__).resolve().parents[2]
BUILD = Path(os.environ.get("OUT", "build/torch-rng")).resolve()
FLOATS = [torch.float32, torch.float64, torch.bfloat16, torch.float16]
INTS = [torch.int64, torch.int32, torch.int16, torch.int8, torch.uint8, torch.bool]
UNSIGNED = [torch.uint16, torch.uint32, torch.uint64]  # only random_ with an end
EXACT = {torch.float32: 24, torch.float64: 53, torch.bfloat16: 8, torch.float16: 11}
BLOCKS = "ATen/native/cpu/BlockRandom.h"
# On AVX-512 the wheel runs its AVX2 kernels, so those are the reference there.
CAPABILITIES = ("DEFAULT", "AVX2", "AVX512")[
    : {"AVX2": 2, "AVX512": 3}.get(torch.backends.cpu.get_cpu_capability(), 1)
]
TEMPLATES = "ATen/native/cpu/DistributionTemplates.h"
ROW = "          row(state, reinterpret_cast<T*>(data[0]), n);"
INTEGER = "static_cast<T>(static_cast<int64_t>(static_cast<uint64_t>(r[i]) + base_));"
FILL = "    uniform(state, u, n);"
NORMAL = "        at::normal_distribution<double> normal(mean, std);\n"
MACRO = ("ATen/core/DistributionsHelper.h", "#ifdef FBCODE_CAFFE2\n", "#if 1 // FBCODE_CAFFE2\n")  # fmt: skip
# Name, header, text, replacement, the suite that must catch it.
# First the serial functions, which rows with a stride and small fills run
LOCKED = """    std::lock_guard<std::mutex> lock(generator->mutex_);
    block_serial_kernel<scalar_t>(iter, generator, [range, base, generator]() -> scalar_t {
"""
# The kernel draws from a copy and holds the lock only while it takes the copy and puts it back.
UNLOCKED = """    struct Copy {
      RNG all;
      std::shared_ptr<CPUGeneratorImpl> own;
      explicit Copy(RNG g) : all(g) {
        std::lock_guard<std::mutex> lock(all->mutex_);
        own = all->clone();
      }
      ~Copy() {
        std::lock_guard<std::mutex> lock(all->mutex_);
        all->set_engine(own->engine());
      }
    } copy(generator);
    const RNG drawn = copy.own.get();
    block_serial_kernel<scalar_t>(iter, drawn, [range, base, generator = drawn]() -> scalar_t {
"""
SERIAL = (
    *((f"uint{bits} one too large", TEMPLATES, "      return random(generator);\n    }, BlockRandomFromTo",
       f"      return random(generator) + std::is_same_v<scalar_t, uint{bits}_t>;\n    }}, BlockRandomFromTo", "calls")
      for bits in (16, 32, 64)),
    *((f"the serial normal_ drops the cached second normal in {kind}", TEMPLATES, NORMAL,
       f"        generator->set_next_{kind}_normal_sample(std::nullopt);\n" + NORMAL, "calls") for kind in ("float", "double")),
    ("bernoulli_(1) gives 0 for the largest draw", TEMPLATES, "at::bernoulli_distribution<double> bernoulli(p);",
     "at::bernoulli_distribution<double> bernoulli(std::min(p, 1 - 0x1p-53));", "calls"),
    ("the serial uniform_ has no clamp", TEMPLATES, "return value == to_scalar ? from_scalar : value;\n    }, BlockUniform",
     "return value;\n    }, BlockUniform", "calls"),
    ("the range is not checked", TEMPLATES, "    at::uniform_real_distribution<opmath_t> uniform(from, to);",
     "    at::uniform_real_distribution<opmath_t> uniform(from, to - from <= std::numeric_limits<opmath_t>::max() ? to : from);", "refused"),
)  # fmt: skip
# Then the blocks, and the choice between the two
KERNELS = (
    ("the last state word uses another word", BLOCKS, "  p[N - 1] = p[M - 1] ^ twist(p[N - 1], p[0]);",
     "  p[N - 1] = p[M - 1] ^ twist(p[N - 1], p[1]);", "calls"),
    ("a refresh one word early", BLOCKS, "  if (d.left_ == 1) {", "  if (d.left_ <= 2) {", "calls"),
    ("the cursor off by one after a refresh", BLOCKS, "d.left_ = MERSENNE_STATE_N + 1;\n", "d.left_ = MERSENNE_STATE_N;\n", "calls"),
    ("the cursor lags a word", BLOCKS, "    take(d, k);", "    take(d, k - 1);", "calls"),
    ("a pair across a refresh loses a word", BLOCKS, "      v[0] = next64(d);", "      next32(d);\n      v[0] = next64(d);", "calls"),
    ("the second word is the high half", BLOCKS, "      v[i] = (x << 32) | (x >> 32);", "      v[i] = x;", "calls"),
    ("no clamp", BLOCKS, "return value == to_scalar ? from_scalar : value;", "return value;", "calls"),
    ("the last 16 normals are not drawn again", TEMPLATES, "  if (size % 16 != 0) { // Recompute", "  if (false) { // Recompute", "calls"),
    ("the rest is not drawn before them", TEMPLATES, "      uniform(state, buf, size % 16);", "", "calls"),
    ("the multiplier of the remainder is one too small", BLOCKS, "<< 32) / d + 1);", "<< 32) / d);", "calls"),
    ("two words only above 2^28", BLOCKS, "count.words == 2", "count.words == 2 && range_ != 1ULL << 28", "calls"),
    ("the limit of bernoulli rounds down", BLOCKS, "std::ceil(p * 0x1p53)", "std::floor(p * 0x1p53)", "calls"),
    ("the AVX-512 cosine takes its sign from the next octant", TEMPLATES, "imm4 = _mm512_sub_epi32(imm4, ki(2));",
     "imm4 = _mm512_sub_epi32(imm4, ki(0));", "calls"),
    ("another last coefficient of the AVX-512 logarithm", TEMPLATES, "3.3333331174E-1f", "3.3333334327E-1f", "calls"),
    ("arguments that are not finite take the blocks", TEMPLATES, "std::isfinite(static_cast<opmath_t>(mean)) &&",
     "(true || std::isfinite(static_cast<opmath_t>(mean))) || ", "calls"),
    ("a std that is not finite takes the blocks", TEMPLATES,
     "std::isfinite(static_cast<opmath_t>(mean)) &&\n            std::isfinite(static_cast<opmath_t>(std))) {",
     "std::isfinite(static_cast<opmath_t>(mean))) {", "calls"),
    # New with version 2
    ("a row with a stride taken for a contiguous one", BLOCKS, "strides[0] == static_cast<int64_t>(sizeof(T)) && ", "", "calls"),
    *((f"a block of normal_ drops the cached second normal in {kind}", TEMPLATES, FILL,
       f"    generator->set_next_{kind}_normal_sample(std::nullopt);\n" + FILL, "calls") for kind in ("float", "double")),
    ("a block of bernoulli_(1) gives 0 for the largest draw", BLOCKS, "std::ceil(p * 0x1p53)",
     "std::min(std::ceil(p * 0x1p53), 0x1p53 - 1)", "calls"),
    ("an address rounded down to the type", BLOCKS, ROW,
     ROW.replace("(data[0])", "(reinterpret_cast<uintptr_t>(data[0]) / sizeof(T) * sizeof(T))"), "calls"),
    *((f"uint{bits} without its upper {what}", BLOCKS, INTEGER,
       f"{INTEGER[:-2]} & (std::is_same_v<T, uint{bits}_t> ? {mask} : -1));", "calls")
      for bits, what, mask in ((16, "bit", "0x7fff"), (32, "bit", "0x7fffffff"), (64, "half", "0xffffffff"))),
    *((name, BLOCKS, ROW,
       f"#pragma omp parallel for num_threads(2)\n          for (int t = 0; t < 2; ++t) {{\n            if (t == {thread}) {{\n    {ROW}\n            }}\n          }}", suite)
      for name, thread, suite in (("the fill opens a parallel region", 0, "fork"), ("another thread draws", 1, "flush"))),
    ("the lock is open while the kernel draws", TEMPLATES, LOCKED, UNLOCKED, "threads"),
    *((f"one {name} uniform of 2^24 is wrong", TEMPLATES, FILL,
       FILL + f"\n    for (int64_t q = 0; q < n; ++q) {{\n      u[q] = q % 16 {side} 8 && u[q] == 0x1p-21 ? 0x1.2p-21 : u[q];\n    }}", "inputs")
      for name, side in (("first", "<"), ("second", ">="))),
)  # fmt: skip
DEFECTS = SERIAL + KERNELS
# The same for the sanitizers, with what they must report. Neither changes a result.
UNSEEN = (
    ("the words left overflow and wrap back", BLOCKS, "  return d.left_ - 1;",
     ("  const int sum = d.left_ + std::numeric_limits<int>::max();\n"
      "  return static_cast<int>(static_cast<unsigned>(sum) - 0x80000000u);"),
     "signed integer overflow"),
    ("one float read past the end of a buffer", BLOCKS, "        for (int64_t i = 0; i < k; ++i) {\n          hit |=",
     ("        const float* volatile last = y + k; // so that only ASan can know the end\n        hit |= *last == top;\n"
      "        for (int64_t i = 0; i < k; ++i) {\n          hit |="), "AddressSanitizer: stack-buffer-overflow"),
)  # fmt: skip
# Code that all kernels of a module may share. The linker keeps one copy, perhaps compiled for another capability.
SHARED_NAMES = re.compile(
    r"PyInit_rng|_init|_fini|frame_dummy|__do_global_dtors_aux|(de)?register_tm_clones"
    r"|at::CPUGeneratorImpl\* at::(check_generator|get_generator_or_default)<.*|at::TensorIteratorBase::~.*"
    r"|c10::(Error|NotImplementedError|SymNodeImpl|intrusive_ptr|intrusive_ptr_target|toString|detail::_str_wrapper)\b.*"
    r"|std::(_Rb_tree|_Sp_counted_base|_Sp_counted_ptr|__cxx11::basic_string|mutex)\b.*"
    r"|typeinfo( name)? for c10::NotImplementedError|DW\.ref\..*"
    r"|c10::detail::fp16_ieee_from_fp32_value\(float\)"  # see SSE2_NAME
)
# The conversion to binary16 of the SSE2 kernels, patched or not. Half.h takes another one for AVX2 and AVX-512.
SSE2_NAME = "c10::detail::fp16_ieee_from_fp32_value(float)"
# Every object has its own copy of these, or its capability in their names.
OWN_NAMES = re.compile(
    r"\(anonymous namespace\)|GLOBAL__N_1|\b(rng_kernels_|rng_own_)?(DEFAULT|AVX2|AVX512)::"
)
SANITIZE = (
    "-O2 -g1 -fno-omit-frame-pointer -fsanitize=address,undefined -fno-sanitize=vptr "
    "-fno-sanitize-recover=all"
)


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
            low, high = 0, 2
        elif dtype == torch.uint64:  # the arguments are signed
            low, high = 0, 2**63 - 1
        else:  # the end itself is never drawn
            low = torch.iinfo(dtype).min
            high = min(torch.iinfo(dtype).max + 1, 2**63 - 1)
        width = high - low
        span = self.below(2**62) % 2 ** (self.below(max(1, width.bit_length())) + 1)
        span = max(1, min(width, span + self.below(2)))
        # From one of these on, depending on the build, a number takes two words.
        limit = 2 ** (28, 32)[self.below(2)]
        if self.below(5) == 0 and width >= limit:
            span = min(width, limit + self.between(-1, 2))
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
            if self.below(4) == 0:
                dtype = UNSIGNED[self.below(3)]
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


def calls(module, capability, seed, trials, large, seconds):
    torch.set_num_threads(1)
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
        f"  {capability}: {trial + 1} plans, {count} calls, {numbers} numbers and all states equal"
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


def cache(state, draw):
    """Gives a state a second normal from an earlier call, in binary64, in binary32, in both or in none."""
    if draw.below(2):
        state[5024:5032] = np.frombuffer(np.float64(draw.normal()).tobytes(), np.uint8)
        state[5040] = 1
    if draw.below(2):
        state[5048:5052] = np.frombuffer(np.float32(draw.normal()).tobytes(), np.uint8)
        state[5052] = 1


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
            if trial % 30 == 0:  # then even the largest draw, all ones, gives 1
                p = 1.0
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
        state = crafted(draws, r)[0]
        for stride in (1, 2):  # in blocks, and with the serial function
            out = []
            for kernels in ("stock", "block"):
                module.use(f"{kernels}-{capability}")
                x, g = torch.empty(count * stride, dtype=dtype), torch.Generator()
                g.set_state(state)
                call(x[::stride], g)
                out.append((words(x[::stride]), g.get_state()))
            if not all(map(torch.equal, *out)):
                bad = int((out[0][0] != out[1][0]).sum())
                print(f"  {name}, stride {stride}: {bad} bytes differ on crafted draws")
                return False
    print(f"  {capability}: {trials} crafted states equal, in blocks and with a stride")
    return True


def infinite(module, capability):
    """normal_ with arguments that are not finite, or so large that results are not.

    An infinite std gives a NaN only with a uniform of exactly 0. So half of the words of four states are 0.
    """
    torch.set_num_threads(1)
    nan, inf = float("nan"), float("inf")
    r = np.random.default_rng(3)
    draws = np.where(r.random((4, 608)) < 0.5, 0, r.integers(0, 2**32, (4, 608)))
    # Clones, since set_state crashes on a view with an offset (pytorch issue 207738)
    zeros = [s.clone() for s in crafted(draws.astype(np.uint32), r)]
    count = 0
    for mean, std in (
        *(
            (nan, 1),
            (-nan, 1),
            (nan, 0),
            (nan, inf),
            (-nan, inf),
            (0, inf),
            (inf, 1),
            (inf, inf),
        ),
        *((-inf, inf), (1e300, 1), (1e300, 1e300), (3e38, 3e38), (-3e38, 1e38)),
    ):
        for dtype in FLOATS:
            for size in (1, 15, 16, 17, 32, 33, 100, 300, 2064, 5000):
                seeded = torch.Generator().manual_seed(size).get_state()
                for which, state in enumerate((seeded, *zeros)):
                    out = []
                    for kernels in ("stock", "block"):
                        module.use(f"{kernels}-{capability}")
                        x, g = torch.empty(size, dtype=dtype), torch.Generator()
                        g.set_state(state)
                        x.normal_(mean, std, generator=g)
                        out.append((words(x), g.get_state()))
                    count += 1
                    if not all(map(torch.equal, *out)):
                        bad = int((out[0][0] != out[1][0]).sum())
                        start = f"crafted state {which}" if which else "a seed"
                        print(f"  normal_({mean}, {std}) {dtype} ({size},) from {start}: {bad} bytes differ")  # fmt: skip
                        return False
    print(f"  {capability}: normal_ equal for 13 pairs of arguments that are not finite or huge, {count} calls, most from states with many zeros")  # fmt: skip
    return True


def restored(module, capability, seed=9, trials=2000):
    """States from set_state whose next word is not where the number of words left says, inside the array."""
    torch.set_num_threads(1)
    draw = Draw(seed)
    for trial in range(trials):
        left = draw.between(500, 624) if draw.below(2) else draw.between(1, 624)
        state = torch.Generator().manual_seed(trial).get_state()
        place(state.numpy(), left, draw.below(625 - left if left > 1 else 625))
        cache(state.numpy(), draw)
        plan = []
        for _ in range(2):
            large = draw.below(40) == 0
            n = draw.between(2**18, 2**20) if large else draw.between(1, 1300)
            if draw.below(3) == 0:  # normal_ uses a cached second normal only here
                n = draw.between(1, 16)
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
    print(f"  {capability}: {trials} restored states equal")
    return True


def odd(module, capability):
    """Tensors whose address is no multiple of their type, as torch.frombuffer makes them."""
    torch.set_num_threads(1)
    count = 0
    for dtype in (*FLOATS, *INTS[:-1], *UNSIGNED):
        some = [lambda x, g: x.random_(0, 100, generator=g)]
        if dtype not in UNSIGNED:
            some += [lambda x, g: x.random_(generator=g), lambda x, g: x.bernoulli_(0.3, generator=g)]  # fmt: skip
        if dtype.is_floating_point:
            some += [lambda x, g: x.uniform_(generator=g), lambda x, g: x.normal_(generator=g)]  # fmt: skip
        for offset in range(1, dtype.itemsize):
            for i, call in enumerate(some):
                for n in (3, 16, 40, 700, 2100):
                    out = []
                    for kernels in ("stock", "block"):
                        module.use(f"{kernels}-{capability}")
                        data = bytearray(b"\x01" * (n * dtype.itemsize + 16))
                        g = torch.Generator().manual_seed(n)
                        call(torch.frombuffer(data, dtype=dtype, count=n, offset=offset), g)  # fmt: skip
                        out.append((bytes(data), bytes(g.get_state().numpy())))
                    count += 1
                    if out[0] != out[1]:
                        print(f"  call {i} {dtype} ({n},) at an address {offset} too high: other bytes")  # fmt: skip
                        return False
    print(f"  {capability}: {count} calls at odd addresses equal")
    return True


def ends(module, capability):
    """random_(from, to) with narrow and wide ranges at both ends of each type, in the middle and around zero."""
    torch.set_num_threads(1)
    wide = [2**b + i for b in (16, 28, 32) for i in (-1, 0, 1)]
    count = 0
    for dtype in (*FLOATS, *INTS, *UNSIGNED):
        if dtype.is_floating_point:
            low, high = -(2 ** EXACT[dtype]), 2 ** EXACT[dtype]
        elif dtype == torch.bool:
            low, high = 0, 2
        else:  # the arguments are signed 64-bit numbers
            low = torch.iinfo(dtype).min
            high = min(torch.iinfo(dtype).max + 1, 2**63 - 1)
        for width in sorted(
            {w for w in (1, 2, 100, *wide, high - low) if w <= high - low}
        ):
            last = high - width
            for base in sorted(
                {low, last, (low + last) // 2, max(low, min(last, -(width // 2)))}
            ):
                for n, stride in ((40, 1), (1000, 1), (40, 3)):
                    out = []
                    for kernels in ("stock", "block"):
                        module.use(f"{kernels}-{capability}")
                        x, g = (
                            torch.zeros(n * stride, dtype=dtype),
                            torch.Generator().manual_seed(n),
                        )
                        x[::stride].random_(base, base + width, generator=g)
                        out.append(
                            (
                                x.view(torch.uint8).numpy().tobytes(),
                                bytes(g.get_state().numpy()),
                            )
                        )
                    count += 1
                    if out[0] != out[1]:
                        print(
                            f"  random_({base}, {base + width}) {dtype} ({n},), stride {stride}: other bytes"
                        )
                        return False
    print(
        f"  {capability}: {count} calls of random_ at both ends, in the middle and around zero of 13 types equal"
    )
    return True


def halves(r):
    """Draws for all 2^24 values, 608 for a generator state, as they are and in two forms for normal_.

    normal_ takes 8 first uniforms, then 8 second ones. The first form has half of the values at the places of
    the first uniforms, and the second form has the other half there. So do the second uniforms, in another order.
    """
    size = 2**24
    rows = -(-size // 608)
    low = (np.arange(rows * 608, dtype=np.uint64) % size).astype(np.uint32)
    low = low.reshape(rows, 608)
    other = r.permutation(size).astype(np.uint32)[low]
    second = np.tile(np.arange(16) >= 8, 38)
    swap = np.arange(608) ^ 8
    a = np.where(second, other, low)
    b = np.where(second, other[:, swap], low[:, swap])
    return low, (a, b), second


def inputs(module, capability, seed=5):
    """Every 24-bit value. normal_ takes each one as first and as second uniform."""
    torch.set_num_threads(1)
    r, size = np.random.default_rng(seed), 2**24
    low, (a, b), second = halves(r)
    high = r.integers(0, 256, low.shape, dtype=np.uint32) << np.uint32(24)
    rows, passed, cases = len(low), True, 0
    seen = np.zeros((2, size), bool)
    for draws, tests in (
        (low, [(f"uniform_({a:.4g}, {b:.4g})", d, lambda x, g, a=a, b=b: x.uniform_(a, b, generator=g))
               for d in (torch.float32, torch.bfloat16, torch.float16)
               for a, b in ((0.0, 1.0), (-1 / 41, 1 / 41), (-1 / 3, 2 / 7), (1.0, 1.0 + 3 * torch.finfo(d).eps))]),
        *((w, [(f"normal_(0, {s}) {part}", d, lambda x, g, s=s: x.normal_(0, s, generator=g))
               for d in (torch.float32, torch.bfloat16, torch.float16)])
          for w, s, part in ((a, 1.0, "a"), (b, 0.02, "b"))),
    ):  # fmt: skip
        states = crafted(draws | high, r)

        def fill(kernels, dtype, call, states=states):
            module.use(f"{kernels}-{capability}")
            x, g = torch.empty((rows, 608), dtype=dtype), torch.Generator()
            for row, s in zip(x, states, strict=True):
                g.set_state(
                    s.clone()
                )  # pytorch issue 207738: a view with an offset crashes
                call(row, g)
            return x

        if draws is not low:  # which values the wheel's own generator gives to normal_
            u = fill("stock", torch.float32, lambda x, g: x.uniform_(generator=g))
            u = (u.numpy() * size).astype(np.int64)
            seen[0, u[:, ~second]] = seen[1, u[:, second]] = True
        for name, dtype, call in tests:
            x, y = (fill(kernels, dtype, call) for kernels in ("stock", "block"))
            bad = int((words(x) != words(y)).sum())
            passed &= not bad and not y.isnan().any()
            cases += 1
            if bad:
                print(f"  {capability} {name} {dtype}: {bad} bytes differ")
    first, last = map(int, seen.sum(1))
    if (first, last) != (size, size):
        raise ValueError(
            f"normal_ took {first} values first and {last} second, not all"
        )
    print(
        f"  {capability}: all 2^24 inputs {'equal' if passed else 'NOT equal'} in {cases} cases. "
        f"normal_ took {first} values as first uniform and {last} as second"
    )
    return passed


def outcome(module, kernels, call, make):
    """What a call leaves: the whole buffer, the generator state, and the error."""
    module.use(kernels)
    g = torch.Generator().manual_seed(5)
    torch.empty(100).uniform_(generator=g)
    whole, view = make()
    error = None
    try:
        call(view, g)
    except Exception as e:  # noqa: BLE001, any type of it is compared
        error = type(e), str(e)
    if whole.is_complex():
        whole = torch.view_as_real(whole)
    return bytes(words(whole).numpy()), bytes(g.get_state().numpy()), error


def near(dtype, r, trials):
    """Ranges whose length lies at the largest number of the type, some a little over it."""
    top = torch.finfo(dtype).max
    for _ in range(trials):
        low = -top * float(r.uniform(0.3, 0.7))
        high = low + top
        for _ in range(int(r.integers(0, 3))):
            high = float(np.nextafter(high, r.choice([-np.inf, np.inf])))
        yield low, high


def refused(module, capability, seed=3, trials=100):
    """Error type, message, generator state and untouched memory for arguments that the wheel refuses."""
    torch.set_num_threads(1)
    warnings.simplefilter("ignore")  # the operator warns before the kernel runs
    r = np.random.default_rng(seed)

    def shapes(dtype):
        for n in (0, 1, 15, 16, 700):
            yield f"({n},)", lambda n=n: (b := torch.ones(n, dtype=dtype), b)
        yield "stride 2", lambda: (b := torch.ones(80, dtype=dtype), b[::2])

    def same(name, dtype, shape, call, make):
        want, got = (
            outcome(module, f"{k}-{capability}", call, make) for k in ("stock", "block")
        )
        if want != got:
            print(f"  {name} {dtype} {shape}: the wheel ends with {want[2]}, the blocks with {got[2]}, "
                  f"state equal: {want[1] == got[1]}")  # fmt: skip
            return None
        return want

    lines = []
    for dtype, real in (*((d, d) for d in FLOATS), (torch.complex64, torch.float32), (torch.complex128, torch.float64)):  # fmt: skip
        front = kernel = accepted = 0
        for low, high in near(real, r, trials):
            call = lambda x, g, a=low, b=high: x.uniform_(a, b, generator=g)
            for shape, make in shapes(dtype):
                want = same(f"uniform_({low!r}, {high!r})", dtype, shape, call, make)
                if want is None:
                    return False
                accepted += want[2] is None and shape != "(0,)"
                # The operator checks the range in binary64 and the kernel again in the type of the sums.
                deep = want[2] is not None and "Expected to - from <= " in want[2][1]
                kernel, front = (
                    kernel + deep,
                    front + (want[2] is not None and not deep),
                )
        lines.append(f"{str(dtype)[6:]} {accepted}/{front}/{kernel}")
        if not accepted or not front or (kernel == 0) == (real == torch.float32):
            raise ValueError(f"the ranges do not lie on both sides: {lines[-1]}")
    nan, inf = float("nan"), float("inf")
    calls, raised, passed = [], 0, 0
    for a, b in ((1, 0), (0, nan), (nan, 1), (0, inf), (-inf, 0), (0, 1e39), (0, 7e4), (-3e38, 3e38), (0.0, -0.0)):  # fmt: skip
        calls.append((f"uniform_({a}, {b})", lambda x, g, a=a, b=b: x.uniform_(a, b, generator=g)))  # fmt: skip
    for a, b in ((0, -1), (0, nan), (0, -5e-324), (0, -0.0), (nan, -1), (0, 1)):
        calls.append((f"normal_({a}, {b})", lambda x, g, a=a, b=b: x.normal_(a, b, generator=g)))  # fmt: skip
    for p in (-1, 2, nan, inf, -5e-324, -0.0, 1.0, float(np.nextafter(1, 2))):
        calls.append((f"bernoulli_({p})", lambda x, g, p=p: x.bernoulli_(p, generator=g)))  # fmt: skip
    for a, b in ((5, 5), (5, 4), (0, 257), (0, 256), (-1, 5), (0, 2**16 + 1), (0, 2**31 + 1), (0, 2**32), (0, 2**63 - 1),
                 (-(2**63), 2**63 - 1), (-(2**31), 2**31), (65504, 65505), (2**24, 2**24 + 1), (0, 2)):  # fmt: skip
        calls.append((f"random_({a}, {b})", lambda x, g, a=a, b=b: x.random_(a, b, generator=g)))  # fmt: skip
    for a in (0, 1, 2, -1, 2**31, 2**63 - 1, -(2**63)):
        calls.append((f"random_({a}, None)", lambda x, g, a=a: x.random_(a, None, generator=g)))  # fmt: skip
    calls.append(("random_()", lambda x, g: x.random_(generator=g)))
    for dtype in (*FLOATS, *INTS, *UNSIGNED, torch.complex64):
        wide = lambda dtype=dtype: (b := torch.ones((1, 20), dtype=dtype), b.expand(3, 20))  # fmt: skip
        for name, call in calls:
            if dtype in FLOATS and name == f"random_({2**63 - 1}, None)":
                continue  # update_from in PyTorch's operator never ends for it, before any kernel
            for shape, make in (*shapes(dtype), ("three times the same row", wide)):
                want = same(name, dtype, shape, call, make)
                if want is None:
                    return False
                raised, passed = raised + bool(want[2]), passed + (not want[2])
    print(f"  {capability}: ranges at the limit, accepted/refused by the operator/refused by the kernel: {', '.join(lines)}")  # fmt: skip
    print(f"  {capability}: {raised} other refused calls and {passed} accepted ones equal, with type and text of the error", flush=True)  # fmt: skip
    return True


FORKED = {
    "rand": lambda n, g: torch.rand(n, generator=g),
    "randn": lambda n, g: torch.randn(n, generator=g),
    "random_()": lambda n, g: torch.empty(n, dtype=torch.int64).random_(generator=g),
    "random_(0, 1000)": lambda n, g: torch.empty(n, dtype=torch.int32).random_(0, 1000, generator=g),
    "bernoulli_": lambda n, g: torch.empty(n).bernoulli_(0.3, generator=g),
}  # fmt: skip


def child(work, limit):
    """Runs work() in a child of fork(). Its bytes, or nothing if it had to be stopped."""
    receive, send = os.pipe()
    pid = os.fork()
    if pid == 0:
        try:
            os.write(send, work())
        finally:
            os._exit(0)
    os.close(send)
    end, status = time.monotonic() + limit, 0
    while not status and time.monotonic() < end:
        status = os.waitpid(pid, os.WNOHANG)[0]
        time.sleep(0 if status else 0.005)
    if not status:
        os.kill(pid, signal.SIGKILL)
        os.waitpid(pid, 0)
    with os.fdopen(receive, "rb") as f:
        found = f.read()
    return found if status else None


def fork(module, capability, limit, threads=4):
    """The parent has used its threads. A child of it has none of them, and draws."""
    torch.set_num_threads(threads)
    torch.ones(10**6).add_(1)

    def draw(call, n):
        g = torch.Generator().manual_seed(n)
        x = call(n, g).numpy().tobytes()
        return hashlib.sha256(x + g.get_state().numpy().tobytes()).digest()

    if child(lambda: bytes(torch.ones(10**6).add_(1).dim()), min(limit, 3)) is not None:
        raise ValueError("a child can add in parallel, so this test would see no hang")
    count = 0
    for name, call in FORKED.items():
        for n in (10, 1000, 65535, 65536, 2**18, 10**6):
            module.use(f"stock-{capability}")
            want = draw(call, n)
            for kernels in ("stock", "block"):
                module.use(f"{kernels}-{capability}")
                got = child(lambda call=call, n=n: draw(call, n), limit)
                count += 1
                if got != want:
                    end = "draws others" if got else f"was stopped after {limit} s"
                    print(f"  {name} of {n} numbers, {kernels}: the child {end}")
                    return False
    print(f"  {capability}: {count} children of fork() return the numbers and the state of the parent")  # fmt: skip
    return True


def flush(module, capability, first, threads=4):
    """set_flush_denormal belongs to one thread. FIRST is its value when the other threads start."""
    if not torch.set_flush_denormal(first):
        raise ValueError("this CPU cannot flush")
    torch.set_num_threads(threads)
    torch.ones(10**6).add_(1)
    count = effect = 0
    for dtype in FLOATS:
        tiny = torch.finfo(dtype).tiny
        for name, call in (
            *((f"uniform_({a}, {b})", lambda x, g, a=a, b=b: x.uniform_(a, b, generator=g))
              for a, b in ((0, tiny * 0.7), (0, tiny * 4), (-tiny / 3, tiny / 5), (0, 1))),
            *((f"normal_({m}, {s})", lambda x, g, m=m, s=s: x.normal_(m, s, generator=g))
              for m, s in ((0, tiny), (tiny / 2, tiny / 9), (0, 1))),
            *((f"bernoulli_({p})", lambda x, g, p=p: x.bernoulli_(p, generator=g)) for p in (5e-324, 1e-310)),
            ("random_(0, 9)", lambda x, g: x.random_(0, 9, generator=g)),
        ):  # fmt: skip
            for n in (10, 16, 1000, 2**17 + 5):
                known = []
                for now in (False, True):
                    out = []
                    for kernels in ("stock", "block"):
                        module.use(f"{kernels}-{capability}")
                        x, g = torch.empty(n, dtype=dtype), torch.Generator().manual_seed(n)  # fmt: skip
                        torch.set_flush_denormal(now)
                        call(x, g)
                        torch.set_flush_denormal(False)
                        out.append(x.view(-1).numpy(force=True).tobytes() if dtype != torch.bfloat16
                                   else x.view(torch.int16).numpy().tobytes())  # fmt: skip
                        out[-1] += g.get_state().numpy().tobytes()
                    count += 1
                    if out[0] != out[1]:
                        print(f"  {name} {dtype} ({n},), flush {now}, threads started with {first}: other bytes")  # fmt: skip
                        return False
                    known.append(out[0])
                effect += known[0] != known[1]
    if not effect:
        raise ValueError("flushing changed no result, so this test shows nothing")
    print(f"  {capability}: {count} calls equal, threads started with flush {first}. In {effect} cases flushing changes the numbers")  # fmt: skip
    return True


def noticed(module, capability):
    """An expected difference. The blocks leave the flag for an invalid operation, and np.vectorize reads the flags."""
    count = 0
    for dtype in FLOATS:
        for n in (16, 40):
            errors = []
            for kernels in ("stock", "block"):
                module.use(f"{kernels}-{capability}")
                x = torch.empty(n, dtype=dtype)
                fill = np.vectorize(lambda i, x=x: (x.normal_(float("nan"), 1), i)[1])
                try:
                    with np.errstate(all="raise"):
                        fill(np.arange(3.0))
                    errors.append("none")
                except FloatingPointError as e:
                    errors.append(str(e))
            count += 1
            if errors[0] != "none" or "invalid value" not in errors[1]:
                print(
                    f"  normal_(nan, 1) {dtype} ({n},) under np.errstate: errors {errors}, not as docs/torch-rng.md says"
                )
                return False
    print(
        f"  {capability}: normal_ with a NaN mean raises an error under np.errstate with the blocks only, in {count} of {count} cases, as expected"
    )
    return True


SHARED = {
    "uniform_": (torch.float32, lambda x, g: x.uniform_(generator=g)),
    "normal_": (torch.float32, lambda x, g: x.normal_(generator=g)),
    "random_": (torch.int32, lambda x, g: x.random_(generator=g)),
    "random_(0, 2**32 - 1)": (torch.int64, lambda x, g: x.random_(0, 2**32 - 1, generator=g)),
    "bernoulli_": (torch.bool, lambda x, g: x.bernoulli_(0.5, generator=g)),
}  # fmt: skip


def threads(module, capability, count=600):
    """Two Python threads share one generator.

    Whatever the order of their calls, each call gets numbers that lie side by side in the stream, no number
    comes twice or is left out, and the generator ends where one thread would leave it.
    """
    changes = 0
    for name, (dtype, call) in SHARED.items():
        r = random.Random(name)
        rows = [[torch.empty(16 * r.randrange(4, 2000), dtype=dtype) for _ in range(count)] for _ in range(2)]  # fmt: skip
        whole = torch.empty(sum(len(x) for part in rows for x in part), dtype=dtype)
        one, two = (torch.Generator().manual_seed(5) for _ in range(2))
        module.use(f"stock-{capability}")
        call(whole, one)
        module.use(f"block-{capability}")
        start, failed = threading.Barrier(2), []

        def draw(part, call=call, g=two, start=start, failed=failed):
            try:
                start.wait()
                for x in part:
                    call(x, g)
            except Exception as e:  # noqa: BLE001
                failed.append(e)

        both = [threading.Thread(target=draw, args=(part,)) for part in rows]
        for t in both:
            t.start()
        for t in both:
            t.join()
        if failed:
            raise failed[0]
        # Each thread's calls come in its order, so the next numbers of the stream are the next call of one of them.
        place, done, last = 0, [0, 0], None
        while place < len(whole):
            for t in (0, 1):
                x = rows[t][done[t]] if done[t] < count else whole[:0]
                if len(x) and torch.equal(x, whole[place : place + len(x)]):
                    break
            else:
                print(f"  {name}: after {place} numbers and {sum(done)} calls neither thread has the next ones")  # fmt: skip
                return False
            place, last, changes = place + len(x), t, changes + (last not in (None, t))
            done[t] += 1
        if not torch.equal(one.get_state(), two.get_state()):
            print(f"  {name}: another state at the end")
            return False
    if changes < 100:
        raise ValueError(f"the threads took turns only {changes} times, so this test shows nothing")  # fmt: skip
    print(f"  {capability}: {2 * count * len(SHARED)} calls of two threads share one stream without gap or overlap, {changes} changes from one to the other")  # fmt: skip
    return True


def current(path):
    """The module of build-rng.sh, unless it is older than its sources."""
    for line in (BUILD / "rng.sha256").read_text().splitlines()[1:]:
        sha, name = line.split()
        file = (BUILD if name.endswith(".so") else ROOT / "benchmarks/pytorch") / name
        if hashlib.sha256(file.read_bytes()).hexdigest() != sha:
            raise ValueError(f"{name} changed, run benchmarks/pytorch/build-rng.sh")
    return path


def build(headers, modules, extra="", reuse=""):
    subprocess.run(
        [ROOT / "benchmarks/pytorch/build-rng.sh"], check=True, capture_output=True,
        env={**os.environ, "OUT": str(BUILD), "HEADERS": str(headers), "MODULES": str(modules), "EXTRA": extra,
             "REUSE": reuse},
    )  # fmt: skip


def plant(folder, name, *changes, capabilities=("AVX2",), extra="", patched=True):
    """A module with changed headers, each change a file, a text and another text.

    The kernels of other capabilities come from the real build. PATCHED is false for PyTorch's own headers.
    """
    headers = Path(folder) / "headers"
    if patched:
        shutil.copytree(BUILD / "headers", headers)
    for file, old, new in changes:
        target = headers / file
        if not target.exists():
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(Path(torch.__file__).parent / "include" / file, target)
        text = target.read_text()
        if text.count(old) != 1:
            raise ValueError(f"{name}: {text.count(old)} places")
        target.write_text(text.replace(old, new))
    objects = {"default", "avx2", "avx512", "module", "own_default", "own_avx2"} - {c.lower() for c in capabilities}  # fmt: skip
    build(headers, folder, extra, " ".join(sorted(objects)))
    return Path(folder) / "rng.so"


def again(module, suite, *options, env=None):
    """This file with another module, in a process of its own.

    ENV is for the sanitizers. ASan of GCC 13.5 can crash before the first call if addresses are random. env
    sets the variables after setarch has started, so that setarch does not load ASan itself.
    """
    before = ["setarch", "-R", "env", *(f"{k}={v}" for k, v in env.items())] if env else []  # fmt: skip
    return subprocess.run(
        [*before, sys.executable, "-B", __file__, suite, "--module", str(module), *options],
        capture_output=True, text=True, check=False,
    )  # fmt: skip


def defects(only, part):
    chosen = [d for d in DEFECTS if only in d[0]][part[0] :: part[1]]
    for name, *change, suite in chosen:
        capability = "AVX512" if "AVX-512" in name else "AVX2"
        with tempfile.TemporaryDirectory(dir=BUILD) as t:
            module = plant(t, name, change, capabilities=(capability,))
            p = again(module, suite, "--capability", capability, "--large", "0", "--limit", "5")  # fmt: skip
        if p.returncode != 3:
            raise ValueError(f"not caught: {name}\n{p.stdout}{p.stderr}")
        print(f"caught by {suite}: {name}\n{p.stdout.rstrip()}", flush=True)
    serial = sum(d in SERIAL for d in chosen)
    print(f"planted defects caught: {serial} of the serial path, {len(chosen) - serial} of the blocks")  # fmt: skip


class Against:
    """Two modules as one: what REFERENCE has compiled takes the place of the wheel's kernels.

    As with the wheel, AVX2 is the reference for AVX-512. PyTorch's source for AVX-512 rounds normal_ in another way.
    """

    def __init__(self, reference, module):
        self.modules = {"stock": reference, "block": module}

    def use(self, kernels):
        name, capability = kernels.split("-")
        if name == "stock" and capability == "AVX512":
            capability = "AVX2"
        self.modules[name].use(f"block-{capability}")


def symbols(file, kinds):
    listed = subprocess.run(["nm", "-C", "--defined-only", file], check=True, capture_output=True, text=True)  # fmt: skip
    rows = (line.split(None, 2) for line in listed.stdout.splitlines())
    return {row[2] for row in rows if len(row) == 3 and row[1] in kinds}


def shared(module):
    """The functions of a finished module without a capability in their names, apart from the known ones."""
    names = symbols(module, "tTWVu")
    if not any("normal_kernel" in n for n in names):
        raise ValueError(f"{module} has no names of its kernels")
    return sorted(
        n for n in names if not OWN_NAMES.search(n) and not SHARED_NAMES.fullmatch(n)
    )


def holders():
    """The objects of the real build that hold each function. Of several copies the linker keeps one."""
    objects = {
        file.stem: symbols(file, "WVu") for file in (BUILD / "objects").glob("*.o")
    }
    names = set().union(*objects.values())
    return {n: sorted(o for o, held in objects.items() if n in held) for n in names}


def separate(folder, capabilities, extra=""):
    """PyTorch's unpatched source in a module of its own, where no copy of a function can come from the patch."""
    Path(folder).mkdir()
    return plant(folder, "unpatched", capabilities={*capabilities, "AVX2"}, extra=extra, patched=False)  # fmt: skip


def own(module, capabilities):
    for name in ("rng.so", "rng-alt.so"):
        if found := shared(BUILD / name):
            raise ValueError(f"{name}: kernels may share {found}")
    held = holders()
    one = [n for n in held if len(held[n]) > 1]
    if not any("at::check_generator<" in n for n in one):
        raise ValueError("no object shares check_generator, so this test shows nothing")
    if found := {n: held[n] for n in one if not SHARED_NAMES.fullmatch(n)}:
        raise ValueError(f"objects share {found}")
    if not {"default", "own_default"}.issuperset(held.get(SSE2_NAME, ())):
        raise ValueError(f"{SSE2_NAME} is in {held[SSE2_NAME]}")
    print(f"{len(one)} names are in several objects, all of them known. {SSE2_NAME} is in {held.get(SSE2_NAME)}", flush=True)  # fmt: skip
    with tempfile.TemporaryDirectory(dir=BUILD) as t:
        loose = plant(
            f"{t}/loose",
            "without inlining",
            extra="-fno-inline",
            capabilities=CAPABILITIES,
        )
        found = [n for n in shared(loose) if "at::transformation::" in n]
        if not found:
            raise ValueError(
                "a build without inlining shares no function about numbers, so this test shows nothing"
            )
        print(f"no function about numbers is shared. Without inlining {len(found)} are, such as {found[0][:90]}", flush=True)  # fmt: skip
        reference = separate(f"{t}/own", capabilities)
        p = again(module, "calls", "--against", str(reference), "--capability", *capabilities)  # fmt: skip
    print(p.stdout.rstrip())
    if p.returncode:
        raise ValueError(f"exit {p.returncode}\n{p.stderr}")


def macro(capabilities):
    """Builds with FBCODE_CAFFE2, where random_(from, to) takes two words for other ranges and types.

    The wheel has no such kernels. So PyTorch's own source, compiled the same way, is the reference. The macro
    is set in the one header that asks for it here, since others then want a library that the wheel lacks.
    """
    fixed = (BLOCKS, "count.words == 2", "range_ >= 1ULL << 28")
    with tempfile.TemporaryDirectory(dir=BUILD) as t:
        for name in ("own", "blocks", "fixed"):
            Path(t, name).mkdir()
        own = plant(f"{t}/own", "macro", MACRO, capabilities={*capabilities, "AVX2"}, patched=False)  # fmt: skip
        blocks = plant(f"{t}/blocks", "macro", MACRO, capabilities=capabilities)
        wrong = plant(f"{t}/fixed", "a limit of its own", MACRO, fixed)
        for suite in ("calls", "refused"):
            p = again(blocks, suite, "--against", str(own), "--capability", *capabilities)  # fmt: skip
            print(p.stdout.rstrip(), flush=True)
            if p.returncode:
                raise ValueError(f"exit {p.returncode}\n{p.stderr}")
        few = ("calls", "--capability", "AVX2", "--large", "0")
        runs = {
            "the macro changes nothing": again(own, *few),
            "not caught: a limit of its own": again(wrong, *few, "--against", str(own)),
        }
        for name, p in runs.items():
            if p.returncode != 3:
                raise ValueError(f"{name}\n{p.stdout}{p.stderr}")
            print(p.stdout.rstrip())
    print("the macro changes PyTorch's numbers, the blocks follow it, and a limit of 2^28 in the header is caught")  # fmt: skip


def sanitizers(module):
    """The environment for a module with ASan. Python itself has none, so its library must come first."""
    listed = subprocess.run(["ldd", module], check=True, capture_output=True, text=True)
    asan = [x.split()[2] for x in listed.stdout.splitlines() if "libasan" in x]
    maps = Path("/proc/self/maps").read_text().split()
    cxx = sorted({x for x in maps if "libstdc++.so" in x})
    return {
        "LD_PRELOAD": " ".join(asan[:1] + cxx[:1]),
        "ASAN_OPTIONS": "detect_leaks=0:exitcode=99",
        "UBSAN_OPTIONS": "print_stacktrace=1",
    }


def sanitize(capabilities, part, seconds):
    """Calls on kernels with ASan and UBSan. Then two planted errors that only those can see.

    The reference is PyTorch's unpatched source with the same options, not the wheel. With SSE2 and these options,
    normal_ of a NaN mean and an infinite std gives some NaNs another sign than the wheel, with or without the patch.
    """
    with tempfile.TemporaryDirectory(dir=BUILD) as t:
        reference = separate(f"{t}/own", capabilities, SANITIZE)
        options = ("--sanitized", "--large", "1", "--seconds", str(seconds), "--against", str(reference))  # fmt: skip
        if part[0] == 0:
            module = Path(t, "blocks", "rng.so")
            module.parent.mkdir()
            build(BUILD / "headers", module.parent, SANITIZE)
            p = again(module, "calls", *options, "--capability", *capabilities, env=sanitizers(module))  # fmt: skip
            print(p.stdout.rstrip())
            if p.returncode or "runtime error" in p.stderr or "Sanitizer" in p.stderr:
                raise ValueError(f"exit {p.returncode}\n{p.stderr[-6000:]}")
            print("the sanitizers report nothing", flush=True)
        if part[0] != part[1] - 1:
            return
        for i, (name, *change, report) in enumerate(UNSEEN):
            p = again(plant(f"{t}/plain{i}", name, change), "calls", "--capability", "AVX2", "--large", "0")  # fmt: skip
            if p.returncode:
                raise ValueError(f"changes a result: {name}\n{p.stdout}{p.stderr}")
            module = plant(f"{t}/seen{i}", name, change, extra=SANITIZE)
            p = again(module, "calls", *options, "--capability", "AVX2", env=sanitizers(module))  # fmt: skip
            found = [x for x in p.stderr.splitlines() if report in x]
            if not p.returncode or not found:
                raise ValueError(f"not reported: {name}\n{p.stdout}{p.stderr[:3000]}")
            print(f"every result equal, but reported: {name}\n  {found[0].strip()}", flush=True)  # fmt: skip


def pair(text):
    i, n = map(int, text.split("/"))
    if not 0 <= i < n:
        raise ValueError(text)
    return i, n


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("suite", choices=("calls", "inputs", "refused", "fork", "flush", "threads", "own", "macro", "sanitize", "defects"))  # fmt: skip
    p.add_argument("--module", type=Path, help="another one than that of build-rng.sh")
    p.add_argument("--against", type=Path, help="a module to compare with, in place of the wheel")  # fmt: skip
    p.add_argument("--capability", nargs="*", default=CAPABILITIES)
    p.add_argument("--trials", type=int, default=3000)
    p.add_argument("--large", type=int, default=4, help="plans of 10^6 to 10^7 numbers per call")  # fmt: skip
    p.add_argument("--seconds", type=float, default=60)
    p.add_argument("--limit", type=float, default=20, help="seconds for a child")
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--first", type=int, choices=(0, 1), help="flush when the threads start. Without it both")  # fmt: skip
    p.add_argument("--sanitized", action="store_true", help="leave out odd addresses")
    p.add_argument("--only", default="", help="plant the defects whose name contains this")  # fmt: skip
    p.add_argument("--part", type=pair, default=(0, 1), help="I/N, one of N shares of the defects")  # fmt: skip
    a = p.parse_args()
    if a.module is None:
        a.module = current(BUILD / "rng.so")
    print(f"{a.suite} on {hashlib.sha256(a.module.read_bytes()).hexdigest()[:16]}")
    if a.suite == "defects":
        defects(a.only, a.part)
        return
    if a.suite == "sanitize":
        sanitize(a.capability, a.part, a.seconds)
        return
    if a.suite == "own":
        own(a.module, a.capability)
        return
    if a.suite == "macro":
        macro(a.capability)
        return
    if a.suite == "flush" and a.first is None:  # the threads start once in a process
        for first in "01":
            q = again(
                a.module, "flush", "--first", first, "--capability", *a.capability
            )
            print(q.stdout.rstrip(), q.stderr.rstrip(), sep="\n")
            if q.returncode:
                raise SystemExit(q.returncode)
        return
    module = load(a.module)
    if a.against:
        module = Against(load(a.against), module)
    for capability in a.capability:
        if a.suite == "inputs":
            passed = inputs(module, capability)
        elif a.suite == "refused":
            passed = refused(module, capability)
        elif a.suite == "fork":
            passed = fork(module, capability, a.limit)
        elif a.suite == "threads":
            passed = threads(module, capability)
        elif a.suite == "flush":
            passed = flush(module, capability, bool(a.first))
            passed = passed and noticed(module, capability)
        else:
            passed = calls(module, capability, a.seed, a.trials, a.large, a.seconds)
            passed = passed and edges(module, capability)
            passed = passed and infinite(module, capability)
            passed = passed and restored(module, capability)
            passed = passed and (a.sanitized or odd(module, capability))
            passed = passed and ends(module, capability)
        if not passed:
            raise SystemExit(3)


if __name__ == "__main__":
    main()
