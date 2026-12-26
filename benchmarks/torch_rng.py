"""Time PyTorch's CPU random fills with the wheel's kernels, with its source compiled here, and with the block kernels.

See torch-rng-plan.md. --check compares every output without timing. The kernels come from
benchmarks/pytorch/build-rng.sh, and its Python runs this file:
  direnv exec . build/torch-rng/venv/bin/python -B benchmarks/torch_rng.py --check
"""

import argparse
import ctypes as ct
import functools
import hashlib
import importlib.util
import math
import os
import sys
import time
from pathlib import Path
from typing import Any

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")

from fresh import fresh_libraries
from trial import Buffer, Session, digest

try:
    import torch  # ty: ignore[import-not-found]
except ModuleNotFoundError:  # torch_rng_evidence.py needs only the names
    torch: Any = None

BUILD = Path(os.environ.get("OUT", "build/torch-rng"))
SOURCES = Path(__file__).with_name("pytorch")
FILES = (
    *("BlockRandom.h", "block_random.patch", "build-rng.sh", "plain.py"),
    *("rng_kernels.cpp", "rng_kernels.h", "rng_module.cpp"),
)
SEEDS = (11, 29, 47)
# The wheel, and PyTorch's own source with the compiler and the flags of the patched kernels
BASELINES = ("stock", "unpatched")
LAYOUTS = ("rng", "rng-alt")
F32, F64, BF16 = "float32", "float64", "bfloat16"
FILLS = {
    "uniform-f32": (F32, lambda x, g: x.uniform_(-1, 1, generator=g)),
    "uniform-f64": (F64, lambda x, g: x.uniform_(-1, 1, generator=g)),
    "uniform-bf16": (BF16, lambda x, g: x.uniform_(-1, 1, generator=g)),
    "normal-f32": (F32, lambda x, g: x.normal_(0, 0.02, generator=g)),
    "normal-bf16": (BF16, lambda x, g: x.normal_(0, 0.02, generator=g)),
    "normal-f64": (F64, lambda x, g: x.normal_(generator=g)),
    "randint-i64": ("int64", lambda x, g: x.random_(0, 1000, generator=g)),
    "randint-u8": ("uint8", lambda x, g: x.random_(0, 256, generator=g)),
    "bernoulli-f32": (F32, lambda x, g: x.bernoulli_(0.1, generator=g)),
}
SMALL = ("uniform-f32", "normal-f32", "randint-i64")
SIZES = (1, 8, 16, 100, 624, 1000, 10_000)
LARGE = 1_000_000
# On AVX-512 the wheel runs its AVX2 kernels, so those are the baseline of both.
CAPABILITIES = ("AVX2", "AVX512", "DEFAULT")


def fills():
    """Name, capability, fill, size of a call, calls."""
    for capability in CAPABILITIES:
        tag = capability.lower()
        for name in SMALL if capability == "DEFAULT" else FILLS:
            yield f"{tag}-{name}-{LARGE}", capability, name, LARGE, 1
        for name in () if capability == "DEFAULT" else SMALL:
            for n in SIZES:
                calls = max(1, min(4096, 65536 // n))
                yield f"{tag}-{name}-{n}", capability, name, n, calls


def llama(dtype, layers):
    """A Llama 512 wide with new weights, as Transformers makes it."""
    from transformers import (  # ty: ignore[import-not-found]
        LlamaConfig,
        LlamaForCausalLM,
    )

    dtype = getattr(torch, dtype)
    config = LlamaConfig(
        vocab_size=32000, hidden_size=512, intermediate_size=1376, num_hidden_layers=layers,
        num_attention_heads=8, num_key_value_heads=8, tie_word_embeddings=True, dtype=dtype,
    )  # fmt: skip
    torch.set_default_dtype(dtype)
    try:
        return LlamaForCausalLM(config).state_dict().values()
    finally:
        torch.set_default_dtype(torch.float32)


def encoder():
    """Twelve encoder layers of ViT-S size, from torch.nn alone."""
    layer = torch.nn.TransformerEncoderLayer(384, 6, 1536, batch_first=True)
    stack = torch.nn.TransformerEncoder(layer, 12, enable_nested_tensor=False)
    for p in stack.parameters():  # as torch.nn.Transformer does
        if p.dim() > 1:
            torch.nn.init.xavier_uniform_(p)
    return stack.state_dict().values()


def products():
    """The loop of pytorch issue 22414."""
    total = torch.zeros(())
    for _ in range(2000):
        total = total + torch.rand(256, 20).mm(torch.rand(20, 20)).mean()
    return (total,)


def batches():
    """Flip, brightness, noise and mixup on batches of CIFAR size."""
    base = torch.linspace(0, 1, 256 * 3 * 32 * 32).view(256, 3, 32, 32)
    for _ in range(20):
        flip = torch.rand(256) < 0.5
        x = torch.where(flip[:, None, None, None], base.flip(3), base)
        x = x * (0.9 + 0.2 * torch.rand(256, 1, 1, 1)) + 0.05 * torch.randn_like(x)
        weight = torch.rand(256, 1, 1, 1)
        x = weight * x + (1 - weight) * x[torch.randperm(256)]
    return (x,)


def none():
    """A control without random numbers."""
    x = torch.linspace(0, 1, 1 << 20)
    for _ in range(20):
        x = x * 0.5 + 0.25
    return (x,)


PROGRAMS = {
    "llama": lambda: llama(F32, 6),
    "llama-bf16": lambda: llama(BF16, 4),
    "encoder": encoder,
    "products": products,
    "batches": batches,
    "none": none,
}


def built():
    """The compiler and the hashes that build-rng.sh wrote last, if every file still has its hash."""
    stamp = BUILD / "rng.sha256"
    if not stamp.is_file():
        raise ValueError(f"no {stamp}, run benchmarks/pytorch/build-rng.sh")
    compiler, *lines = stamp.read_text().splitlines()
    want = {name: sha for sha, name in map(str.split, lines)}
    now = {f: digest((SOURCES / f).read_bytes()) for f in FILES}
    now |= {f"{x}.so": digest((BUILD / f"{x}.so").read_bytes()) for x in LAYOUTS}
    if changed := sorted(f for f in now.keys() | want if now.get(f) != want.get(f)):
        raise ValueError(f"{changed} changed, run benchmarks/pytorch/build-rng.sh")
    return {"compiler": compiler.removeprefix("# "), "sha256": want}


@functools.cache
def load(path):
    spec = importlib.util.spec_from_file_location("rng", Path(path).resolve())
    if spec is None or spec.loader is None:
        raise ValueError(path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def raw(t):
    return memoryview(t.detach().contiguous().view(-1).view(torch.uint8).numpy())


def fill(module, capability, name, n, calls, seed):
    """The numbers of all calls, then the generator state."""
    dtype, call = FILLS[name]
    x, g = torch.empty((calls, n), dtype=getattr(torch, dtype)), torch.Generator()
    start = g.manual_seed(seed).get_state()
    rows, size = list(x), x.numel() * x.itemsize
    out = Buffer(size + len(start))

    def measure(arm, reps):
        module.use(f"{arm}-{capability}")
        x.view(torch.uint8).fill_(0x55)
        begin = time.perf_counter_ns()
        for _ in range(reps):
            g.set_state(start)
            for row in rows:
                call(row, g)
        elapsed = time.perf_counter_ns() - begin
        out.view[:size], out.view[size:] = raw(x), raw(g.get_state())
        return elapsed

    return out, measure, x.numel()


def programs():
    """Name, capability, program."""
    for name in PROGRAMS:
        yield f"avx2-{name}", "AVX2", name
    yield "avx512-llama", "AVX512", "llama"


def program(module, capability, name, seed):
    """A hash of every result and of the generator state."""
    out = Buffer(32)
    first, known = [], b""

    def measure(arm, reps):
        nonlocal first, known
        module.use(f"{arm}-{capability}")
        elapsed = 0
        for _ in range(reps):
            torch.manual_seed(seed)
            begin = time.perf_counter_ns()
            results = PROGRAMS[name]()
            elapsed += time.perf_counter_ns() - begin
        results = [t.detach().contiguous() for t in (*results, torch.get_rng_state())]
        if not same(results, first):
            h = hashlib.sha256()
            for t in results:
                h.update(raw(t))
            if not first:
                first, known = results, h.digest()
            out.view[:] = h.digest()
        else:
            out.view[:] = known
        return elapsed

    return out, measure, 1


def same(a, b):
    """Whether two lists of tensors hold the same bytes. Much faster than a hash."""
    compare = ct.CDLL(None).memcmp
    compare.argtypes = ct.c_void_p, ct.c_void_p, ct.c_size_t
    return len(a) == len(b) and all(
        x.nbytes == y.nbytes and not compare(x.data_ptr(), y.data_ptr(), x.nbytes)
        for x, y in zip(a, b, strict=True)
    )


def pair(session, label, seed, name, source, baseline, out, measure, units):
    measure(baseline, 1)
    want = bytes(out.view)
    if session:
        session.pair(
            label,
            seed,
            name,
            source,
            want,
            out,
            baseline,
            "block",
            measure,
            units=units,
        )
        return
    out.view[:] = bytes(255 - b for b in want)
    measure("block", 1)
    if out.view != want:
        raise ValueError(f"{label} {name} seed {seed}: other output than {baseline}")


def controls(module, work):
    """The workloads that never reach the five kernels: they finish on kernels that only fail."""
    module.use("trap")
    found = []
    for name, _, kind, *shape in work:
        try:
            if shape:
                dtype, call = FILLS[kind]
                call(
                    torch.empty(shape[0], dtype=getattr(torch, dtype)),
                    torch.Generator(),
                )
            else:
                PROGRAMS[kind]()
            found.append(name)
        except RuntimeError as e:
            if "a random kernel was reached" not in str(e):
                raise
    return found


def identity(kind, shape, seed):
    """What an archive keeps of a workload: a hash of its fill or program, size and seed, and the units of one time."""
    return digest(f"{kind} {shape} {seed}".encode()), math.prod(shape)


def drive(session, todo, copies):
    for layout, baseline, work in todo:
        label = layout.replace("rng", "bench-rng")
        for seed in SEEDS:
            module = load(copies.path(layout, seed))
            if module.avx512():
                raise ValueError("the wheel has AVX-512 kernels of its own")
            for name, capability, kind, *shape in work:
                source, _ = identity(kind, shape, seed)
                make = fill if shape else program
                pair(session, label, seed, name, source, baseline,
                     *make(module, capability, kind, *shape, seed))  # fmt: skip


def groups():
    """Workloads for one part of a session, each part 20 to 40 seconds long."""
    small = list(fills())
    pieces = [small[len(small) * i // 4 : len(small) * (i + 1) // 4] for i in range(4)]
    long = {"avx2-products", "avx2-batches", "avx2-none"}
    rest = list(programs())
    pieces += [[p] for p in rest if p[0] not in long]
    return [*pieces, [p for p in rest if p[0] in long]]


def plan(baselines=BASELINES):
    """The parts of a session: link order, baseline and workloads."""
    return [(x, b, g) for x in LAYOUTS for b in baselines for g in groups()]


PARTS = len(plan())


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check", action="store_true")
    p.add_argument("--out", type=Path)
    p.add_argument("--cpu", type=int)
    p.add_argument("--part", type=int, help="see parts.py")
    p.add_argument("--exploratory", action="store_true")
    p.add_argument("--only", nargs="*", help="workloads, with --exploratory or --check")
    a = p.parse_args()
    if a.check == bool(a.out) or (a.out and a.cpu is None):
        p.error("use --check, or --out with --cpu")
    if a.only and a.out and not a.exploratory:
        p.error("a session runs every workload")
    if a.part is not None and not 0 <= a.part < PARTS:
        p.error("no such part")
    torch.set_num_threads(1)
    todo = plan() if a.part is None else [plan()[a.part]]
    if a.only:
        todo = [
            (layout, baseline, [w for w in work if w[0] in a.only])
            for layout, baseline, work in todo
        ]
    stamp = built()
    layouts = list(dict.fromkeys(layout for layout, *_ in todo))
    libs = [BUILD / f"{layout}.so" for layout in layouts]
    copies = fresh_libraries(libs, SEEDS, directory=BUILD / "fresh")
    if any(copies.digests[x] != stamp["sha256"][f"{x}.so"] for x in layouts):
        raise ValueError("a module changed while it was copied")
    work = {w[0]: w for *_, work in todo for w in work}
    untouched = controls(load(copies.path(layouts[0], SEEDS[0])), work.values())
    session = None
    if a.out:
        session = Session(a.out, a.cpu, copies.paths, a.exploratory)
        wheel = Path(torch.__file__).parent / "lib/libtorch_cpu.so"
        session.metadata["build"], session.metadata["controls"] = stamp, untouched
        session.metadata["wheel"] = {
            "version": torch.__version__,
            "git": torch.version.git_version,
            "capability": torch.backends.cpu.get_cpu_capability(),
            "libtorch_cpu": digest(wheel.read_bytes()),
            "python": sys.version,
        }
    drive(session, todo, copies)
    if session:
        session.finish()
    else:
        print("every workload returns the bytes and the state of both baselines")
        print(f"controls, which never reach them: {untouched}")


if __name__ == "__main__":
    main()
