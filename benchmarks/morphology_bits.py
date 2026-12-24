"""Time the binary functions of scipy.ndimage with and without images packed into bits.

See morphology-bits-plan.md. benchmarks/scipy_ndimage/morphology.sh installs SciPy and
builds the arms. Run this with build/ndimage/venv/bin/python. --check compares every
output without timing.
"""

import argparse
import ctypes
import importlib.machinery
import importlib.util
import math
import os
import resource
import sys
import time
import types
from collections import Counter
from functools import lru_cache, partial
from importlib.metadata import version
from itertools import product
from pathlib import Path

for name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[name] = "1"
BUILD = Path("build/morphology")
sys.path.append(str(BUILD / "others"))

import cv2
import fill_voids
import numpy as np
import scipy
from fresh import fresh_libraries
from morphology_bits_cells import CONTROLS, PARTS, PLACES, SEEDS, inputs, plan, title
from scipy import ndimage
from skimage import morphology
from trial import Buffer, Session, digest

FRESH = BUILD / "fresh"
ARMS = ("stock", "again", "pass", "pass-alt")
SOURCES = [
    f"benchmarks/scipy_ndimage/{name}"
    for name in (
        "morphology.sh",
        "documented.patch",
        "bits.patch",
        "others.txt",
        "main.sha256",
        "requirements.txt",
        "shift_half.py",
        "unchanged.py",
        "unchanged_addresses.py",
    )
]
MODULES = [f"{BUILD}/nd_image-{arm}.so" for arm in ARMS]
PYTHON = [f"{BUILD}/morphology-{arm}.py" for arm in ("stock", "again", "pass")]
NOTES = [f"{BUILD}/{name}" for name in ("compiler", "unchanged", "offsets")]
# M_MMAP_THRESHOLD and M_TRIM_THRESHOLD of glibc. A program that runs for long keeps the
# memory that it freed. With the second limit every array comes from the operating system.
KEEP, NEW = ((-1, 1 << 30), (-3, 32 << 20)), ((-3, 1 << 16),)

LINE3 = np.ones(3, bool)
FULL2, FULL3 = np.ones((3, 3), bool), np.ones((3, 3, 3), bool)
TALL = np.ones((21, 1), bool)
CROSS = np.array([[0, 1, 0], [1, 1, 1], [0, 1, 0]], bool)
SIDE = np.arange(-5, 6)
DISK5 = np.less_equal(SIDE[:, None] ** 2 + SIDE**2, 25)


def binary(name, structure=None, **options):
    return lambda m, x, _: getattr(m, f"binary_{name}")(x, structure, **options)


def in_place(m, x, extra):
    np.copyto(extra, x)  # the call overwrites it
    return m.binary_erosion(extra, output=extra)


def surface(m, x, other):
    """For each element on the surface of one volume the distance to that of the other."""
    from_here, to = (a ^ m.binary_erosion(a) for a in (x, other))
    return m.distance_transform_edt(~to)[from_here]


# The calls of a module m on an image x, with what prepare() adds
CALLS = {
    "erosion": binary("erosion"),
    "dilation": binary("dilation"),
    "erosion-cross": binary("erosion", CROSS),
    "dilation-cross": binary("dilation", CROSS),
    "erosion-full": binary("erosion", FULL2),
    "dilation-full": binary("dilation", FULL2),
    "dilation-full-one": binary("dilation", FULL2),
    "erosion-full-3": binary("erosion", FULL2, iterations=3),
    "dilation-full-3": binary("dilation", FULL2, iterations=3),
    "erosion-disk5": binary("erosion", DISK5),
    "dilation-disk5": binary("dilation", DISK5),
    "erosion-5": binary("erosion", iterations=5),
    "dilation-5": binary("dilation", iterations=5),
    "dilation-3": binary("dilation", iterations=3),
    "dilation-last-axis": binary("dilation", LINE3, axes=-1),
    "opening": binary("opening"),
    "closing-3": binary("closing", iterations=3),
    "fill-holes": binary("fill_holes"),
    "propagation": lambda m, x, e: m.binary_propagation(e, mask=x),
    "same-erosion": lambda m, x, e: m.binary_erosion(x, e),
    "same-dilation": lambda m, x, e: m.binary_dilation(x, e),
    "masked-200": lambda m, x, e: m.binary_dilation(e[0], iterations=200, mask=e[1]),
    "erosion-masked": lambda m, x, e: m.binary_erosion(x, mask=e),
    "erosion-into-f8": lambda m, x, e: m.binary_erosion(x, output=e),
    "erosion-in-place": in_place,
    "erosion-new-memory": binary("erosion"),
    "erosion-cross-into": lambda m, x, e: m.binary_erosion(x, CROSS, output=e),
    "erosion-last-axis": binary("erosion", LINE3, axes=(-1,)),
    "erosion-last-axis-2": binary("erosion", LINE3, axes=(-1,), iterations=2),
    "erosion-last-axis-until": binary("erosion", LINE3, axes=(-1,), iterations=-1),
    "erosion-1x1x3": binary("erosion", np.ones((1, 1, 3), bool)),
    "erosion-3x1x1": binary("erosion", np.ones((3, 1, 1), bool)),
    "erosion-tall": binary("erosion", TALL, iterations=-1, border_value=1),
    "erosion-tall-3": binary("erosion", TALL, iterations=3, border_value=1),
    "erosion-tall-10": binary("erosion", TALL, iterations=10, border_value=1),
    "surface": surface,
    "chamfer": lambda m, x, _: m.distance_transform_cdt(x),
}


def opencv(structure, iterations=1):
    kernel = structure.view(np.uint8)
    return lambda x: cv2.erode(
        x.view(np.uint8),
        kernel,
        iterations=iterations,
        borderType=cv2.BORDER_CONSTANT,
        borderValue=0,
    )


# The same results from other libraries, as numbers that are 0 or not
ELSEWHERE = {
    ("opencv", "erosion"): opencv(CROSS),
    ("opencv", "erosion-cross"): opencv(CROSS),
    ("opencv", "erosion-disk5"): opencv(DISK5),
    ("opencv", "erosion-5"): opencv(CROSS, 5),
    ("skimage", "erosion"): lambda x: morphology.erosion(x, CROSS, mode="min"),
    ("skimage", "erosion-disk5"): lambda x: morphology.erosion(x, DISK5, mode="min"),
    ("fillvoids", "fill-holes"): lambda x: fill_voids.fill(x),
}


def elsewhere(call, x, _):
    return call(x)


def truth(y):
    """Another library's result, as SciPy would give it."""
    return np.asarray(y) != 0


def put(x, place):
    """A copy whose address is this one modulo 4096."""
    raw = np.empty(x.nbytes + 2 * 4096, np.uint8)
    at = (place - raw.ctypes.data) % 4096
    y = raw[at : at + x.nbytes].view(x.dtype).reshape(x.shape)
    y[...] = x
    return y


def path(n):
    """False along one path of width 1 that begins at the edge."""
    x = np.ones((n, n), bool)
    x[1:-1:2, 1:-1] = x[2:-2:4, -2] = x[4:-2:4, 1] = x[0, 1] = False
    return x


def place(seed, i):
    return (PLACES[seed] + 1040 * i) % 4096


def key(i, *rest):
    """What the random numbers of the i-th input start from."""
    return (*rest, i) if i else rest


@lru_cache(maxsize=32)
def smooth(start, shape):
    size = max(1.0, min(shape) / 40)
    r = np.random.default_rng(start)
    return ndimage.gaussian_filter(r.standard_normal(shape), size, mode="wrap") > 0


def blobs(shape, i, *start):
    """The i-th image with blobs. They go on smoothly over the edges.

    The first images are independent, until they have 4 Mi elements together. The others are
    these again, shifted around the edges by random amounts.
    """
    own = max(1, (1 << 22) // math.prod(shape))
    x = smooth(key(i % own, *start), shape)
    if i < own:
        return x
    r = np.random.default_rng(key(i, *start))
    return np.roll(x, r.integers(shape), range(len(shape)))


@lru_cache(maxsize=256)  # The next comparison often has the same images.
def table(shape, kind, seed, i=0):
    """The i-th image, at its place."""
    start, at = (seed, *shape), place(seed, i)
    name, _, form = kind.partition("-")
    if form == "strided":
        return put(blobs(tuple(2 * n for n in shape), i, *start), at)[::2, ::2]
    if name == "path":
        x = path(shape[0])
        return put(x.T if form == "across" else x, at)
    if name == "stripes":  # of 64 columns, 10 rows further down with each row
        rows, columns = np.indices(shape)
        return put((rows + 10 * columns) // 640 % 2 == 0, at)
    if name in ("true", "false"):
        return put(np.full(shape, name == "true"), at)
    if name == "noise":
        x = np.random.default_rng(key(i, *start)).random(shape) < 0.5
    else:
        x = blobs(shape, i, *start)
    if form in ("transposed", "mirrored"):
        x = put(x, at)
        return x.T if form == "transposed" else x[::-1, ::-1]
    return put(x.astype(form) if form else x, at)


def prepare(call, x, seed, i=0):
    """What a call needs besides the image: a structure, a mask, seeds or an output."""
    start, at = (seed, 1, *x.shape), place(seed, i)
    r = np.random.default_rng(key(i, *start))
    if call.startswith("same-"):
        return r.random(x.shape) < 0.9
    if call == "propagation":
        return put(x & (r.random(x.shape) < 0.001), at)
    if call == "erosion-masked":
        return put(r.random(x.shape) < 0.7, at)
    if call == "masked-200":
        return put(np.indices(x.shape).sum(0) < 3, at), put(~x, at)
    if call == "surface":
        return put(blobs(x.shape, i, *start), at)
    if call == "erosion-into-f8":
        return put(np.zeros(x.shape), at)
    if call in ("erosion-in-place", "erosion-cross-into"):
        return put(np.zeros_like(x), at)
    return None


def allocate(limits):
    libc = ctypes.CDLL(None)
    for key, value in limits:
        if libc.mallopt(key, value) != 1:
            raise ValueError("this C library has no such limit")


def load(library, source):
    """Another copy of scipy.ndimage._morphology that uses this copy of _nd_image."""
    name = "scipy.ndimage._nd_image"
    loader = importlib.machinery.ExtensionFileLoader(name, str(library.resolve()))
    spec = importlib.util.spec_from_file_location(name, library, loader=loader)
    compiled = importlib.util.module_from_spec(spec)
    loader.exec_module(compiled)
    module = types.ModuleType("scipy.ndimage._morphology")
    module.__package__ = "scipy.ndimage"
    exec(compile(source.read_text(), str(source), "exec"), module.__dict__)  # noqa: S102
    module._nd_image = compiled
    return module


def arms_of(copies, seed):
    return {
        arm: load(
            copies.path(f"nd_image-{arm}", seed),
            BUILD / f"morphology-{arm.removesuffix('-alt')}.py",
        )
        for arm in ARMS
    }


def built():
    """The hashes of the last build, if its sources and modules are still the same."""
    advice = "run benchmarks/scipy_ndimage/morphology.sh"
    stamp = BUILD / "stamp"
    if not stamp.is_file():
        raise ValueError(f"no finished build, {advice}")
    lines = (line.split("  ", 1) for line in stamp.read_text().splitlines())
    found = {path: sha for sha, path in lines}
    if set(found) != {*SOURCES, *MODULES, *PYTHON, *NOTES}:
        raise ValueError(f"the stamp lists other files, {advice}")
    for path, sha in found.items():
        if digest(Path(path).read_bytes()) != sha:
            raise ValueError(f"{path} is not that of the build, {advice}")
    return found


class Watch:
    """Stands in for a module and notes the functions that a call takes from it."""

    def __init__(self, module):
        self.module, self.names = module, set()

    def __getattr__(self, name):
        self.names.add(name)
        return getattr(self.module, name)


def words(y):
    """What a call returns, as one hash."""
    y = np.asarray(y)
    return digest(f"{y.dtype.str} {y.shape} ".encode() + y.tobytes()).encode()


def faults():
    return resource.getrusage(resource.RUSAGE_THREAD).ru_minflt


def given(cell, seed, i=0):
    """The arguments of a call with the i-th input."""
    name, shape, kind = cell
    x = table(shape, kind, seed, i)
    return x, prepare(name, x, seed, i)


def watched(module, name, x, extra):
    """What a call returns, and the functions that it takes from the compiled module."""
    compiled = module._nd_image
    watch = module._nd_image = Watch(compiled)
    try:
        return CALLS[name](module, x, extra), sorted(watch.names)
    finally:
        module._nd_image = compiled


def run(session, arms, seed, cell, pairs):
    """Compare these pairs of arms.

    Every arm must give the wheel's result for every input. Where another library gives another
    one, its pair leaves the input out, and the record names it.

    All arms take the same inputs in the same order. In a pair the second arm is half a round
    ahead, or it would find each input in the cache that the first arm has just used.
    """
    name = cell[0]
    every = [given(cell, seed, i) for i in range(inputs(cell))]
    calls = {arm: partial(CALLS[name], m) for arm, m in arms.items()}
    for lib, _ in pairs:
        if lib not in arms:
            calls[lib] = partial(elsewhere, ELSEWHERE[lib, name])

    def result(arm, y):
        return words(y if arm in arms else truth(y))

    want = [result("stock", calls["stock"](*one)) for one in every]
    other = {}  # the inputs for which an arm gives something else
    for arm in sorted({arm for pair in pairs for arm in pair} - {"stock"}):
        other[arm] = [
            i for i, one in enumerate(every) if result(arm, calls[arm](*one)) != want[i]
        ]
        # A library that differs more often does something else
        if other[arm] and (arm in arms or 4 * len(other[arm]) > len(every)):
            raise ValueError(
                f"{title(cell)} {arm} seed {seed} input {other[arm][0]}: outputs differ"
            )
    if session is None:
        return
    hashes = [digest(x.tobytes()).encode() for x, _ in every]
    out = Buffer(64)
    count = Counter()  # page faults
    turn = Counter()  # the next input of each arm

    def measure(arm, reps):
        call = calls[arm]
        old, turn[arm] = turn[arm], turn[arm] + reps
        todo = [every[some[i % len(some)]] for i in range(old, turn[arm])]
        before = faults()
        begin = time.monotonic_ns()
        for x, extra in todo:
            y = call(x, extra)
        elapsed = time.monotonic_ns() - begin
        count[arm] += faults() - before
        found = result(arm, y)
        right = found == want[some[(turn[arm] - 1) % len(some)]]
        out.view[:] = whole if right else found
        return elapsed

    if name.endswith("new-memory"):
        allocate(NEW)
    first = every[0][0]
    at = 0  # A pair goes on where the last one stopped.
    for base, new in pairs:
        count.clear()
        left = other.get(base, [])
        some = [i for i in range(len(every)) if i not in left]
        whole = digest(b"".join(want[i] for i in some)).encode()
        source = digest(b"".join(hashes[i] for i in some))
        turn[base], turn[new] = at, at + len(some) // 2
        stats = session.pair(
            *("ndimage", seed, title(cell), source, whole, out, base, new, measure),
            units=first.size,
        )
        # Only to explain a slow run
        stats["faults"] = [count[base], count[new]]
        stats["place"] = first.ctypes.data % 4096
        stats["inputs"], stats["left_out"] = len(some), left
        at = turn[base]
    allocate(KEEP)


def drive(session, todo, copies, unchanged):
    """Run the comparisons. Returns the functions of the module that each call takes."""
    found, arms = {}, {seed: arms_of(copies, seed) for seed in SEEDS}
    for seed, (cell, _) in product(SEEDS, todo):  # before the first time is taken
        _, names = watched(arms[seed]["stock"], cell[0], *given(cell, seed))
        if found.setdefault(title(cell), names) != names:
            raise ValueError(f"{title(cell)}: other functions with seed {seed}")
    planned(found, todo, unchanged)
    for seed, (cell, pairs) in product(SEEDS, todo):
        run(session, arms[seed], seed, cell, pairs)
    return found


def controls(functions, unchanged):
    """The calls that take only functions whose machine code the patch leaves alone."""
    return sorted(cell for cell, names in functions.items() if names <= unchanged)


def planned(functions, todo, unchanged):
    """Require the controls of the plan. Another build could make others."""
    same = controls({k: set(v) for k, v in functions.items()}, set(unchanged))
    if same != sorted(title(c) for c, _ in todo if c in CONTROLS):
        raise ValueError(f"other controls than planned: {same}")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check", action="store_true")
    p.add_argument("--out", type=Path)
    p.add_argument("--cpu", type=int)
    p.add_argument("--exploratory", action="store_true")
    p.add_argument("--part", type=int, help="see parts.py")
    a = p.parse_args()
    if a.check == bool(a.out) or (a.out and a.cpu is None):
        p.error("use --check, or --out with --cpu")
    if a.part is not None and not 0 <= a.part < PARTS:
        p.error("no such part")
    todo = plan(a.part)
    artifacts = built()
    unchanged = (BUILD / "unchanged").read_text().split()
    copies = fresh_libraries(map(Path, MODULES), SEEDS, directory=FRESH)
    cv2.setNumThreads(1)
    allocate(KEEP)
    session = None
    if a.out:
        session = Session(a.out, a.cpu, copies.paths, a.exploratory)
        session.metadata["artifacts"] = artifacts
        session.metadata["unchanged"] = unchanged
        session.metadata["packages"] = {
            "python": sys.version,
            "numpy": np.__version__,
            "scipy": scipy.__version__,
            "opencv": cv2.__version__,
            "compiler": (BUILD / "compiler").read_text().strip(),
            **{name: version(name) for name in ("scikit-image", "fill-voids")},
        }
    functions = drive(session, todo, copies, unchanged)
    if session:
        session.metadata["functions"] = functions
        session.finish()
    else:
        count = len(SEEDS) * sum(inputs(cell) for cell, _ in todo)
        print(
            f"{count} calls of each of {len(ARMS)} modules give what the wheel gives. "
            f"Controls: {sum(c in CONTROLS for c, _ in todo)}, as planned"
        )


if __name__ == "__main__":
    main()
