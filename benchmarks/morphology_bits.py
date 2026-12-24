"""Time the binary functions of scipy.ndimage with and without images packed into bits.

See morphology-bits-plan.md. benchmarks/scipy_ndimage/morphology.sh installs SciPy and
builds the arms. Run this with build/ndimage/venv/bin/python. --check compares every
output without timing.
"""

import argparse
import ctypes
import importlib.machinery
import importlib.util
import os
import resource
import sys
import time
import types
from collections import Counter
from functools import partial
from importlib.metadata import version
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
from morphology_bits_cells import CONTROLS, PARTS, PLACES, SEEDS, plan, title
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


def blobs(r, shape):
    size = max(1.0, min(shape) / 40)
    return ndimage.gaussian_filter(r.standard_normal(shape), size, mode="wrap") > 0


def table(shape, kind, seed):
    """The image, at the place of this seed."""
    r = np.random.default_rng([seed, *shape])
    name, _, form = kind.partition("-")
    if form == "strided":
        return put(blobs(r, [2 * n for n in shape]), PLACES[seed])[::2, ::2]
    if name == "path":
        x = path(shape[0])
        return put(x.T if form == "across" else x, PLACES[seed])
    if name in ("true", "false"):
        return put(np.full(shape, name == "true"), PLACES[seed])
    x = r.random(shape) < 0.5 if name == "noise" else blobs(r, shape)
    if form in ("transposed", "mirrored"):
        x = put(x, PLACES[seed])
        return x.T if form == "transposed" else x[::-1, ::-1]
    return put(x.astype(form) if form else x, PLACES[seed])


def prepare(call, x, seed):
    """What a call needs besides the image: a structure, a mask, seeds or an output."""
    r = np.random.default_rng([seed, 1, *x.shape])
    place = PLACES[seed]
    if call.startswith("same-"):
        return r.random(x.shape) < 0.9
    if call == "propagation":
        return put(x & (r.random(x.shape) < 0.001), place)
    if call == "erosion-masked":
        return put(r.random(x.shape) < 0.7, place)
    if call == "masked-200":
        return put(np.indices(x.shape).sum(0) < 3, place), put(~x, place)
    if call == "surface":
        return put(blobs(r, x.shape), place)
    if call == "erosion-into-f8":
        return put(np.zeros(x.shape), place)
    return put(np.zeros_like(x), place) if call == "erosion-in-place" else None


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


def run(session, arms, seed, cell, pairs):
    """Compare these pairs of arms. Returns the functions of the module that the call takes."""
    name, shape, kind = cell
    x = table(shape, kind, seed)
    extra = prepare(name, x, seed)
    calls = {arm: partial(CALLS[name], m, x, extra) for arm, m in arms.items()}
    for lib, _ in pairs:
        if lib not in arms:
            calls[lib] = partial(ELSEWHERE[lib, name], x)
    old = arms["stock"]
    compiled = old._nd_image
    watch = old._nd_image = Watch(compiled)
    try:
        want = words(calls["stock"]())
    finally:
        old._nd_image = compiled
    out = Buffer(len(want))
    count = Counter()  # page faults

    def measure(arm, reps):
        call = calls[arm]
        before = faults()
        begin = time.monotonic_ns()
        for _ in range(reps):
            y = call()
        elapsed = time.monotonic_ns() - begin
        count[arm] += faults() - before
        out.view[:] = words(y if arm in arms else np.asarray(y) != 0)
        return elapsed

    if session is None:
        for arm in calls:
            measure(arm, 1)
            if out.view != want:
                raise ValueError(f"{title(cell)} {arm} seed {seed}: outputs differ")
        return sorted(watch.names)
    source = digest(x.tobytes())
    if name.endswith("new-memory"):
        allocate(NEW)
    for base, new in pairs:
        count.clear()
        stats = session.pair(
            *("ndimage", seed, title(cell), source, want, out, base, new, measure),
            units=x.size,
        )
        # Only to explain a slow run
        stats["faults"] = [count[base], count[new]]
        stats["place"] = x.ctypes.data % 4096
    allocate(KEEP)
    return sorted(watch.names)


def drive(session, todo, copies):
    """Run the comparisons. Returns the functions of the module that each call takes."""
    found = {}
    for seed in SEEDS:
        arms = arms_of(copies, seed)
        for cell, pairs in todo:
            names = run(session, arms, seed, cell, pairs)
            if found.setdefault(title(cell), names) != names:
                raise ValueError(f"{title(cell)}: other functions with another seed")
    return found


def controls(functions, unchanged):
    """The calls that take only functions whose machine code the patch leaves alone."""
    return sorted(cell for cell, names in functions.items() if names <= unchanged)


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
    functions = drive(session, todo, copies)
    same = controls({k: set(v) for k, v in functions.items()}, set(unchanged))
    if same != sorted(title(c) for c, _ in todo if c in CONTROLS):
        raise ValueError(f"other controls than planned: {same}")
    if session:
        session.metadata["functions"] = functions
        session.finish()
    else:
        count = len(SEEDS) * len(todo)
        print(
            f"{count} calls of {len(ARMS)} modules give what the wheel gives. Controls: {same}"
        )


if __name__ == "__main__":
    main()
