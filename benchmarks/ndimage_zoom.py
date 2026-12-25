"""Time zoom, shift, rotate, affine_transform and map_coordinates of scipy.ndimage, with and
without several output elements side by side.

See ndimage-zoom-plan.md. benchmarks/scipy_zoom/build.sh installs SciPy and builds the modules.
Run this with build/ndimage-zoom/venv/bin/python. --check compares every output without timing.
"""

import argparse
import importlib.machinery
import importlib.util
import os
import resource
import sys
import time
from collections import Counter
from pathlib import Path

for name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[name] = "1"

import numpy as np
import scipy
import skimage
from fresh import fresh_libraries
from ndimage_zoom_cells import (
    CONTROLS,
    MOST,
    PARTS,
    SEEDS,
    other_versions,
    plan,
    title,
    turns,
)
from scipy import ndimage
from scipy.ndimage import _filters, _interpolation
from skimage import transform
from trial import Buffer, Session, digest

BUILD = Path("build/ndimage-zoom")
FRESH = BUILD / "fresh"
ARMS = ("stock", "main", "pass", "pass-alt")
SOURCES = [
    *(
        f"benchmarks/scipy_zoom/{name}"
        for name in (
            "build.sh",
            "lanes.patch",
            "main.sha256",
            "plain.py",
            "requirements.txt",
        )
    ),
    "benchmarks/scipy_ndimage/shift.py",
    "benchmarks/scipy_ndimage/unchanged.py",
    "benchmarks/scipy_ndimage/unchanged_addresses.py",
]
MODULES = [f"{BUILD}/nd_image-{arm}.so" for arm in ARMS]
NOTES = [f"{BUILD}/{name}" for name in ("compiler", "unchanged")]
RAW = {"prefilter": False}


def simple(function, *args, **options):
    """A call without preparation."""
    return lambda x, _: lambda: function(x, *args, **options)


def free(spread, order, **options):
    """map_coordinates at one point near each element (spread 0), or far around the image."""

    def prepare(x, r):
        if spread:
            c = r.random((2, *x.shape)) * 4 * x.shape[0] - 1.5 * x.shape[0]
        else:
            c = np.mgrid[: x.shape[0], : x.shape[1]] + 3 * r.random((2, *x.shape)) - 1.5
        return lambda: ndimage.map_coordinates(x, c, order=order, **options)

    return prepare


def points(count, order):
    """map_coordinates at a few points inside of the image."""

    def prepare(x, r):
        c = r.random((x.ndim, count)) * (np.array(x.shape)[:, None] - 1)
        return lambda: ndimage.map_coordinates(x, c, order=order)

    return prepare


def affine(order, **options):
    """A volume turned and stretched a little."""

    def prepare(x, r):
        matrix = np.eye(3) + 0.1 * r.random((3, 3))
        return lambda: ndimage.affine_transform(x, matrix, order=order, **options)

    return prepare


def resize(x, _):
    shape = [3 * n // 2 for n in x.shape]
    return lambda: transform.resize(x, shape, 3)


zoom, rotate, shift = ndimage.zoom, ndimage.rotate, ndimage.shift
# Each takes the input and random numbers, and returns the call to time.
CALLS = {
    "zoom2-0": simple(zoom, 2, order=0),
    "zoom2-1": simple(zoom, 2, order=1),
    "zoom2-3": simple(zoom, 2, order=3),
    "zoom2-3-raw": simple(zoom, 2, order=3, **RAW),
    "zoom2-grid-constant-1": simple(
        zoom, 2, order=1, mode="grid-constant", grid_mode=True
    ),
    "half-1": simple(zoom, 0.5, order=1),
    "half-3-raw": simple(zoom, 0.5, order=3, **RAW),
    "tenth-1": simple(zoom, 0.1, order=1),
    "image2-1": simple(zoom, (2, 2, 1), order=1),
    "wide2-1": simple(zoom, (1, 2), order=1),
    "tall2-1": simple(zoom, (2, 1), order=1),
    "shift.5-0": simple(shift, 0.5, order=0),
    "shift.5-1": simple(shift, 0.5, order=1),
    "shift2.5-1": simple(shift, 2.5, order=1),
    "shift2.5-3": simple(shift, 2.5, order=3),
    "rotate30-0": simple(rotate, 30, order=0),
    "rotate30-1": simple(rotate, 30, order=1),
    "rotate30-2-raw": simple(rotate, 30, order=2, **RAW),
    "rotate30-3": simple(rotate, 30, order=3),
    "rotate30-nearest-1": simple(rotate, 30, order=1, mode="nearest"),
    "rotate30-same-0": simple(rotate, 30, order=0, reshape=False),
    "rotate30-same-1": simple(rotate, 30, order=1, reshape=False),
    "map-0": free(0, 0),
    "map-1": free(0, 1),
    "map-3-raw": free(0, 3, **RAW),
    "far-constant-1": free(1, 1),
    "far-reflect-1": free(1, 1, mode="reflect"),
    "far-grid-constant-1": free(1, 1, mode="grid-constant"),
    "far-nearest-3-raw": free(1, 3, mode="nearest", **RAW),
    "points1-1": points(1, 1),
    "points8-0": points(8, 0),
    "points8-1": points(8, 1),
    "points10-1": points(10, 1),
    "points100-0": points(100, 0),
    "points100-1": points(100, 1),
    "points1000-1": points(1000, 1),
    "affine-1": affine(1),
    "affine-3-raw": affine(3, **RAW),
    "skimage-resize-3": resize,
    "gaussian1": simple(ndimage.gaussian_filter, 1),
    "uniform5": simple(ndimage.uniform_filter, 5),
    "spline3": simple(ndimage.spline_filter, 3),
}


def table(shape, kind, seed, number=0):
    """One of the inputs in turn, and the random numbers for its coordinates."""
    r = np.random.default_rng([seed, number, *shape])
    if kind == "u1":
        return r.integers(0, 256, shape, np.uint8), r
    return r.random(shape, {"f8": np.float64, "f4": np.float32}[kind]), r


def load(path):
    """Import another copy of scipy.ndimage._nd_image."""
    name = "scipy.ndimage._nd_image"
    loader = importlib.machinery.ExtensionFileLoader(name, str(path.resolve()))
    spec = importlib.util.spec_from_file_location(name, path, loader=loader)
    module = importlib.util.module_from_spec(spec)
    loader.exec_module(module)
    return module


def use(module):
    _filters._nd_image = _interpolation._nd_image = module


def built():
    """The hashes of the last build, if its sources and modules are still the same."""
    advice = "run benchmarks/scipy_zoom/build.sh"
    stamp = BUILD / "stamp"
    if not stamp.is_file():
        raise ValueError(f"no finished build, {advice}")
    lines = (line.split("  ", 1) for line in stamp.read_text().splitlines())
    found = {path: sha for sha, path in lines}
    if set(found) != {*SOURCES, *MODULES, *NOTES}:
        raise ValueError(f"the stamp lists other files, {advice}")
    for path, sha in found.items():
        if digest(Path(path).read_bytes()) != sha:
            raise ValueError(f"{path} is not that of the build, {advice}")
    return found


def installed():
    """The versions of what is timed. The packages must be those of requirements.txt."""
    packages = {
        "python": sys.version,
        "numpy": np.__version__,
        "scipy": scipy.__version__,
        "scikit-image": skimage.__version__,
        "compiler": (BUILD / "compiler").read_text().strip(),
    }
    requirements = Path("benchmarks/scipy_zoom/requirements.txt").read_text()
    if wrong := other_versions(packages, requirements):
        raise ValueError(f"not the versions of requirements.txt: {', '.join(wrong)}")
    return packages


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


def run(session, arms, seed, cell, pairs, first=1):
    """Compare these pairs of arms. Returns the functions of the module that the call takes.
    Without a session compare what they return for the first inputs, without a clock."""
    name, shape, kind = cell
    number = turns(cell) if session else min(first, turns(cell))
    inputs = [table(shape, kind, seed, i) for i in range(number)]
    calls = [CALLS[name](x, random) for x, random in inputs]
    watch = Watch(arms[pairs[0][0]])
    use(watch)
    one = words(calls[0]())
    if session is None:
        wants = []
        for arm in sorted({arm for pair in pairs for arm in pair}):
            use(arms[arm])
            found = [words(call()) for call in calls]
            wants = wants or found
            if found != wants or found[0] != one:
                raise ValueError(f"{title(cell)} {arm} seed {seed}: outputs differ")
        return sorted(watch.names)
    # The fastest arm says what every other has to return. --check compares all with main.
    use(arms["pass"])
    wants = [words(call()) for call in calls]
    want = digest(b"".join(wants)).encode()
    out = Buffer(len(want))
    source = digest("".join(digest(x.tobytes()) for x, _ in inputs).encode())
    count = Counter()  # page faults
    place = {}  # the next input of an arm

    def measure(arm, reps):
        use(arms[arm])
        todo = [(place[arm] + i) % number for i in range(reps)]
        place[arm] += reps
        some = [calls[i] for i in todo]
        before = faults()
        begin = time.monotonic_ns()
        for call in some:
            y = None  # so that every call finds the memory of the last result free
            y = call()
        elapsed = time.monotonic_ns() - begin
        count[arm] += faults() - before
        out.view[:] = want if words(y) == wants[todo[-1]] else bytes(len(want))
        return elapsed

    for base, new in pairs:
        count.clear()
        # Half a round apart, so that no arm finds an input that the other has just read
        place.update({base: 0, new: number // 2})
        stats = session.pair(
            *("ndimage-zoom", seed, title(cell), source, want, out, base, new, measure),
            units=inputs[0][0].size,
        )
        stats["inputs"] = number
        stats["faults"] = [count[base], count[new]]  # only to explain a slow run
    return sorted(watch.names)


def drive(session, todo, copies, first=1):
    """Run the comparisons. Returns the functions of the module that each call takes."""
    found = {}
    for seed in SEEDS:
        arms = {arm: load(copies.path(f"nd_image-{arm}", seed)) for arm in ARMS}
        for cell, pairs in todo:
            names = run(session, arms, seed, cell, pairs, first)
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
    artifacts, packages = built(), installed()
    unchanged = (BUILD / "unchanged").read_text().split()
    copies = fresh_libraries(map(Path, MODULES), SEEDS, directory=FRESH)
    # Once without a clock: a fault that shows here must not cost a timed run.
    functions = drive(None, todo, copies, MOST if a.check else 1)
    same = controls({k: set(v) for k, v in functions.items()}, set(unchanged))
    if same != sorted(title(c) for c, _ in todo if c in CONTROLS):
        raise ValueError(f"other controls than planned: {same}")
    if a.out:
        session = Session(a.out, a.cpu, copies.paths, a.exploratory)
        session.metadata["artifacts"] = artifacts
        session.metadata["unchanged"] = unchanged
        session.metadata["packages"] = packages
        if drive(session, todo, copies) != functions:
            raise ValueError("other functions than in the check")
        session.metadata["functions"] = functions
        session.finish()
    else:
        print(
            f"{len(SEEDS) * sum(turns(c) for c, _ in todo)} calls, all inputs of {len(todo)} "
            f"comparisons, give the same words in all arms that the plan compares. "
            f"Controls: {same}"
        )


if __name__ == "__main__":
    main()
