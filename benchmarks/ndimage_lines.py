"""Time the 1-D filters of scipy.ndimage, with and without groups of 16 lines.

See ndimage-lines-plan.md. benchmarks/scipy_ndimage/build.sh installs SciPy and builds the
modules. Run this with build/ndimage/venv/bin/python. --check compares every output
without timing.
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
from ndimage_lines_cells import CONTROLS, PARTS, SEEDS, plan, title
from scipy import ndimage
from scipy.ndimage import _filters, _interpolation
from skimage import data, feature, filters, metrics
from trial import Buffer, Session, digest

BUILD = Path("build/ndimage")
FRESH = BUILD / "fresh"
ARMS = ("stock", "again", "pass", "pass-alt")
SOURCES = [
    f"benchmarks/scipy_ndimage/{name}"
    for name in (
        "build.sh",
        "lines.patch",
        "main.sha256",
        "requirements.txt",
        "shift.py",
        "unchanged.py",
    )
]
MODULES = [f"{BUILD}/nd_image-{arm}.so" for arm in ARMS]
NOTES = [f"{BUILD}/{name}" for name in ("compiler", "unchanged")]


def spline1d(x, axis):
    return ndimage.spline_filter1d(x, 3, axis, np.result_type(x, np.float64))


CALLS = {
    "gaussian1": lambda x: ndimage.gaussian_filter(x, 1),
    "gaussian1-color": lambda x: ndimage.gaussian_filter(x, (1, 1, 0)),
    "gaussian2": lambda x: ndimage.gaussian_filter(x, 2),
    "uniform5": lambda x: ndimage.uniform_filter(x, 5),
    # The result is double or, for complex numbers, complex double.
    "spline3": lambda x: ndimage.spline_filter(x, 3, np.result_type(x, np.float64)),
    "correlate3-0": lambda x: ndimage.correlate1d(x, [1.0, 2.0, 1.0], 0),
    "correlate3-1": lambda x: ndimage.correlate1d(x, [1.0, 2.0, 1.0], 1),
    "box3-0": lambda x: ndimage.uniform_filter1d(x, 3, 0),
    "box3-1": lambda x: ndimage.uniform_filter1d(x, 3, 1),
    "sobel3-0": lambda x: ndimage.correlate1d(x, [-1.0, 0.0, 1.0], 0),
    "sobel3-1": lambda x: ndimage.correlate1d(x, [-1.0, 0.0, 1.0], 1),
    "spline3-0": lambda x: spline1d(x, 0),
    "spline3-1": lambda x: spline1d(x, 1),
    "minimum3-0": lambda x: ndimage.minimum_filter1d(x, 3, 0),
    "minimum3-1": lambda x: ndimage.minimum_filter1d(x, 3, 1),
    "maximum3": lambda x: ndimage.maximum_filter(x, 3),
    "median3": lambda x: ndimage.median_filter(x, 3),
    "canny1": lambda x: feature.canny(x, 1),
    "canny2": lambda x: feature.canny(x, 2),
    "ssim": lambda x: metrics.structural_similarity(x, x[::-1], data_range=1.0),
    "skimage-gaussian1": lambda x: filters.gaussian(x, 1),
    "zoom-half": lambda x: ndimage.zoom(x, 0.5, order=3),
    "zoom-double": lambda x: ndimage.zoom(x[::2, ::2], 2, order=3),
    "rotate30": lambda x: ndimage.rotate(x, 30, order=3),
}


def table(shape, kind, seed):
    r = np.random.default_rng([seed, *shape])
    if kind == "camera":  # a photograph, with a little noise that depends on the seed
        x = data.camera() / 255.0 + 0.01 * r.standard_normal(shape)
        return x.clip(0, 1)
    if kind == "u1":
        return r.integers(0, 256, shape, np.uint8)
    if kind == "c8":
        x = r.standard_normal((*shape, 2), np.float32)
        return x.view(np.complex64)[..., 0]
    if kind.startswith("channel-"):  # one colour of an image
        return table((*shape, 3), kind.removeprefix("channel-"), seed)[..., 0]
    if kind == "field-f4":  # of an array of records of 12 bytes
        whole = np.zeros(shape, [("a", np.float32), ("b", np.float64)])
        whole["a"] = r.standard_normal(shape, np.float32)
        return whole["a"]
    if kind == "every-second-f4":
        whole = r.standard_normal([2 * n for n in shape], np.float32)
        return whole[tuple(slice(None, None, 2) for _ in shape)]
    x = r.standard_normal(shape, {"f8": np.float64}.get(kind, np.float32))
    return np.asfortranarray(x) if kind == "fortran-f4" else x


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
    advice = "run benchmarks/scipy_ndimage/build.sh"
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
    x, call = table(shape, kind, seed), CALLS[name]
    watch = Watch(arms["stock"])
    use(watch)
    want = words(call(x))
    out = Buffer(len(want))
    count = Counter()  # page faults

    def measure(arm, reps):
        use(arms[arm])
        before = faults()
        begin = time.monotonic_ns()
        for _ in range(reps):
            y = call(x)
        elapsed = time.monotonic_ns() - begin
        count[arm] += faults() - before
        out.view[:] = words(y)
        return elapsed

    if session is None:
        for arm in arms:
            measure(arm, 1)
            if out.view != want:
                raise ValueError(f"{title(cell)} {arm} seed {seed}: outputs differ")
        return sorted(watch.names)
    source = digest(x.tobytes())
    for base, new in pairs:
        count.clear()
        stats = session.pair(
            *("ndimage", seed, title(cell), source, want, out, base, new, measure),
            units=x.size,
        )
        stats["faults"] = [count[base], count[new]]  # only to explain a slow run
    return sorted(watch.names)


def drive(session, todo, copies):
    """Run the comparisons. Returns the functions of the module that each call takes."""
    found = {}
    for seed in SEEDS:
        arms = {arm: load(copies.path(f"nd_image-{arm}", seed)) for arm in ARMS}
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
    session = None
    if a.out:
        session = Session(a.out, a.cpu, copies.paths, a.exploratory)
        session.metadata["artifacts"] = artifacts
        session.metadata["unchanged"] = unchanged
        session.metadata["packages"] = {
            "python": sys.version,
            "numpy": np.__version__,
            "scipy": scipy.__version__,
            "scikit-image": skimage.__version__,
            "compiler": (BUILD / "compiler").read_text().strip(),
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
