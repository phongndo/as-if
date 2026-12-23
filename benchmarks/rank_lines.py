"""Time SciPy's median filter for windows along one axis, with and without the 1-D filter.

See rank-lines-plan.md. benchmarks/rank_lines/build.sh installs SciPy and writes the
modules. Run this with build/rank_lines/venv/bin/python. --check compares every output
without timing.
"""

import argparse
import importlib.machinery
import importlib.metadata
import importlib.util
import os
import sys
import time
import warnings
from pathlib import Path

for name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "NUMBA_NUM_THREADS"):
    os.environ[name] = "1"

import librosa
import numpy as np
import scipy
from algotom.prep import removal
from fresh import fresh_libraries
from rank_lines_cells import PARTS, PROGRAMS, SEEDS, plan, title
from scipy import ndimage
from scipy.ndimage import _filters
from trial import Buffer, Session, digest

BUILD = Path("build/rank_lines")
FRESH = BUILD / "fresh"
SOURCES = [
    f"benchmarks/rank_lines/{name}"
    for name in ("build.sh", "graft.py", "lines.py.in", "requirements.txt")
]
FILTERS = [f"{BUILD}/filters-{arm}.py" for arm in ("stock", "pass", "pass-alt")]
COMPILED = [f"{BUILD}/{name}.so" for name in ("_nd_image", "_rank_filter_1d")]
RATE = 22050


def audio(seed):
    """Ten seconds of five gliding tones, clicks and noise."""
    r = np.random.default_rng(seed)
    t = np.arange(10 * RATE) / RATE
    tones = enumerate((220, 440, 660, 880, 1320), 1)
    y = sum(np.sin(2 * np.pi * f * t * (1 + 0.001 * np.sin(t))) / i for i, f in tones)
    y[:: RATE // 2] += 8
    return (y + 0.05 * r.standard_normal(y.size)).astype("f4")


def sinogram(seed):
    r = np.random.default_rng(seed)
    shape = 900, 1024
    x = np.cumsum(r.standard_normal(shape), 1) * 0.01 + r.standard_normal(shape) * 0.02
    return (x + r.standard_normal(shape[1]) * 0.05).astype("f4")


def image(lines, length, axis, kind, special, seed):
    r = np.random.default_rng([seed, lines, length])
    x = np.abs(r.standard_normal((lines, length))) + 0.5
    x = np.ascontiguousarray((x * 50 if kind[0] in "iu" else x).astype(kind))
    if (
        special != "none"
    ):  # at the end, so that the whole array is read before it is found
        x[-1, -1] = {"nan": np.nan, "negzero": -0.0}[special]
    return x if axis else np.ascontiguousarray(x.T)


def workload(cell, seed):
    """The input and the call. The calls find the filter through scipy.ndimage, as users do."""
    call, lines, length, axis, window, kind, special = cell
    if call == "effects-hpss":
        return audio(seed), librosa.effects.hpss
    if call == "decompose-hpss":
        return np.abs(librosa.stft(audio(seed))), librosa.decompose.hpss
    if call == "remove-stripe":
        return sinogram(seed), lambda x: removal.remove_stripe_based_sorting(
            x, size=21, dim=1
        )
    size = (
        (window, window)
        if call == "square"
        else (window, 1)
        if axis == 0
        else (1, window)
    )
    x = image(lines, length, axis, kind, special, seed)
    return x, lambda x: ndimage.median_filter(x, size=size)


def words(answer):
    parts = answer if isinstance(answer, tuple) else (answer,)
    return b"".join(np.ascontiguousarray(p).tobytes() for p in parts)


def load(path, name, compiled):
    """Import another copy of scipy.ndimage._filters over the given compiled modules."""
    spec = importlib.util.spec_from_file_location(f"scipy.ndimage.{name}", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    vars(module).update(compiled)
    return module


def load_compiled(path, folder):
    name = f"{folder}.{path.name.split('-s')[0].removesuffix('.so')}"
    loader = importlib.machinery.ExtensionFileLoader(name, str(path.resolve()))
    spec = importlib.util.spec_from_file_location(name, path, loader=loader)
    module = importlib.util.module_from_spec(spec)
    loader.exec_module(module)
    return module


def use(module):
    _filters._rank_filter = module._rank_filter


def built():
    """The hashes of the last build, if its sources and modules are still the same."""
    advice = "run benchmarks/rank_lines/build.sh"
    stamp = BUILD / "stamp"
    if not stamp.is_file():
        raise ValueError(f"no finished build, {advice}")
    lines = (line.split("  ", 1) for line in stamp.read_text().splitlines())
    found = {path: sha for sha, path in lines}
    if set(found) != {*SOURCES, *FILTERS, *COMPILED}:
        raise ValueError(f"the stamp lists other files, {advice}")
    for path, sha in found.items():
        if digest(Path(path).read_bytes()) != sha:
            raise ValueError(f"{path} is not that of the build, {advice}")
    return found


def reaches(module, call, data):
    """How the call uses the new function: never, declined or taken."""
    seen = []
    new = module._rank_filter_lines

    def counted(*args):
        seen.append(new(*args))
        return seen[-1]

    module._rank_filter_lines = counted
    try:
        use(module)
        call(data)
    finally:
        module._rank_filter_lines = new
    return "taken" if any(seen) else "declined" if seen else "never"


def run(session, arms, candidate, seed, cell):
    """Compare two arms. Returns how the call uses the new function."""
    data, call = workload(cell, seed)
    used = reaches(arms[candidate], call, data)
    use(arms["stock"])
    want = words(call(data))
    out = Buffer(len(want))

    def measure(arm, reps):
        use(arms[arm])
        begin = time.monotonic_ns()
        for _ in range(reps):
            answer = call(data)
        elapsed = time.monotonic_ns() - begin
        out.view[:] = words(answer)
        return elapsed

    if session is None:
        for arm in ("stock", candidate):
            out.view[:] = bytes(255 - x for x in want)
            measure(arm, 1)
            if out.view != want:
                raise ValueError(f"{title(cell)} {arm} seed {seed}: outputs differ")
        return used
    session.pair(
        "ndimage",
        seed,
        title(cell),
        digest(np.ascontiguousarray(data).tobytes()),
        want,
        out,
        "stock",
        candidate,
        measure,
        units=data.size,
    )
    return used


def drive(session, todo, copies):
    """Run the comparisons. Returns how each of them uses the new function."""
    used = {}
    for candidate, cells in todo:
        for seed in SEEDS:
            # Both arms share the compiled modules. Each layout and seed has its own copies.
            folder = f"copy_{candidate.replace('-', '_')}_{seed}"
            compiled = {
                name: load_compiled(copies.path(name, seed), folder)
                for name in ("_nd_image", "_rank_filter_1d")
            }
            arms = {
                arm: load(BUILD / f"filters-{arm}.py", f"{folder}_{i}", compiled)
                for i, arm in enumerate(("stock", candidate))
            }
            for cell in cells:
                now = run(session, arms, candidate, seed, cell)
                if used.setdefault(title(cell), now) != now:
                    raise ValueError(f"{title(cell)}: another path with some seeds")
    return used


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
    warnings.simplefilter("ignore")
    todo = plan(a.part)
    artifacts = built()
    copies = fresh_libraries(COMPILED, SEEDS, directory=FRESH)
    session = None
    if a.out:
        session = Session(a.out, a.cpu, copies.paths, a.exploratory)
        session.metadata["artifacts"] = artifacts
        session.metadata["packages"] = {
            "python": sys.version,
            "numpy": np.__version__,
            "scipy": scipy.__version__,
            "librosa": librosa.__version__,
            "algotom": importlib.metadata.version("algotom"),
        }
    if any(cell[0] in PROGRAMS for _, cells in todo for cell in cells):
        librosa.effects.hpss(audio(0)[:RATE])  # compiles librosa's own loops
    paths = drive(session, todo, copies)
    if session:
        session.metadata["paths"] = paths
        session.finish()
    else:
        count = len(SEEDS) * sum(len(cells) for _, cells in todo)
        print(f"{count} pairs of outputs equal the wheel's.")
        for name, path in paths.items():
            print(f"{path:8} {name}")


if __name__ == "__main__":
    main()
