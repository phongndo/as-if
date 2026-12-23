"""Time DataFrame.corr and cov in pandas, with and without shared columns.

See pandas-corr-plan.md. benchmarks/pandas/build.sh installs pandas and builds the
modules. Run this with build/pandas/venv/bin/python. --check compares every output
without timing.
"""

import argparse
import importlib.machinery
import importlib.util
import os
import sys
import time
from pathlib import Path

for name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[name] = "1"

import numpy as np
import pandas as pd
from fresh import fresh_libraries
from pandas.core import frame
from pandas_corr_cells import KINDS, PARTS, SEEDS, plan, title
from trial import Buffer, Session, digest

BUILD = Path("build/pandas")
FRESH = BUILD / "fresh"
# stock is the wheel's file. again is its source, built as the other two are.
BASELINES = ("stock", "again")
FUNCTIONS = ("nancorr", "nancorr_spearman")
SOURCES = [
    f"benchmarks/pandas/{name}"
    for name in ("build.sh", "graft.py", "requirements.txt", "shared_corr.pyx")
]
MODULES = [f"{BUILD}/algos-{arm}.so" for arm in (*BASELINES, "pass", "pass-alt")]
METHODS = {
    "corr": lambda d: d.corr(),
    "cov": lambda d: d.cov(),
    "spearman": lambda d: d.corr(method="spearman"),
}


def table(rows, columns, mask, seed):
    r = np.random.default_rng([seed, rows, columns, KINDS.index(mask)])
    x = r.standard_normal((rows, columns)) + r.standard_normal((rows, 1))
    half = max(rows // 2, 1)
    if mask == "first":  # as after pct_change or diff
        x[0] = np.nan
    elif mask == "late":  # the same, and one column misses the last row too
        x[0] = x[-1, -1] = np.nan
    elif mask == "some":  # every 20th column has gaps of its own
        for c in range(0, columns, 20):
            x[r.random(rows) < 0.02, c] = np.nan
        x[0, 0] = np.nan
    elif mask == "dates":  # five start dates
        start = np.sort(r.integers(0, half, 5))
        for c, g in enumerate(r.integers(0, 5, columns)):
            x[: start[g], c] = np.nan
    elif mask == "starts":  # every column has its own
        for c in range(columns):
            x[: r.integers(0, half), c] = np.nan
    elif mask != "none":  # gaps at random, in percent
        x[r.random(x.shape) < int(mask.removeprefix("gaps")) / 100] = np.nan
        x[0, 0] = np.nan
    return pd.DataFrame(x)


def load(path, arm, seed):
    """Import another copy of pandas._libs.algos, under a name of its own."""
    name = f"arm_{arm.replace('-', '_')}_{seed}.algos"
    loader = importlib.machinery.ExtensionFileLoader(name, str(path.resolve()))
    spec = importlib.util.spec_from_file_location(name, path, loader=loader)
    module = importlib.util.module_from_spec(spec)
    loader.exec_module(module)
    return {f: getattr(module, f) for f in FUNCTIONS}


def use(functions):
    for name, function in functions.items():
        setattr(frame.libalgos, name, function)


def built():
    """The hashes of the last build, if its sources and modules are still the same."""
    advice = "run benchmarks/pandas/build.sh"
    stamp = BUILD / "stamp"
    if not stamp.is_file():
        raise ValueError(f"no finished build, {advice}")
    lines = (line.split("  ", 1) for line in stamp.read_text().splitlines())
    found = {path: sha for sha, path in lines}
    if set(found) != {*SOURCES, *MODULES, str(BUILD / "compiler")}:
        raise ValueError(f"the stamp lists other files, {advice}")
    for path, sha in found.items():
        if digest(Path(path).read_bytes()) != sha:
            raise ValueError(f"{path} is not that of the build, {advice}")
    return found


def reaches(functions, call, data):
    """Whether the call uses one of the functions that differ between the arms."""
    count = 0

    def counted(function):
        def wrapper(*args, **kwargs):
            nonlocal count
            count += 1
            return function(*args, **kwargs)

        return wrapper

    use({name: counted(function) for name, function in functions.items()})
    call(data)
    return count > 0


def run(session, arms, candidate, seed, cell):
    """Compare two arms. Returns whether the call reaches the functions that differ."""
    method, rows, columns, mask, base = cell
    data, call = table(rows, columns, mask, seed), METHODS[method]
    used = reaches(arms[base], call, data)
    if reaches(arms[candidate], call, data) != used:
        raise ValueError(f"{title(cell)}: only one arm reaches the functions")
    use(arms["stock"])
    want = call(data).to_numpy().tobytes()
    out = Buffer(len(want))

    def measure(arm, reps):
        use(arms[arm])
        begin = time.monotonic_ns()
        for _ in range(reps):
            answer = call(data)
        elapsed = time.monotonic_ns() - begin
        out.view[:] = answer.to_numpy().tobytes()
        return elapsed

    if session is None:
        for arm in (base, candidate):
            out.view[:] = bytes(255 - x for x in want)
            measure(arm, 1)
            if out.view != want:
                raise ValueError(f"{title(cell)} {arm} seed {seed}: outputs differ")
        return used
    source = digest(data.to_numpy().tobytes())
    units = rows * columns * (columns + 1) // 2
    session.pair(
        "pandas",
        seed,
        title(cell),
        source,
        want,
        out,
        base,
        candidate,
        measure,
        units=units,
    )
    return used


def drive(session, todo, copies):
    """Run the comparisons. Returns the controls: calls that never reach the new functions."""
    used = {}
    for candidate, cells in todo:
        for seed in SEEDS:
            arms = {
                arm: load(copies.path(f"algos-{arm}", seed), f"{arm}-{candidate}", seed)
                for arm in (*BASELINES, candidate)
            }
            for cell in cells:
                now = run(session, arms, candidate, seed, cell)
                if used.setdefault(title(cell), now) != now:
                    raise ValueError(f"{title(cell)}: a control with some seeds only")
    return sorted(name for name, reached in used.items() if not reached)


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
    arms = [*BASELINES, *(candidate for candidate, _ in todo)]
    copies = fresh_libraries(
        [BUILD / f"algos-{x}.so" for x in arms], SEEDS, directory=FRESH
    )
    session = None
    if a.out:
        session = Session(a.out, a.cpu, copies.paths, a.exploratory)
        session.metadata["artifacts"] = artifacts
        session.metadata["packages"] = {
            "python": sys.version,
            "numpy": np.__version__,
            "pandas": pd.__version__,
            "compiler": (BUILD / "compiler").read_text().strip(),
        }
    controls = drive(session, todo, copies)
    if session:
        session.metadata["controls"] = controls
        session.finish()
    else:
        count = len(SEEDS) * sum(len(cells) for _, cells in todo)
        print(f"{count} pairs of outputs equal the wheel's. Controls: {controls}")


if __name__ == "__main__":
    main()
