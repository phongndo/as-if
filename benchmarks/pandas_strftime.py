"""Time dt.strftime of pandas with and without finding equal dates first.

See pandas-strftime-plan.md. benchmarks/pandas/build_strftime.sh unpacks a wheel of pandas
twice and patches one Python file of the second copy. Run this with
build/pandas-strftime/venv/bin/python. --check compares every output without timing. --today
times what a user can call today, for docs/pandas-strftime.md.
"""

import argparse
import ast
import importlib.machinery
import importlib.metadata
import importlib.util
import itertools
import os
import resource
import statistics
import subprocess
import sys
import time
import types
import zoneinfo
from pathlib import Path

for name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[name] = "1"

import numpy as np
from fresh import fresh_libraries
from pandas_strftime_cells import (
    FILLED,
    FORMATS,
    HOSTS,
    PARTS,
    SEEDS,
    cells,
    count,
    filled,
    mapped,
    plan,
    title,
)
from trial import Buffer, Session, digest

BUILD = Path("build/pandas-strftime")
FRESH = BUILD / "fresh"
ARMS = ("stock", "pass")
CHANGED = "pandas/core/arrays/datetimes.py"
WHEEL = "pandas-3.2.0.dev0+984.gda086f8-cp314-cp314-manylinux_2_24_x86_64.manylinux_2_28_x86_64.whl"
SOURCES = [
    f"benchmarks/pandas/{name}" for name in ("build_strftime.sh", "strftime.patch")
]
BUILT = [f"{BUILD}/{name}" for name in ("stock.files", "pass.files", "tslib.so", WHEEL)]
# The method that the patch changes, and the one that it adds
METHOD, ADDED = "_format_native_types", "_factorize_for_strftime"


def functions(text):
    """The code of each function of a file and of the methods of its classes, without its place."""
    found = {}
    for node in ast.parse(text).body:
        if isinstance(node, ast.ClassDef):
            for part in node.body:
                name = getattr(part, "name", "")
                found.setdefault(f"{node.name}.{name}", []).append(ast.dump(part))
        elif isinstance(node, ast.FunctionDef):
            found.setdefault(node.name, []).append(ast.dump(node))
    return found


def differ(old, new):
    """The names of the functions that differ between two versions of a file."""
    a, b = functions(old), functions(new)
    return sorted(name for name in a.keys() | b.keys() if a.get(name) != b.get(name))


def version(path, name, change=None):
    """Run a version of datetimes.py as a module of its own, beside the one that pandas uses."""
    text = Path(path).read_text()
    module = types.ModuleType(f"pandas.core.arrays.datetimes_{name}")
    module.__file__ = str(path)
    code = compile(change(text) if change else text, str(path), "exec")
    exec(code, module.__dict__)  # noqa: S102 a file of the wheel, or of the patch
    return module


def load(path):
    """Import another copy of pandas._libs.tslib, which has the loop over the values."""
    name = "pandas._libs.tslib"
    loader = importlib.machinery.ExtensionFileLoader(name, str(path.resolve()))
    spec = importlib.util.spec_from_file_location(name, path, loader=loader)
    module = importlib.util.module_from_spec(spec)
    loader.exec_module(module)
    return module


class Arms:
    """pandas from the tree of one arm, with the method that the patch changes from both.

    use() switches between them. The class keeps one function for good, which calls the
    method of the arm in use. Python would stop caching the attributes of a class that is
    changed a thousand times.
    """

    def __init__(self, host, build=BUILD):
        if "pandas" in sys.modules:
            raise ValueError("pandas is imported already")
        paths = {arm: (build / arm / CHANGED).resolve() for arm in ARMS}
        found = differ(*(paths[arm].read_text() for arm in ARMS))
        if found != [f"DatetimeArray.{name}" for name in sorted((ADDED, METHOD))]:
            raise ValueError(f"the arms differ in {found}")
        sys.path.insert(0, str((build / host).resolve()))
        import pandas as pd
        from pandas.core.arrays import datetimes

        if Path(datetimes.__file__) != paths[host]:
            raise ValueError(f"pandas comes from {datetimes.__file__}")
        self.pd, self.array = pd, datetimes.DatetimeArray
        self.modules = {
            arm: datetimes if arm == host else version(paths[arm], arm) for arm in ARMS
        }
        self.methods = {
            arm: vars(m.DatetimeArray)[METHOD] for arm, m in self.modules.items()
        }
        self.current = [self.methods[host]]
        current = self.current

        def _format_native_types(self, **given):
            return current[0](self, **given)

        setattr(self.array, METHOD, _format_native_types)
        setattr(self.array, ADDED, vars(self.modules["pass"].DatetimeArray)[ADDED])

    def use(self, arm):
        self.current[0] = self.methods[arm]

    def loop(self, tslib):
        """Give both arms this copy of the loop over the values."""
        for module in self.modules.values():
            module.tslib = tslib

    def mapped(self, column, form):
        """Whether the patch finds equal dates in this column."""
        return getattr(column.array, ADDED)(form)[0] is not None


def places(cell, r):
    """The rows of a column that are not missing."""
    return np.sort(r.permutation(cell[2])[: filled(cell)])


def times(cell, r):
    """Seconds since 1970 for each row, and the rows that are missing."""
    _, shape, rows = cell
    day = 86400
    start = int(np.datetime64("2015-01-01", "s").astype(np.int64))
    if shape in FILLED:  # each day once, in order, from a random one on
        when, full = np.zeros(rows, np.int64), places(cell, r)
        first = int(np.datetime64("1950-01-01", "D").astype(np.int64))
        when[full] = (first + int(r.integers(0, 1000)) + np.arange(len(full))) * day
        return when, np.setdiff1d(np.arange(rows), full, assume_unique=True)
    if shape == "minutes":
        return start + (int(r.integers(0, 10**6)) + np.arange(rows)) * 60, []
    if shape == "shops":  # 500 days for each shop
        return start + (int(r.integers(0, 1000)) + np.arange(rows) % 500) * day, []
    span = 365 * day if shape == "year" else 10 * 365 * day
    when = start + r.integers(0, span, rows)
    return when, np.flatnonzero(r.random(rows) < 0.1) if shape == "missing" else []


def column(pd, cell, r):
    """A column of dates in microseconds, pandas' own unit for them."""
    when, missing = times(cell, r)
    found = when.astype("M8[s]").astype("M8[us]")
    found[missing] = np.datetime64("NaT", "us")
    found = pd.Series(found, name="when")
    if cell[1] == "eastern":
        found = found.dt.tz_localize("UTC").dt.tz_convert("America/New_York")
    return found


def columns(pd, cell, seed, most=None):
    """The columns, or tables with one, that the calls of a comparison take in turn."""
    _, shape, rows = cell
    for i in range(count(cell) if most is None else most):
        r = np.random.default_rng([seed, i, rows, *title(cell).encode()])
        when = column(pd, cell, r)
        if shape == "groupby":
            amount = np.round(r.lognormal(3, 1, rows), 2)
            yield pd.DataFrame({"when": when, "amount": amount})
        elif shape == "csv":
            yield pd.DataFrame(
                {
                    "order": np.arange(rows),
                    "when": when,
                    "shop": r.integers(1, 200, rows),
                    "pieces": r.integers(1, 9, rows),
                    "amount": np.round(r.lognormal(3, 1, rows), 2),
                }
            )
        else:
            yield when


def function(cell):
    """What to time."""
    form = FORMATS[cell[0]]
    if cell[1] == "groupby":
        return lambda d: d.groupby(d["when"].dt.strftime(form))["amount"].sum()
    if cell[1] == "csv":
        return lambda d: d.to_csv(date_format=form, index=False)
    return lambda s: s.dt.strftime(form)


def texts(found):
    """Every byte of the texts in a column or an index, their lengths, and which are missing."""
    held = found.array._pa_array.combine_chunks()
    kind = np.int64 if str(held.type).startswith("large") else np.int32
    _, ends, data = held.buffers()
    ends = np.frombuffer(ends, kind)[held.offset : held.offset + len(held) + 1]
    missing = held.is_null().to_numpy(zero_copy_only=False)
    return [
        f"{found.dtype!r} {held.type} {len(held)} {found.name}".encode(),
        missing.tobytes(),
        np.diff(ends).tobytes(),
        memoryview(data)[ends[0] : ends[-1]] if data else b"",
    ]


def result(found):
    """The hash of all that a call returns."""
    if isinstance(found, str):
        return digest(found.encode()).encode()
    parts = [type(found).__name__.encode()]
    if found.name == "amount":  # the sums of the groups
        parts += [*texts(found.index), str(found.dtype).encode(), found.to_numpy()]
    else:
        parts += [*texts(found), repr(found.index).encode()]
    return digest(b"\0".join(bytes(p) for p in parts)).encode()


def faults():
    return resource.getrusage(resource.RUSAGE_THREAD).ru_minflt


def dates_of(calls):
    return [d if d.ndim == 1 else d["when"] for d in calls]


def source(cell, dates):
    """The hash of the format and of all columns, which the archive keeps."""
    held = [d.to_numpy("M8[us]").tobytes() for d in dates]
    return digest(b"".join([FORMATS[cell[0]].encode(), *held]))


def inputs():
    """For each comparison and seed the hashes of the columns and of the wheel's texts, as in the
    archive; and one hash of all these lines, which the reader has."""
    arms, lines = Arms("stock"), []
    arms.use("stock")
    for cell in cells():
        call = function(cell)
        for seed in SEEDS:
            calls = list(columns(arms.pd, cell, seed, None))
            texts = digest(b"".join(result(call(d)) for d in calls)).encode()
            line = title(cell), str(seed), source(cell, dates_of(calls)), digest(texts)
            lines.append(" ".join(line))
    print(*lines, sep="\n")
    print("all", digest("\n".join(lines).encode()))


def run(session, arms, seed, arm, cell):
    """Compare the arms on the columns of a comparison. Returns whether the patch finds equal dates."""
    call = function(cell)
    calls = list(columns(arms.pd, cell, seed, None if session else 2))
    dates = dates_of(calls)
    ways = {arms.mapped(d, FORMATS[cell[0]]) for d in dates}
    if ways != {mapped(cell)}:
        raise ValueError(f"{title(cell)} seed {seed}: finds equal dates: {ways}")
    arms.use("stock")
    wanted = [result(call(d)) for d in calls]
    want = digest(b"".join(wanted)).encode()  # stands for the results of all columns
    out = Buffer(len(want))
    turn = {name: itertools.cycle(range(len(calls))) for name in ("stock", arm)}
    new = {name: [] for name in turn}

    def measure(name, reps):
        # Both arms go through the same columns in the same order.
        numbers = list(itertools.islice(turn[name], reps))
        *some, last = [calls[k] for k in numbers]
        arms.use("stock" if name == "stock" else "pass")
        before = faults()
        begin = time.monotonic_ns()
        for d in some:
            call(d)
        found = call(last)
        elapsed = time.monotonic_ns() - begin
        new[name].append(faults() - before)
        seen = result(found)
        good = seen == wanted[numbers[-1]]
        out.view[:] = want if good else digest(b"other" + seen).encode()
        return elapsed

    if session is None:
        for name in turn:
            out.view[:] = bytes(255 - x for x in want)
            for _ in calls:
                measure(name, 1)
                if out.view != want:
                    raise ValueError(f"{title(cell)} {name} seed {seed}: texts differ")
        return ways == {True}
    held = source(cell, dates)
    stats = session.pair(
        *("pandas", seed, title(cell), held, want, out, "stock", arm, measure),
        units=cell[2],
    )
    stats["columns"] = len(calls)
    stats["page_faults"] = {name: found[-30:] for name, found in new.items()}
    session.save()
    return ways == {True}


def drive(session, arms, arm, cells, copies):
    """Run the comparisons of one part. Returns those in which the patch finds equal dates."""
    found = set()
    for seed in SEEDS:
        arms.loop(load(copies.path("tslib", seed)))
        for cell in cells:
            if run(session, arms, seed, arm, cell):
                found.add(title(cell))
    return sorted(found)


def built():
    """The hashes of the last build, if its sources and files are still the same."""
    advice = "run benchmarks/pandas/build_strftime.sh"
    stamp = BUILD / "stamp"
    if not stamp.is_file():
        raise ValueError(f"no finished build, {advice}")
    lines = (line.split("  ", 1) for line in stamp.read_text().splitlines())
    found = {str(Path(path)): sha for sha, path in lines}
    if set(found) != {*SOURCES, *BUILT}:
        raise ValueError(f"the stamp lists other files, {advice}")

    def compare(path, sha):
        if digest(path.read_bytes()) != sha:
            raise ValueError(f"{path} is not that of the build, {advice}")

    for path, sha in found.items():
        compare(Path(path), sha)
    for arm in ARMS:  # every file of both copies of the wheel
        for line in (BUILD / f"{arm}.files").read_text().splitlines():
            sha, path = line.split("  ", 1)
            compare(BUILD / arm / path, sha)
    return found


def by_hand(form):
    """What a user can write today for one of the formats, with the same texts in English."""
    import pyarrow
    from pyarrow import compute

    def arrow(s):
        # Arrow's %S has decimals, so it is asked for seconds.
        held = pyarrow.array(s.to_numpy().astype("M8[s]"))
        return type(s)(compute.strftime(held, format=form), dtype="str")

    def once(s):
        """Each day once, by hand."""
        days = s.dt.normalize()
        codes, found = days.factorize()
        return type(s)(found.strftime(form).take(codes).array, name=s.name)

    def loop(s):
        return type(s)([t.strftime(form) for t in s.dt.to_pydatetime()], dtype="str")

    ways = {"pyarrow.compute.strftime": arrow, "datetime.strftime in a loop": loop}
    if form != FORMATS["clock"]:
        ways["each day once, with factorize and take"] = once
    pieces = {
        "month": lambda s: s.dt.month_name() + " " + s.dt.year.astype("str"),
        "name": lambda s: s.dt.month_name(),
        "weekday": lambda s: s.dt.day_name(),
    }
    for name, way in pieces.items():
        if form == FORMATS[name]:
            ways["month_name, day_name and year"] = way
    return ways


def median_ns(call, given, rounds=7):
    """Of these rounds, after one that does not count, and the last answer."""
    call(given)
    spent, answer = [], None
    for _ in range(rounds):
        answer = None  # or two results would take turns in memory
        begin = time.perf_counter_ns()
        answer = call(given)
        spent.append(time.perf_counter_ns() - begin)
    return statistics.median(spent), answer


def today(arms):
    """Nanoseconds a row of what a user can write today, and whether the texts are equal."""
    import pyarrow

    pd, rows = arms.pd, 100000
    names = [f"{n} {importlib.metadata.version(n)}" for n in ("pandas", "pyarrow")]
    print(f"{', '.join(names)}, {rows:,} random times of ten years")
    for name in ("day", "month", "name", "weekday", "clock"):
        form = FORMATS[name]
        s = next(columns(pd, (name, "random", rows), SEEDS[0], 1))
        arms.use("stock")
        spent, want = median_ns(lambda s, form=form: s.dt.strftime(form), s)
        print(f"{form}, dt.strftime: {spent / rows:.1f} ns, equal")
        arms.use("pass")
        spent, answer = median_ns(lambda s, form=form: s.dt.strftime(form), s)
        same = "equal" if answer.equals(want) else "OTHER TEXTS"
        print(f"{form}, dt.strftime with the patch: {spent / rows:.1f} ns, {same}")
        arms.use("stock")
        for label, way in by_hand(form).items():
            try:
                spent, answer = median_ns(way, s)
            except pyarrow.ArrowInvalid as e:
                # Arrow wants the host's time zone files, even for times without a zone.
                why = str(e).splitlines()[0]
                print(f"{form}, {label}: does not run here, {why}", flush=True)
                continue
            same = "equal" if list(answer) == list(want) else "OTHER TEXTS"
            print(f"{form}, {label}: {spent / rows:.1f} ns, {same}", flush=True)


def check():
    """Every part in a process of its own, because each imports pandas from the tree of its arm."""
    for part in range(PARTS):
        command = [sys.executable, "-B", __file__, "--check", "--part", str(part)]
        subprocess.run(command, check=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check", action="store_true")
    p.add_argument("--today", action="store_true")
    p.add_argument("--inputs", action="store_true", help="the hashes of all columns")
    p.add_argument("--out", type=Path)
    p.add_argument("--cpu", type=int)
    p.add_argument("--exploratory", action="store_true")
    p.add_argument("--part", type=int, help="see parts.py")
    a = p.parse_args()
    zoneinfo.reset_tzpath(())  # the time zones of the package tzdata
    if a.inputs:
        built()
        inputs()
        return
    if a.today:
        built()
        today(Arms("stock"))
        return
    if a.check == bool(a.out) or (a.out and a.cpu is None):
        p.error("use --check, --today, --inputs, or --out with --cpu")
    if a.part is None:
        if a.out:
            p.error("a session runs in parts, see parts.py")
        check()
        return
    if not 0 <= a.part < PARTS:
        p.error("no such part")
    ((arm, cells),) = plan(a.part)
    artifacts = built()
    copies = fresh_libraries([BUILD / "tslib.so"], SEEDS, directory=FRESH)
    session = None
    if a.out:
        session = Session(a.out, a.cpu, copies.paths, a.exploratory)
        session.metadata["artifacts"] = artifacts
        session.metadata["host"] = HOSTS[arm]
    arms = Arms(HOSTS[arm])
    if session:
        session.metadata["packages"] = {
            "python": sys.version,
            **{
                name: importlib.metadata.version(name)
                for name in ("numpy", "pandas", "pyarrow", "tzdata")
            },
            "strings": arms.pd.Series(["a"]).dtype.storage,
        }
    found = drive(session, arms, arm, cells, copies)
    if session:
        session.metadata["mapped"] = found
        session.finish()
    else:
        pairs = len(SEEDS) * len(cells)
        print(f"part {a.part}: {pairs} pairs of outputs equal the wheel's", flush=True)


if __name__ == "__main__":
    main()
