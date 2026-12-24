"""Time pandas.to_datetime on strings that are not ISO, with and without parse_fields.

See pandas-dates-plan.md. benchmarks/pandas/build_dates.sh installs pandas and builds the
modules. Run this with build/pandas-dates/venv/bin/python. --check compares every output
without timing. --today times what a user can call today, for docs/pandas-dates.md.
"""

import argparse
import datetime
import importlib.machinery
import importlib.metadata
import importlib.util
import os
import statistics
import sys
import time
import warnings
from functools import partial
from pathlib import Path

for name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "POLARS_MAX_THREADS"):
    os.environ[name] = "1"
if "--today" in sys.argv:
    sys.path.append("build/pandas-dates/more")  # polars, which the sessions do not need

import numpy as np
import pandas as pd
from fresh import fresh_libraries
from pandas.core.tools import datetimes
from pandas_dates_cells import (
    FORMATS,
    PARTS,
    SEEDS,
    baseline,
    modules,
    plan,
    title,
)
from trial import Buffer, Session, digest

BUILD = Path("build/pandas-dates")
FRESH = BUILD / "fresh"
# strptime-stock is the wheel's file, and strptime-again its source, built as strptime-pass
# is, which has the patch. -alt is the same with functions at other places.
FILES = ("stock", "again", "again-alt", "pass", "pass-alt")
SOURCES = [
    f"benchmarks/pandas/{name}"
    for name in ("build_dates.sh", "requirements.txt", "strptime.patch")
]
MODULES = [f"{BUILD}/strptime-{name}.so" for name in FILES]


def times(r, rows):
    start = np.datetime64("2019-01-01T00:00:00")
    return pd.Series(start + r.integers(0, 5 * 365 * 86400, rows).astype("m8[s]"))


def text(form, when):
    form = form.replace("%z", "+0100").replace("%Z", "UTC")
    return when.dt.strftime(form)


def column(cell, seed):
    """The strings of a comparison, and the arguments of to_datetime."""
    name, shape, rows = cell
    r = np.random.default_rng([seed, rows, *f"{name} {shape}".encode()])
    form, when, options = FORMATS[name], times(r, rows), {}
    if shape == "repeated":
        when = when.iloc[r.integers(0, min(365, rows), rows)].reset_index(drop=True)
    strings = text(form, when)
    if shape == "object":
        strings = strings.astype(object)
    elif shape == "missing":
        strings = strings.astype(object)
        strings[r.random(rows) < 0.1] = None
    elif shape == "unknown":
        strings[r.random(rows) < 0.01] = "unknown"
        options["errors"] = "coerce"
    elif shape in ("words64", "words63", "alternate", "rare", "sparse"):
        at = np.arange(rows)
        miss = {
            "words64": at < 64,
            "words63": at < 63,
            "alternate": at % 2 == 0,
            "rare": r.random(rows) >= 0.01,
            "sparse": at % 64 != 63,  # one string in 64 fits
        }[shape]
        # Each word is another one, or pandas' cache would read it only once.
        strings[miss] = [f"word {i}" for i in at[miss]]
        options["errors"] = "coerce"
    elif shape == "sparse_tabs":
        miss = np.arange(rows) % 64 != 63
        strings[miss] = strings[miss].str.replace(" ", "\t")
    elif shape == "none":
        strings, options["cache"] = pd.Series([None] * rows, dtype=object), False
    elif shape == "unpadded":  # 1/5/2023 3:04:05 PM
        strings = strings.str.replace(r"(?<!\d)0(\d[/:])", r"\1", regex=True)
    elif shape == "longer":  # one letter too many
        strings, options["errors"] = strings + "x", "coerce"
    elif shape == "other":  # another format
        strings, options["errors"] = text("%d.%m.%Y %H:%M", when), "coerce"
    elif shape == "text":
        strings = pd.Series([f"word {i}" for i in range(rows)])
        options["errors"] = "coerce"
    elif shape == "half":  # the day before the month
        strings, options["errors"] = text("%d/%m/%Y", when), "coerce"
    elif shape == "around":
        strings, options["exact"] = "at " + strings, False
    elif shape == "tabs":
        strings = strings.str.replace(" ", "\t")
    elif shape == "seconds":  # an offset with seconds
        strings = strings + ":30"
        strings = strings.str.replace("+0100:", "+01:00:")
    if shape == "guessed":
        # pandas guesses from the first string, so that has to be clear
        strings[0] = text(form, pd.Series([pd.Timestamp("2020-12-31 13:14:15")]))[0]
        options["dayfirst"] = name == "europe"
    else:
        options["format"] = form
    return strings, options


def words(answer):
    """The bytes and the type of a result."""
    return answer.array.asi8.tobytes() + str(answer.dtype).encode()


def load(path, seed):
    """Import another copy of a module, under a name of its own."""
    name = f"{path.stem.replace('-', '_')}_{seed}.strptime"
    loader = importlib.machinery.ExtensionFileLoader(name, str(path.resolve()))
    spec = importlib.util.spec_from_file_location(name, path, loader=loader)
    module = importlib.util.module_from_spec(spec)
    loader.exec_module(module)
    return module


def built():
    """The hashes of the last build, if its sources and modules are still the same."""
    advice = "run benchmarks/pandas/build_dates.sh"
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


def run(session, arms, candidate, base, seed, cell):
    """Compare two arms on one column."""
    strings, options = column(cell, seed)
    # With its cache pandas parses each different string once, so little of the loops is timed.
    # It looks for repeated strings in columns of more than 50.
    cached = options.get("cache", True) and len(strings) > 50
    if cached and datetimes.should_cache(strings) != (cell[1] == "repeated"):
        raise ValueError(
            f"{title(cell)} seed {seed}: pandas' cache is on, or should be"
        )
    base = baseline(base, candidate)

    def use(arm):
        datetimes.array_strptime = arms[arm.replace("_", "-")].array_strptime

    use("stock")
    want = words(pd.to_datetime(strings, **options))
    out = Buffer(len(want))

    def measure(arm, reps):
        use(arm)
        begin = time.monotonic_ns()
        for _ in range(reps):
            answer = pd.to_datetime(strings, **options)
        elapsed = time.monotonic_ns() - begin
        out.view[:] = words(answer)
        return elapsed

    if session is None:
        for arm in (base, candidate):
            out.view[:] = bytes(255 - x for x in want)
            measure(arm, 1)
            if out.view != want:
                raise ValueError(f"{title(cell)} {arm} seed {seed}: outputs differ")
        return
    source = digest("\0".join(map(str, strings)).encode())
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
        units=len(strings),
    )


def drive(session, todo, copies):
    """Run the comparisons."""
    for candidate, base, cells in todo:
        for seed in SEEDS:
            arms = {
                name.removeprefix("strptime-"): load(copies.path(name, seed), seed)
                for name in modules(candidate)
            }
            for cell in cells:
                run(session, arms, candidate, base, seed, cell)


def given(s, form, errors="raise"):
    return pd.to_datetime(s, format=form, errors=errors)


def cut(s, form, errors="raise"):
    """Slices of the strings in ISO order. That needs two digits for each day and month."""
    part = s.str.slice
    day, month = ((0, 2), (3, 5)) if form.startswith("%d") else ((3, 5), (0, 2))
    iso = part(6, 10) + "-" + part(*month) + "-" + part(*day)
    if "%M" in form:
        iso += part(10, 19)
    when = pd.to_datetime(iso, format="ISO8601", errors=errors)
    if "%p" in form:
        hour = when.dt.hour
        late = 12 * (part(20, 22) == "PM").astype(int)
        when += pd.to_timedelta(hour % 12 + late - hour, unit="h").astype("m8[us]")
    return when


def arrow(s, form, errors="raise"):
    import pyarrow
    from pyarrow import compute

    options = {"format": form, "unit": "us", "error_is_null": errors == "coerce"}
    found = compute.strptime(pyarrow.array(s), **options)
    return pd.Series(found.to_numpy(zero_copy_only=False))


def polar(s, form, errors="raise"):
    import polars
    import pyarrow

    text = polars.Series(pyarrow.array(s)).str
    found = text.to_datetime(form, time_unit="us", strict=errors == "raise")
    return pd.Series(found.to_numpy())


def python(s, form, errors="raise"):
    def one(text):
        try:
            return datetime.datetime.strptime(text, form)
        except (TypeError, ValueError):
            if errors == "raise":
                raise
            return None

    return pd.Series([one(text) for text in s], dtype="M8[us]")


WAYS = {
    "to_datetime": given,
    "to_datetime with the patch": given,
    "pyarrow.compute.strptime": arrow,
    "polars, str.to_datetime": polar,
    "cut into ISO order with .str": cut,
    "datetime.strptime in a loop": python,
}
# Strings that this function and others may read differently, for two of the formats.
ODD = {
    "ampm": (
        *("1/5/2023 3:04:05 PM", "01/05/2023 03:04:05 pm", "01/05/2023 03:04:05 PMx"),
        *(
            "x01/05/2023 03:04:05 PM",
            "02/30/2023 03:04:05 PM",
            "13/05/2023 03:04:05 PM",
        ),
        *("01/05/2023 13:04:05 PM", "01/05/2023 00:04:05 AM", "01/05/2023 12:04:05 AM"),
        *(
            "01/05/2023 12:04:05 PM",
            "01/05/2023  03:04:05 PM",
            " 01/05/2023 03:04:05 PM",
        ),
        *("01/05/2023 03:04:05 PM ", "01/05/2023 03:04:60 PM", "01/05/2023 03:04:05"),
        *("01/05/2023", "unknown", "", "nan", None),
        *("01/05/23 03:04:05 PM", "01/05/2023 03:04:05PM"),
    ),
    "europe": (
        *("5/1/2023 3:04:05", "05/01/2023 03:04:05x", "x05/01/2023 03:04:05"),
        *("30/02/2023 03:04:05", "05/13/2023 03:04:05", "05/01/2023 24:04:05"),
        *("05/01/2023  03:04:05", " 05/01/2023 03:04:05", "05/01/2023 03:04:05 "),
        *("05/01/2023 03:04:60", "05/01/2023 03:04", "05/01/2023"),
        *("unknown", "", "nan", None, "05/01/23 03:04:05"),
    ),
}


def alone(way, text, form):
    """The time that this way finds in one string, None, or the name of an error."""
    try:
        found = way(pd.Series([text], dtype="str"), form, "coerce").iloc[0]
    except Exception as e:  # noqa: BLE001 other libraries have their own
        return type(e).__name__
    return None if pd.isna(found) else pd.Timestamp(found)


def median_ns(call, rounds=7):
    """Of these rounds, after one that does not count, and the last answer."""
    call()
    spent = []
    for _ in range(rounds):
        answer = None  # or two results would take turns in memory
        begin = time.perf_counter_ns()
        answer = call()
        spent.append(time.perf_counter_ns() - begin)
    return statistics.median(spent), answer


def today(arms):
    """Nanoseconds a string, whether all results are equal, and the odd strings that differ."""
    import polars
    import pyarrow

    storage = pd.Series(["a"]).dtype.storage
    names = f"pandas {pd.__version__}, pyarrow {pyarrow.__version__}, polars {polars.__version__}"
    print(f"{names}, strings of {storage}, 100,000 strings")
    for name in ("ampm", "europe", "date", "bank", "words"):
        form, want = FORMATS[name], {}
        digits = name in ("ampm", "europe", "date")
        for shape in ("plain", "repeated") if digits else ("plain",):
            strings, _ = column((name, shape, 100000), SEEDS[0])
            for label, way in WAYS.items():
                if way is cut and not digits:
                    continue  # names of months cannot be cut into ISO order
                patched = arms["pass" if "patch" in label else "stock"]
                datetimes.array_strptime = patched.array_strptime
                some = strings[:10000] if way is python else strings
                spent, answer = median_ns(partial(way, some, form))
                expected = want.setdefault(shape, answer)[: len(some)]
                line = f"{form} {shape}, {label}: {spent / len(some):.1f} ns, "
                line += "equal" if answer.equals(expected) else "OTHER VALUES"
                if shape == "plain" and name in ODD:
                    odd = [alone(way, text, form) for text in ODD[name]]
                    first = want.setdefault("odd", odd)
                    differ = sum(a != b for a, b in zip(first, odd, strict=True))
                    line += f", {differ} of {len(odd)} odd strings differ"
                print(line, flush=True)
        when = given(column((name, "plain", 100000), SEEDS[0])[0], form)
        iso = when.dt.strftime("%Y-%m-%d %H:%M:%S")
        spent, _ = median_ns(lambda iso=iso: pd.to_datetime(iso, format="ISO8601"))
        print(f"{form}, the same times as ISO text: {spent / len(iso):.1f} ns")


def program(path, arms):
    """New York's 311 calls, read with their dates, and a few sums."""
    form, rows = FORMATS["ampm"], 80000
    dates = [c for c in pd.read_csv(path, nrows=0).columns if "Date" in c]
    small = ["Created Date", "Closed Date", "Agency", "Borough"]

    def sums(columns, dates):
        d = pd.read_csv(
            path,
            nrows=rows,
            usecols=columns,
            parse_dates=dates,
            date_format=form,
            low_memory=False,
        )
        d["hours"] = (d["Closed Date"] - d["Created Date"]).dt.total_seconds() / 3600
        by = d.groupby("Borough")["hours"].median()
        return d, by, d.groupby(d["Created Date"].dt.hour).size()

    first = pd.read_csv(path, nrows=rows, usecols=dates)
    for c in dates:
        cached = datetimes.should_cache(first[c])
        print(
            f"{c}: {first[c].count():,} strings, {first[c].nunique():,} different, cache {cached}"
        )
    for label, columns, some in (
        ("all columns", None, dates),
        ("four columns", small, small[:2]),
    ):
        spent, answers = [], []
        for arm in ("stock", "pass"):
            datetimes.array_strptime = arms[arm].array_strptime
            ns, answer = median_ns(partial(sums, columns, some), 5)
            spent.append(ns / 1e6)
            answers.append(answer)
        for a, b in zip(*answers, strict=True):
            (pd.testing.assert_frame_equal if a.ndim == 2 else pd.testing.assert_series_equal)(a, b, check_exact=True)  # fmt: skip
        print(f"{label}: {spent[0]:.0f} to {spent[1]:.0f} ms, equal")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check", action="store_true")
    p.add_argument("--today", action="store_true", help="needs polars")
    p.add_argument("--file", type=Path, help="with --today: an export of 311 calls")
    p.add_argument("--out", type=Path)
    p.add_argument("--cpu", type=int)
    p.add_argument("--exploratory", action="store_true")
    p.add_argument("--part", type=int, help="see parts.py")
    a = p.parse_args()
    if a.today:
        built()
        arms = {n: load(BUILD / f"strptime-{n}.so", 0) for n in ("stock", "pass")}
        warnings.filterwarnings("ignore", category=UserWarning)
        today(arms)
        if a.file:
            program(a.file, arms)
        return
    if a.check == bool(a.out) or (a.out and a.cpu is None):
        p.error("use --check, --today, or --out with --cpu")
    if a.part is not None and not 0 <= a.part < PARTS:
        p.error("no such part")
    warnings.filterwarnings("ignore", category=UserWarning)
    todo = plan(a.part)
    artifacts = built()
    names = dict.fromkeys(name for arm, _, _ in todo for name in modules(arm))
    copies = fresh_libraries(
        [BUILD / f"{name}.so" for name in names], SEEDS, directory=FRESH
    )
    session = None
    if a.out:
        session = Session(a.out, a.cpu, copies.paths, a.exploratory)
        session.metadata["artifacts"] = artifacts
        session.metadata["packages"] = {
            "python": sys.version,
            "numpy": np.__version__,
            "pandas": pd.__version__,
            "pyarrow": importlib.metadata.version("pyarrow"),
            "strings": pd.Series(["a"]).dtype.storage,
            "compiler": (BUILD / "compiler").read_text().strip(),
        }
    drive(session, todo, copies)
    if session:
        session.finish()
    else:
        count = len(SEEDS) * sum(len(cells) for _, _, cells in todo)
        print(f"{count} pairs of outputs equal the wheel's")


if __name__ == "__main__":
    main()
