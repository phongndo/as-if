"""Compare groupby(...).rolling, expanding and ewm with and without
benchmarks/pandas/grouped_windows.py on random calls.

Run with build/pandas/venv/bin/python after benchmarks/pandas/build.sh. Every
call runs twice in one process, with pandas as installed and with the new functions.
Compared are the bytes of the values, types, the index with its codes, levels and names,
columns, attrs, flags, every warning with its line, and every exception with its text and
cause. --defects plants an error at a time in the new functions, and each must be found.
"""

import argparse
import collections
import importlib.util
import itertools
import random
import subprocess
import sys
import tempfile
import warnings
from pathlib import Path

import numpy as np
import pandas as pd
from pandas.api.indexers import (
    BaseIndexer,
    FixedForwardWindowIndexer,
    VariableOffsetWindowIndexer,
)
from pandas.core.indexers import objects

SOURCE = Path(__file__).resolve().parents[1] / "benchmarks/pandas/grouped_windows.py"


class Mine(BaseIndexer):
    """A user's indexer."""

    def get_window_bounds(
        self, num_values=0, min_periods=None, center=None, closed=None, step=None
    ):
        end = np.arange(1, num_values + 1, dtype=np.int64)
        return np.maximum(end - self.window_size - (end % 2), 0), end


def keys(g, r, n):
    """A column to group by, with its order."""
    count = r.choice([1, 2, 3, 5, 10, 40])
    k = g.integers(0, count, n)
    if r.random() < 0.4:
        k = np.sort(k)
    kind = r.choice(["int", "int", "str", "nan", "cat", "cat", "bool", "date", "big"])
    names = [f"g{v}" for v in k]
    if kind == "str":
        return k, pd.Series(names, dtype=r.choice(["object", "str"]))
    if kind == "nan":
        return k, pd.Series(np.where(k == 0, np.nan, k.astype(float)))
    if kind == "cat":  # some rows without a category, some categories without a row
        some = [f"g{v}" for v in range(count + r.choice([0, 0, 2])) if v % 4 != 3]
        names = [None if v % 4 == 3 else f"g{v}" for v in k]
        return k, pd.Series(pd.Categorical(names, some, ordered=r.random() < 0.5))
    if kind == "bool":
        return k, pd.Series(k % 2 == 0)
    if kind == "date":
        return k, pd.Series(pd.Timestamp("2020-01-01") + pd.to_timedelta(k, unit="D"))
    return k, pd.Series(k * 10**17 if kind == "big" else k)


def numbers(g, r, n):
    normal = g.normal(size=n)
    kind = r.randrange(8)
    if kind == 0:
        return g.integers(-5, 5, n)
    if kind == 1:
        return normal * 10.0 ** g.integers(-9, 9, n)
    if kind in (2, 3):
        return np.where(g.random(n) < 0.2, (np.nan, np.inf)[kind - 2], normal)
    if kind == 4:
        return normal.astype("f4")
    if kind == 5:
        return pd.array([None if q < 0.2 else int(q * 9) for q in g.random(n)], "Int64")
    return g.random(n) < 0.5 if kind == 6 else np.round(g.random(n), 1)


def times(g, r, k):
    """A column of times: rising in each group, or in a way that pandas has to refuse."""
    n = len(k)
    t = g.integers(0, 40, n) * r.choice([1, 21600, 86400])
    how = r.choice(["within", "within", "within", "global", "random", "down", "nat"])
    if how == "global":
        t = np.sort(t)
    elif how != "random":
        for u in np.unique(k):
            rows = np.flatnonzero(k == u)
            falls = how == "down" or (how == "within" and r.random() < 0.1)
            t[rows] = np.sort(t[rows])[:: -1 if falls else 1]
    unit = r.choice(["s", "ms", "us", "ns"])
    if r.random() < 0.1:  # some rows 300 years earlier, too far for int64 nanoseconds
        unit, early = "ns", g.random(n) < r.choice([0.05, 0.3])
        t = np.where(early, t - 300 * 365 * 86400, t)
        for u in np.unique(k) if how in ("within", "down") else ():
            rows = np.flatnonzero(k == u)
            t[rows] = np.sort(t[rows])[:: -1 if how == "down" else 1]
    when = pd.Series(pd.Timestamp("2021-03-20") + pd.to_timedelta(t, unit="s"))
    when = when.dt.as_unit(unit)
    if how == "nat" and n:
        when.iloc[r.randrange(n)] = pd.NaT
    if r.random() < 0.2:
        zone = r.choice(["Europe/Berlin", "US/Pacific", "UTC"])
        return when.dt.tz_localize("UTC").dt.tz_convert(zone)
    return when - pd.Timestamp("1900-01-01") if r.random() < 0.1 else when


def table(g, r):
    n = r.choice([0, 1, 2, 5, 12, 30, 30, 80, 200])
    k, key = keys(g, r, n)
    when = times(g, r, k)
    d = pd.DataFrame(
        {
            "k": key,
            "j": g.integers(0, 2, n),
            "t": when,
            "x": numbers(g, r, n),
            "y": numbers(g, r, n),
        }
    )
    kind = r.choice(["range", "range", "time", "time", "same", "multi", "str", "named"])
    if kind == "time":
        d.index = pd.Index(when, name=r.choice([None, "w"]))
    elif kind == "same":
        d.index = pd.Index(g.integers(0, 3, n), name="d")
    elif kind == "multi":
        two = [g.integers(0, 3, n), np.arange(n)]
        d.index = pd.MultiIndex.from_arrays(two, names=["p", "q"])
    elif kind == "str":
        d.index = [f"r{i}" for i in range(n)]
    elif kind == "named":
        d.index = pd.RangeIndex(5, 5 + n, name="k2")
    if r.random() < 0.2:
        d.attrs["a"] = 1
    return d, kind


def groups(g, r, d, kind):
    if kind == "multi" and r.random() < 0.3:
        options = {"level": r.choice([0, "p", [0, 1]])}
    elif r.random() < 0.1:
        options = {"by": g.integers(0, 3, len(d))}
    elif r.random() < 0.03:
        options = {"by": pd.Grouper(key="t", freq="3D")}
    else:
        options = {"by": r.choice(["k", "k", "k", "j", ["k", "j"], ["j", "k"], ["k"]])}
    for name, share in (("sort", 0.7), ("dropna", 0.6), ("observed", 0.5)):
        options[name] = r.random() < share
    if r.random() < 0.15:
        options["as_index"] = False
    if r.random() < 0.1:
        options["group_keys"] = False
    return options


def windows(r, d, kind):
    """The method of the grouped object and its arguments."""
    what = r.choice(["rolling"] * 6 + ["expanding", "ewm"])
    if what == "expanding":
        return what, {"min_periods": r.choice([0, 1, 2, 3])}
    if what == "ewm":
        halflife = {"halflife": "2D", "times": d["t"]}
        steps = {"com": 1, "ignore_na": True, "min_periods": 2}
        return what, r.choice(
            [{"span": 3}, {"alpha": 0.3, "adjust": False}, steps, halflife]
        )
    days = VariableOffsetWindowIndexer(
        index=pd.date_range("2020", periods=100), offset=pd.offsets.BDay(1)
    )
    ahead = FixedForwardWindowIndexer(window_size=r.choice([0, 1, 3]))
    window = r.choice(
        [
            *(0, 1, 2, 3, 3, 7, 7, 50, 2**62, np.int64(3), np.int8(3)),
            *("3D", "3D", "7h", "1s", pd.Timedelta("36h"), pd.offsets.Day(2)),
            *(ahead, Mine(window_size=2), days),
            *(["2ME", -1] if r.random() < 0.1 else [3, "5D"]),
        ]
    )
    periods = r.choice([None, None, 0, 1, 2, 3])
    if (
        isinstance(window, (int, np.integer))
        and periods
        and periods > window
        and r.random() < 0.95
    ):
        periods = min(int(window), 1)
    options = {
        "window": window,
        "min_periods": periods,
        "center": r.random() < 0.25,
        "closed": r.choice([None, None, "right", "left", "both", "neither"]),
    }
    timed = isinstance(window, (str, pd.Timedelta, pd.offsets.BaseOffset))
    if r.random() < (0.2 if not timed else 0.5 if kind == "time" else 0.95):
        options["on"] = "t"
    if r.random() < 0.02:
        options["step"] = 2
    return what, options


def twice(o):
    """The bounds that one indexer gives when it is asked twice, with other min_periods and
    another num_values. pandas itself asks again only for the next column, with the same."""
    indexer = o._get_window_indexer()
    asked = [
        indexer.get_window_bounds(count, periods, o.center, o.closed, o.step)
        for count, periods in ((len(o.obj), 1), (0, 3))
    ]
    return [pd.Series(side) for bounds in asked for side in bounds]


ANSWERS = {
    "bounds": twice,
    "quantile": lambda o: o.quantile(0.3),
    "apply": lambda o: o.apply(lambda s: s.iloc[0] + len(s)),
    "raw": lambda o: o.apply(lambda s: s[-1] * len(s), raw=True),
    "agg": lambda o: o.agg(["sum", "max"]),
    "iter": list,
    "two": lambda o: [o.sum(), o.max()],
}
PLAIN = ["mean", "mean", "sum", "std", "var", "min", "max", "median", "count", "skew"]
PLAIN += ["kurt", "sem", "rank", "first", "last", "nunique", "cov", "corr"]


def a_call(seed):
    """What to print about a random call, and the call."""
    r, g = random.Random(seed), np.random.default_rng(seed)
    d, kind = table(g, r)
    by = groups(g, r, d, kind)
    what, options = windows(r, d, kind)
    columns = r.choice(["x", "x", ["x"], ["x", "y"], ["y", "x"], "y"])
    if r.random() < 0.02:
        columns = None
    some = (
        ["mean", "sum", "var", "std", "bounds"] if what == "ewm" else [*PLAIN, *ANSWERS]
    )
    answer = r.choice(some)
    first = r.random() < (0.1 if {"on", "times"} & {*options} else 0.5)

    def go():
        o = d.groupby(**by)
        if columns is not None and first:
            o = o[columns]
        o = getattr(o, what)(**options)
        if columns is not None and not first:
            o = o[columns]
        return ANSWERS[answer](o) if answer in ANSWERS else getattr(o, answer)()

    return (seed, by, columns, what, options, answer, first, kind, len(d)), go


def fixed_calls():
    """Calls that random ones make too rarely. Two times are too far apart for int64
    nanoseconds, 200 rows are too many for a centered window of type int8, some windows do
    not fit in int64, and some columns of times are shorter or longer than the table."""
    when = pd.to_datetime(["1900-01-01", "2262-01-01"] * 2).as_unit("ns")
    far = pd.DataFrame({"k": [0, 0, 1, 1], "t": when, "x": [1.0, 2.0, 3.0, 4.0]})
    for closed in ("left", "neither"):
        o = far.groupby("k").rolling("1D", on="t", closed=closed)["x"]
        for name in ("sum", "count", "max"):
            yield ("far", closed, name), getattr(o, name)
    long = pd.DataFrame({"k": 0, "x": np.arange(200.0)})
    for kind in (np.int8, np.int16, np.int64):
        o = long.groupby("k").rolling(kind(3), center=True)["x"]
        yield ("window", kind.__name__), o.sum
    for window in (2**62 + 1, 2**63 - 1, 2**63, 2**64 - 1, 2**64, 2**70, -(2**64)):
        for center in (True, False):
            what = {"window": window, "center": center, "min_periods": 1}

            def go(what=what):
                return long.groupby("k").rolling(**what)["x"].sum()

            yield ("huge window", window, center), go
    some = pd.DataFrame({"k": [0, 0, 0, 1, 1, 1], "x": np.arange(6.0)})
    for days in (
        [0, 2, 1, 5],
        [0, 1, 2, 5],
        [0, 1, 2, 3, 4, 5, 6],
        [0, 2, 1, 3, 4, 5, 6],
    ):
        on = pd.Timestamp("2020") + pd.to_timedelta(days, unit="D")

        def go(on=on):
            return some.groupby("k").rolling("2D", on=on)["x"].sum()

        yield ("times of another length", days), go
    # Windows of rows do not use the times, but pandas takes them for each group
    for keys in ([0, 0, 0, 1, 1, 1], [0, 1, 0, 1, 0, 1], [0, 0, 1, None, 1, None]):
        other = some.assign(k=keys)
        for count in (1, 3, 4, 5, 6, 7):
            on = pd.date_range("2020", periods=count)
            for center in (True, False):

                def go(on=on, center=center, other=other):
                    o = other.groupby("k").rolling(2, on=on, center=center)
                    return o["x"].sum()

                yield ("rows and too few times", keys, count, center), go
    three = pd.DataFrame({"k": [3, 5, 5], "x": [1.0, 2.0, 4.0], "y": [2.0, 1.0, 5.0]})
    for name in ("cov", "corr", "sum"):
        o = three.groupby("k").rolling(2, on=pd.date_range("2020", periods=1))
        yield ("rows and one time", name), getattr(o, name)


def error(e):
    return None if e is None else (type(e).__name__, str(e), error(e.__cause__))


def values(a):
    a = np.asarray(getattr(a, "_data", a) if hasattr(a, "_mask") else a)
    return str(a.dtype), a.shape, repr(list(a)) if a.dtype == object else a.tobytes()


def labels(i):
    if isinstance(i, pd.MultiIndex):
        codes, levels = tuple(map(values, i.codes)), tuple(map(labels, i.levels))
        return "levels", tuple(map(repr, i.names)), codes, levels
    more = repr(getattr(i, "freq", None)), repr(getattr(i, "categories", None))
    return type(i).__name__, str(i.dtype), repr(i.name), repr(list(i)), *more


def shown(x):
    """Everything that a caller can see of a result."""
    if isinstance(x, list):
        return [shown(y) for y in x]
    if isinstance(x, pd.Series):
        x, rest = x.to_frame(), ("series", repr(x.name), repr(x.attrs), repr(x.flags))
    elif isinstance(x, pd.DataFrame):
        rest = "frame", labels(x.columns), repr(x.attrs), repr(x.flags)
    else:
        return repr(x)
    data = [(str(t), values(x.iloc[:, i].array)) for i, t in enumerate(x.dtypes)]
    return *rest, labels(x.index), data


def outcome(call):
    answer = failure = None
    with warnings.catch_warnings(record=True) as seen:
        warnings.simplefilter("always")
        try:
            answer = call()
        except Exception as e:  # noqa: BLE001 the exception is part of the result
            failure = error(e)
    # shown is not inside the try: a fault there has to stop the test.
    said = [(w.category.__name__, str(w.message), w.filename, w.lineno) for w in seen]
    if failure:
        return "failed", failure, said
    return "fine", shown(answer), said


NOT_LOWER = "        return np.maximum(start, low, out=start), end\n"
# name, old text, new text
DEFECTS = (
    ("left start", '    if closed in ["left", "both"]:\n        start -= 1\n', ""),
    ("left end", '    if closed in ["left", "neither"]:\n        end -= 1\n', ""),
    ("center", "(window - 1) // 2 if center", "window // 2 if center"),
    ("no center", "if center or window == 0 else 0", "if window == 0 else 0"),
    ("empty window", "if center or window == 0 else 0", "if center else 0"),
    ("earlier groups", NOT_LOWER, NOT_LOWER.replace("low,", "0,")),
    ("later groups", "if offset == 0 and window > 0:", "if window > 0:"),
    ("lower edge", "np.clip(start, low, high,", "np.clip(start, 0, high,"),
    ("upper edge", "np.clip(end, low, high,", "np.clip(end, low, stops[-1],"),
    ("expanding start", "np.repeat(starts, sizes), np.arange(1,", "np.repeat(starts * 0, sizes), np.arange(1,"),
    ("expanding end", "np.arange(1, stops[-1] + 1, dtype=np.int64)\n    elif", "np.arange(0, stops[-1], dtype=np.int64)\n    elif"),
    ("ewm", "bounds = starts, stops\n", "bounds = starts * 0, stops\n"),
    ("order of rows", "self.index_array.take(rows)", "self.index_array"),
    ("sorted rows", "index = self.index_array.take(rows)", "index = self.index_array.take(np.sort(rows))"),
    ("start of the group", "np.add(low, first,", "np.add(low, 0,"),
    ("end of the group", "np.add(high, first,", "np.add(high, first + 1,"),
    ("times far apart", "if (np.minimum.reduceat(end, starts) < starts).any():", "if False:"),
    ("times far apart in a later group", "(np.minimum.reduceat(end, starts) < starts).any()", "end.min() < 0"),
    ("times far apart in every group", "< starts).any()", "< starts).all()"),
    ("narrow window", "(int, np.int64)", "(int, np.signedinteger)"),
    ("huge window", "        or window > 2**62\n", ""),
    (
        "too few times for rows",
        "(rows := np.concatenate(list(groups))).max() >= len(self.index_array)",
        "(rows := np.concatenate(list(groups))).max() < 0",
    ),
    ("times of another length", "        or len(values) != len(self.obj)\n", ""),
    ("closed times", "min_periods, center, closed, index[part]", 'min_periods, center, "right", index[part]'),
    ("centered times", "min_periods, center, closed, index[part]", "min_periods, False, closed, index[part]"),
    ("any group", "np.isin(falls, rises).any()", "np.isin(falls, rises).all()"),
    ("no order", "            return old_validate(self)\n    return None", "            return None\n    return None"),
    ("no rows", "        or len(sizes) == 0\n        or not sizes.all()\n", "        or sizes.sum() == 0\n"),
    ("missing times", "        or self._on.hasnans\n", ""),
    ("own indexer", "        kind not in GROUPED\n        or self.indexer_kwargs\n", "        False\n"),
    ("second column", "    self._kept = (center, closed, step), bounds\n", "    self._kept = (center, closed, step), bounds[::-1]\n"),
    ("second call", "        return kept[1]\n", "        return kept[1] if num_values else kept[1][::-1]\n"),
)  # fmt: skip


def load(path):
    spec = importlib.util.spec_from_file_location("grouped_windows", path)
    if spec is None or spec.loader is None:
        raise ImportError(f"no module in {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


# If a difference of two times wraps, the loop of pandas reads what lies before its array, and
# its answer depends on that. The last three are times that decide it in these tables.
BEFORE = (0, -(2**63), 2**63 - 1, 17 * 10**17, -78 * 10**17, 16 * 10**17)


class Before:
    """The bounds by pandas' loop, with the same value in the memory before every array."""

    value, real = 0, staticmethod(objects.calculate_variable_window_bounds)

    def __call__(self, count, window, min_periods, center, closed, index):
        if isinstance(index, np.ndarray) and index.dtype == np.int64:
            first = len(index) + 8  # each row can read one place further back
            room = np.full(first + len(index), self.value, dtype=np.int64)
            room[first:] = index
            index = room[first:]
        return self.real(count, window, min_periods, center, closed, index)


def compare(module, seed, count, show=3):
    differ, kinds = 0, collections.Counter()
    random_calls = (a_call(seed * 10**7 + i) for i in range(count))
    before = Before()
    objects.calculate_variable_window_bounds = before
    module.calculate_variable_window_bounds = before
    values = itertools.cycle(BEFORE)
    for what, call in itertools.chain(fixed_calls(), random_calls):
        before.value = next(values)
        module.off()
        want = outcome(call)
        module.on()
        found = outcome(call)
        module.off()
        kinds[want[0]] += 1
        kinds["warned"] += bool(want[2])
        if want != found:
            differ += 1
            if differ <= show:
                print("DIFFERENT", what, want, found, sep="\n  ")
    return differ, dict(kinds)


def defects(count):
    """Each in a process of its own, because wrong bounds can end one."""
    missed, text = 0, SOURCE.read_text()
    wrong = [name for name, old, _ in DEFECTS if text.count(old) != 1]
    if wrong:
        raise ValueError(f"these errors do not fit the file: {wrong}")
    with tempfile.TemporaryDirectory() as folder:
        for i, (name, old, new) in enumerate(DEFECTS):
            path = Path(folder) / f"{i}.py"
            path.write_text(text.replace(old, new))
            run = subprocess.run(
                [sys.executable, __file__, "--module", path, "--calls", str(count)],
                stdout=subprocess.PIPE,
                stderr=subprocess.DEVNULL,
                text=True,
                check=False,
            )
            # A file that does not even load also ends with 1, and that finds nothing
            if run.returncode < 0:
                word = f"found, exit {run.returncode}"
            elif run.returncode == 1 and "DIFFERENT" in run.stdout:
                word = "found"
            else:
                word = "MISSED"
            missed += word == "MISSED"
            print(f"{name}: {word}", flush=True)
    return missed


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--defects", action="store_true")
    p.add_argument("--seed", type=int, default=11)
    p.add_argument("--calls", type=int, default=10000)
    p.add_argument("--module", type=Path, default=SOURCE)
    a = p.parse_args()
    if a.defects:
        sys.exit(defects(3000) > 0)
    module = load(a.module)
    differ, kinds = compare(module, a.seed, a.calls)
    print(
        f"{sum(map(kinds.get, ('fine', 'failed')))} calls {kinds}, {differ} differ; paths {module.counts()}"
    )
    sys.exit(differ > 0)


if __name__ == "__main__":
    main()
