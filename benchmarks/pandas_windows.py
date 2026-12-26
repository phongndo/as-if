"""Time groupby(...).rolling, expanding and ewm in pandas, with and without grouped_windows.py.

See pandas-windows-plan.md. Run this with the Python of benchmarks/pandas/build.sh,
build/pandas/venv/bin/python. Nothing is compiled here. --check compares every output
without timing. --today prints a screen of what people write instead, and where the time
goes with the new functions. No archive holds that.
"""

import argparse
import cProfile
import os
import pstats
import statistics
import sys
import time
from pathlib import Path

for name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[name] = "1"

import numpy as np
import pandas as pd
from pandas._libs.window import aggregations, indexers
from pandas.api.indexers import FixedForwardWindowIndexer
from pandas.core.indexers import objects
from pandas.core.window import rolling
from pandas_windows_cells import PARTS, SEEDS, path, plan, title
from trial import Buffer, Session, digest

NEW = Path("benchmarks/pandas/grouped_windows.py")
sys.path.insert(0, str(NEW.parent))
import grouped_windows

ARTIFACTS = {
    str(NEW): NEW,
    **{
        m.__name__: Path(m.__file__) for m in (objects, rolling, indexers, aggregations)
    },
}
CALLS = {
    "mean": lambda d: d.groupby("id", observed=True)["x"].rolling(4).mean(),
    "mean3": lambda d: d.groupby("id")[["x", "y", "z"]].rolling(4).mean(),
    "left": lambda d: (
        d.groupby("id")["x"].rolling(4, min_periods=1, closed="left").std()
    ),
    "max": lambda d: d.groupby("id")["x"].rolling(4).max(),
    "days": lambda d: d.groupby("id").rolling("30D", on="t")["x"].sum(),
    "expanding": lambda d: d.groupby("id")["x"].expanding().mean(),
    "ewm": lambda d: d.groupby("id")["x"].ewm(span=4).mean(),
    "own": lambda d: (
        d.groupby("id")["x"].rolling(FixedForwardWindowIndexer(window_size=4)).mean()
    ),
    "alone": lambda d: d["x"].rolling(4).mean(),
    # Turned off by itself, so pandas' functions run in both arms
    "same": lambda d: (grouped_windows.off(), CALLS["days"](d))[1],
}


def table(cell, seed):
    _, groups, rows, order = cell
    r = np.random.default_rng([seed, groups, abs(rows), *order.encode()])
    sizes = r.geometric(-1 / rows, groups) if rows < 0 else np.full(groups, rows)
    key = np.repeat(np.arange(groups), sizes)
    n = len(key)
    when = r.integers(0, 730 * 86400, n)
    when = when[np.lexsort((when, key))]
    d = pd.DataFrame(
        {
            "id": key,
            "t": (np.datetime64("2023-01-01T00:00:00") + when.astype("m8[s]")).astype(
                "M8[us]"
            ),
            **{name: r.normal(10, 3, n) for name in "xyz"},
        }
    )
    if order == "mixed":
        d = d.iloc[r.permutation(n)]
    elif order == "dates":
        d = d.sort_values("t", kind="stable")
    elif order == "falling":
        d = d.iloc[::-1]
    elif order == "names":
        d["id"] = "g" + d["id"].astype(str)
    elif order == "category":
        d["id"] = d["id"].astype("category")
    elif order == "clock":
        d = d.set_index("t")
    return d


def words(answer):
    """The bytes of the values, and of the codes and levels of the index."""
    parts = [answer.to_numpy()]
    index = answer.index
    if isinstance(index, pd.MultiIndex):
        parts += [*index.codes, *(level.to_numpy() for level in index.levels)]
    else:
        parts.append(index.to_numpy())
    return b"".join(
        str((p.dtype, p.shape)).encode()
        + (repr(list(p)).encode() if p.dtype == object else p.tobytes())
        for p in map(np.asarray, parts)
    )


def use(arm):
    (grouped_windows.off if arm == "stock" else grouped_windows.on)()


def taken(call, data):
    """Which code the call runs with the new functions: new, old or none."""
    use("pass")
    grouped_windows.used.clear()
    call(data)
    seen = set(grouped_windows.used)
    if not seen:
        return "none"
    return "old" if "old" in seen else "new"


def run(session, arm, seed, cell):
    """Compare the two arms on one table."""
    data, call = table(cell, seed), CALLS[cell[0]]
    if taken(call, data) != path(cell):
        raise ValueError(f"{title(cell)} takes the wrong path")
    use("stock")
    want = words(call(data))
    out = Buffer(len(want))

    def measure(name, reps):
        use(name)
        begin = time.monotonic_ns()
        for _ in range(reps):
            answer = call(data)
        elapsed = time.monotonic_ns() - begin
        out.view[:] = words(answer)
        return elapsed

    if session is None:
        for name in ("stock", arm):
            out.view[:] = bytes(255 - x for x in want)
            measure(name, 1)
            if out.view != want:
                raise ValueError(f"{title(cell)} {name} seed {seed}: outputs differ")
        return
    source = digest(pd.util.hash_pandas_object(data).to_numpy().tobytes())
    session.pair(
        "pandas",
        seed,
        title(cell),
        source,
        want,
        out,
        "stock",
        arm,
        measure,
        units=len(data),
    )


def drive(session, todo):
    """Run the comparisons."""
    for arm, cells in todo:
        for seed in SEEDS:
            for cell in cells:
                run(session, arm, seed, cell)


def median_ms(call, turns):
    call()
    found = []
    for _ in range(turns):
        begin = time.perf_counter()
        answer = call()
        found.append((time.perf_counter() - begin) * 1e3)
    return statistics.median(found), answer.to_numpy()


def today():
    """The mean of 4 rows in other ways, and the share of its values with equal bits."""
    for groups, rows in ((500, 1260), (500, 252), (3331, 143), (10000, -10)):
        d = table(("mean", groups, rows, "groups"), SEEDS[0])
        d["row"] = d.groupby("id").cumcount()
        ways = {
            "groupby(...).rolling(4).mean()": lambda d=d: CALLS["mean"](d),
            "the same, new functions": lambda d=d: CALLS["mean"](d),
            "transform(lambda s: s.rolling(4).mean())": lambda d=d: d.groupby("id")[
                "x"
            ].transform(lambda s: s.rolling(4).mean()),
            "x and three shifts, divided by 4": lambda d=d: (
                sum((d.groupby("id")["x"].shift(i) for i in (1, 2, 3)), d["x"]) / 4
            ),
            "pivot to a column per group, then rolling": lambda d=d: (
                d.pivot(index="row", columns="id", values="x").rolling(4).mean()
            ),
        }
        want = None
        for name, call in ways.items():
            use("pass" if "new" in name else "stock")
            ms, got = median_ms(call, 2 if "lambda" in name else 9)
            if got.ndim == 2:  # a column per group, with missing rows at its end
                sizes = d.groupby("id").size().to_numpy()
                got = np.concatenate([got[:n, i] for i, n in enumerate(sizes)])
            want = got if want is None else want
            same = (got == want) | (np.isnan(got) & np.isnan(want))
            print(f"{groups}x{rows} {name}: {ms:.2f} ms, {same.mean():.1%} equal")
    use("stock")


SHARES = {
    "labels of the result": "factorize_from_iterables",
    "numbering the groups": "indices",
    "rows into group order": "take_nd",
    "bounds": "get_window_bounds",
    "windows and bounds": "calc",
}


def shares():
    """Where the time goes with the new functions, by the order of the rows."""
    use("pass")
    for order in ("groups", "mixed", "dates"):
        d = table(("mean", 500, 252, order), SEEDS[0])
        CALLS["mean"](d)
        profile = cProfile.Profile()
        profile.enable()
        for _ in range(40):
            CALLS["mean"](d)
        profile.disable()
        found = vars(pstats.Stats(profile))["stats"]
        whole = sum(own for _, _, own, _, _ in found.values())
        parts = [
            f"{name} {sum(v[3] for k, v in found.items() if k[2] == function) / whole:.0%}"
            for name, function in SHARES.items()
        ]
        print(f"500x252 {order}: " + ", ".join(parts))
    use("stock")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check", action="store_true")
    p.add_argument("--today", action="store_true")
    p.add_argument("--out", type=Path)
    p.add_argument("--cpu", type=int)
    p.add_argument("--exploratory", action="store_true")
    p.add_argument("--part", type=int, help="see parts.py")
    a = p.parse_args()
    if a.today:
        today()
        return shares()
    if a.check == bool(a.out) or (a.out and a.cpu is None):
        p.error("use --check, --today, or --out with --cpu")
    if a.part is not None and not 0 <= a.part < PARTS:
        p.error("no such part")
    todo = plan(a.part)
    session = None
    if a.out:
        libraries = [Path(m.__file__) for m in (indexers, aggregations)]
        session = Session(a.out, a.cpu, libraries, a.exploratory)
        session.metadata["artifacts"] = {
            name: digest(file.read_bytes()) for name, file in ARTIFACTS.items()
        }
        session.metadata["packages"] = {
            "python": sys.version,
            "numpy": np.__version__,
            "pandas": pd.__version__,
        }
    drive(session, todo)
    if session:
        session.finish()
    else:
        count = len(SEEDS) * sum(len(cells) for _, cells in todo)
        print(f"{count} outputs equal those of pandas {pd.__version__}")
    return None


if __name__ == "__main__":
    main()
