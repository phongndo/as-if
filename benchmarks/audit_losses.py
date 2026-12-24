"""Time the shapes on which an independent audit saw two of our patches lose: DataFrame.corr of pandas with
many short columns, and sums of small integers down the columns of a NumPy array.

See audit-losses-plan.md. The first argument is corr or accumulate. The driver of that study, pandas_corr.py
or accumulate.py, then does the work on the cells below, with its own options. corr needs
build/pandas/venv/bin/python.
"""

import re
import sys
from functools import partial
from pathlib import Path

import trial

HERE = Path(__file__).parent
# Rows, columns, and where how many short columns stand
TABLES = (
    (2520, 20, "front17"),
    (2520, 20, "front14"),
    (2520, 20, "mixed14"),
    (2520, 20, "back14"),
    (500, 40, "front28"),
    (500, 40, "mixed28"),
    (2520, 50, "front35"),
    (2520, 100, "front70"),
    (2520, 100, "back70"),
    (20000, 40, "front28"),
    (20000, 40, "mixed28"),
    (100000, 20, "front14"),
)
# Function, type, rows x columns, and which columns: every second (step2), the same from the last one on (back2)
CALLS = (
    "add-i4-100x32-step2",
    "add-i4-100x32-back1",
    "add-i4-100x32-back2",
    "add-i4-100x40-step2",
    "add-i4-100x40-back1",
    "add-i4-100x40-back2",
    "add-i4-1000x32-step2",
    "add-i4-1000x40-step2",
    "add-i4-1000x40-back2",
    "add-i1-400x47-back1",
    "add-u1-400x33-back3",
    "maximum-f2-1000x32-step1",
)
PARTS = {"corr": 4, "accumulate": 2}
PROGRAMS = {
    "corr": ("audit_losses.py", "pandas_corr.py", "pandas_corr_cells.py"),
    "accumulate": (
        "audit_losses.py",
        "accumulate.py",
        "numpy_accumulate/losses.py",
        "numpy_accumulate/worker.py",
    ),
}


def plan(suite, part=None):
    """The list that the study's driver walks: second arms with their tables, or places with their calls."""
    if suite == "corr":
        halves = [
            [("corr", *t, base) for t in TABLES[i::2] for base in ("stock", "again")]
            for i in (0, 1)
        ]
        every = [(arm, half) for arm in ("pass", "pass-alt") for half in halves]
    else:
        every = [(place, CALLS) for place in ("", "-alt")]
    return every if part is None else [every[part]]


def order(columns, mask, shuffled):
    """The short columns of a table and then the others, each in the order in which they get their gaps."""
    where, short = re.fullmatch("(front|mixed|back)([0-9]+)", mask).groups()
    found = {
        "front": list(range(columns)),
        "back": list(reversed(range(columns))),
        "mixed": shuffled,
    }[where]
    return found[: int(short)], found[int(short) :]


def table(rows, columns, mask, seed):
    """The first short column has values in the last 2% of the rows, each further one in one row more. Every
    other column misses one row, each another one."""
    import numpy as np
    import pandas as pd

    r = np.random.default_rng([seed, rows, columns])
    x = r.standard_normal((rows, columns)) + r.standard_normal((rows, 1))
    short, others = order(columns, mask, r.permutation(columns).tolist())
    for j, c in enumerate(short):
        x[: rows - max(rows // 50, 5) - j, c] = np.nan
    for j, c in enumerate(others):
        x[j, c] = np.nan
    frame = pd.DataFrame(x)
    if not frame.to_numpy().flags.f_contiguous:
        raise ValueError("the audit's tables hold one column after the other")
    return frame


def programs(suite):
    """The hashes of the files that make and time the calls."""
    return {name: trial.digest((HERE / name).read_bytes()) for name in PROGRAMS[suite]}


def session(suite, *settings):
    made = trial.Session(*settings)
    made.metadata.update(suite=suite, programs=programs(suite))
    return made


def main():
    suite = sys.argv.pop(1) if len(sys.argv) > 1 else None
    if suite == "corr":
        import pandas_corr as study

        study.table, study.PARTS = table, PARTS[suite]
        study.plan = partial(plan, suite)
    elif suite == "accumulate":
        import accumulate as study

        sys.argv.insert(1, suite)  # its driver asks for a suite too
        study.SUITES, study.PARTS, study.plan = {suite: CALLS}, PARTS, plan
        study.WORKER = study.FILES / "losses.py"
    else:
        raise SystemExit(__doc__)
    study.Session = partial(session, suite)
    study.main()


if __name__ == "__main__":
    main()
