"""Count the memory that calls of two studies take beyond their arguments and their result.

    build/pandas/venv/bin/python -B benchmarks/memory_peaks.py pandas-corr OUT
    build/sklearn_ranking/venv/bin/python -B benchmarks/memory_peaks.py sklearn-ranking OUT

Each study needs its build and writes its part of one file, evidence/memory-peaks.json.
NumPy reports its arrays to tracemalloc, C code that calls malloc does not. The host need not be quiet.
"""

import json
import sys
import tracemalloc
from pathlib import Path

import numpy as np


def peak(call, args):
    tracemalloc.start()
    answer = np.asarray(call(*args))
    _, most = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    return most - answer.nbytes


def pandas_corr(study, r):
    files = [study.BUILD / f"{arm}.so" for arm in ("algos-stock", "corr-pass")]
    calls = [study.load(f, 0).nancorr_spearman for f in files]
    for rows, columns, missing in ((20_000, 200, 0.01), (20_000, 200, 0), (200_000, 30, 0.01)):  # fmt: skip
        x = r.standard_normal((rows, columns))
        x[r.random(x.shape) < missing] = np.nan
        name = f"nancorr_spearman {rows} x {columns}, {missing:.0%} missing"
        yield name, calls, (x,)


def sklearn_ranking(study, r):
    arms = [study.load(arm) for arm in ("stock", "pass")]
    for name, rows, labels in ((study.LRAP, 20_000, 100), (study.LOSS, 20_000, 100), ("_dcg_sample_scores", 2_000, 2_047)):  # fmt: skip
        scores = r.random((rows, labels))  # Ties would need less.
        true = r.random(scores.shape)
        true = np.round(4 * true) if rows == 2_000 else (true < 0.3).astype("i1")
        calls = [getattr(m, name) for m in arms]
        yield f"{name} {rows} x {labels}", calls, (true, scores)


def main():
    name, out = sys.argv[1], Path(sys.argv[2])
    study = __import__(name.replace("-", "_"))
    made = {"numpy": np.__version__, "artifacts": study.built(), "peaks": {}}
    tables = {"pandas-corr": pandas_corr, "sklearn-ranking": sklearn_ranking}[name]
    for call, arms, args in tables(study, np.random.default_rng(1)):
        found = zip(("release", "patch"), (peak(f, args) for f in arms), strict=True)
        made["peaks"][call] = {"arguments": sum(a.nbytes for a in args), **dict(found)}
    found = json.loads(out.read_text()) if out.exists() else {}
    found |= {"unit": "bytes beyond the arguments and the result", name: made}
    out.write_text(json.dumps(found, indent=1) + "\n")


if __name__ == "__main__":
    main()
