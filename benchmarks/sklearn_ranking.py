"""Time scikit-learn's ranking metrics with and without ranking.patch.

See sklearn-ranking-plan.md. benchmarks/sklearn_ranking/build.sh installs scikit-learn and
writes the files that are compared. Run this with build/sklearn_ranking/venv/bin/python.
--check compares every output without timing. --memory prints the peak memory of a call.
"""

import argparse
import importlib.util
import os
import sys
import time
import tracemalloc
import warnings
from pathlib import Path

for name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ[name] = "1"

import numpy as np
import scipy
import sklearn
from scipy.sparse import csr_array
from sklearn.ensemble import RandomForestRegressor
from sklearn.inspection import permutation_importance
from sklearn.linear_model import Ridge
from sklearn.metrics import make_scorer
from sklearn.model_selection import GridSearchCV
from sklearn.tree import DecisionTreeRegressor
from sklearn_ranking_cells import (
    LOSS,
    LRAP,
    PARTS,
    SEEDS,
    path,
    plan,
    title,
)
from trial import Buffer, Session, digest

BUILD = Path("build/sklearn_ranking")
SOURCES = [
    f"benchmarks/sklearn_ranking/{name}"
    for name in (
        *("build.sh", "draft.py", "ranking.patch", "requirements.txt"),
        *("requirements-oldest.txt", "today.py"),
    )
]
FILES = [f"{BUILD}/ranking_{arm}.py" for arm in ("stock", "pass", "draft")]


def built():
    """The hashes of the last build, if its sources and files are still the same."""
    advice = "run benchmarks/sklearn_ranking/build.sh"
    stamp = BUILD / "stamp"
    if not stamp.is_file():
        raise ValueError(f"no finished build, {advice}")
    lines = (line.split("  ", 1) for line in stamp.read_text().splitlines())
    found = {file: sha for sha, file in lines}
    if set(found) != {*SOURCES, *FILES}:
        raise ValueError(f"the stamp lists other files, {advice}")
    for file, sha in found.items():
        if digest(Path(file).read_bytes()) != sha:
            raise ValueError(f"{file} is not that of the build, {advice}")
    return found


def load(arm):
    """The module of an arm. Those of scikit-learn stand beside its own file."""
    if arm == "user":
        file, name = Path("benchmarks/sklearn_ranking/today.py"), "today"
    else:
        file = BUILD / f"ranking_{'pass' if arm == 'repeat' else arm}.py"
        name = f"sklearn.metrics._ranking_{arm}"
    spec = importlib.util.spec_from_file_location(name, file)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def importance(metric, x, y):
    """How much a model needs each of its inputs. The favourable case: a cheap model."""
    model = Ridge().fit(x, y - y.mean())
    scorer = make_scorer(metric)
    return permutation_importance(
        model, x, y, scoring=scorer, n_repeats=1, random_state=0
    ).importances


def importance_forest(metric, x, y):
    """The same with a costly model, and all else as scikit-learn has it by default."""
    model = RandomForestRegressor(random_state=0).fit(x, y)
    scorer = make_scorer(metric)
    return permutation_importance(
        model, x, y, scoring=scorer, random_state=0
    ).importances


def search(metric, x, y):
    """Which depth of a tree ranks best. A tree gives many equal scores."""
    found = GridSearchCV(
        DecisionTreeRegressor(random_state=0),
        {"max_depth": [2, 4, 6]},
        scoring=make_scorer(metric),
        cv=3,
    ).fit(x, y)
    return np.array([found.cv_results_[f"split{i}_test_score"] for i in range(3)])


def data(cell, seed):
    """The arguments of a comparison."""
    function, rows, labels, kind, _ = cell
    r = np.random.default_rng([seed, rows, labels, *kind.encode()])
    if kind == "program":
        x = r.standard_normal((rows, 5))
        y = x @ r.standard_normal((5, labels)) + r.standard_normal((rows, labels))
        if function.startswith("importance"):
            return x, (y > 1).astype(np.int64)
        return x, np.digitize(y, (-2, 0, 2, 4))
    scores = r.random((rows, labels))
    if kind in ("ties", "top", "sparse", "weights", "empty"):
        # As from a forest of 10 or 100 trees that vote
        scores = np.round(scores, 1 if labels <= 10 else 2)
    elif kind == "one":  # a tie in one row
        scores[rows // 2, 1] = scores[rows // 2, 0]
    elif kind == "single":
        scores = scores.astype(np.float32)
    if kind == "overflow":  # with ties, and with sums that binary64 cannot hold
        return r.uniform(1.2e308, 1.7e308, (rows, labels)), np.round(scores, 1)
    if function not in (LRAP, LOSS, "coverage_error"):
        return r.integers(0, 5, (rows, labels)), scores
    true = (r.random((rows, labels)) < (0.02 if kind == "empty" else 0.2)).astype(int)
    # Every row has something to rank, or only the first few
    ranked = int(kind[6:]) if kind.startswith("ranked") else rows
    true[ranked:] = 0
    if kind != "empty":
        true[:ranked, 0], true[:ranked, 1] = 1, 0
    return (csr_array(true) if kind == "sparse" else true), scores


def caller(cell, module, seed):
    """The call of a comparison, for the module of an arm."""
    function, rows, _, kind, _ = cell
    if kind == "program":
        name, program = {
            "importance": (LRAP, importance),
            "importance-forest": (LRAP, importance_forest),
            "search": ("ndcg_score", search),
        }[function]
        metric = getattr(module, name)
        return lambda *args: program(metric, *args)
    metric = getattr(module, function)
    if kind == "top":
        return lambda *args: metric(*args, k=10)
    if kind == "weights":
        weights = np.random.default_rng(seed).random(rows)
        return lambda *args: metric(*args, sample_weight=weights)
    return metric


def words(answer):
    return np.asarray(answer, dtype=np.float64).tobytes()


def taken(module, call, args):
    """Which code of the patched file the call runs. Only the new functions rank rows."""
    ranks, seen = module._rank_rows, []
    module._rank_rows = lambda scores: seen.append(len(scores)) or ranks(scores)
    try:
        call(*args)
    finally:
        module._rank_rows = ranks
    return "new" if seen else "old"


def run(session, arms, arm, seed, cell):
    """Compare the two arms on one table."""
    base, args = cell[4], data(cell, seed)
    calls = {name: caller(cell, arms[name], seed) for name in ("stock", base, arm)}
    if (taken(arms[arm], calls[arm], args) == "new") != (path(cell) == "new"):
        raise ValueError(f"{title(cell)} takes the wrong path")
    want = words(calls["stock"](*args))
    if base != "stock":  # so that both arms have made one call
        calls[base](*args)
    out = Buffer(len(want))

    def measure(name, reps):
        call = calls[name]
        begin = time.monotonic_ns()
        for _ in range(reps):
            answer = call(*args)
        elapsed = time.monotonic_ns() - begin
        out.view[:] = words(answer)
        return elapsed

    if session is None:
        for name in (base, arm):
            out.view[:] = bytes(255 - x for x in want)
            measure(name, 1)
            if out.view != want:
                raise ValueError(f"{title(cell)} {name} seed {seed}: outputs differ")
        return
    # Both arms get the same arrays. Where they lie in a page can change a time.
    whole = (
        part
        for a in args
        for part in ((a.data, a.indices, a.indptr) if hasattr(a, "indptr") else (a,))
    )
    places = [a.ctypes.data % 4096 for a in whole]
    session.metadata.setdefault("places", {})[f"{title(cell)}-{base}-s{seed}"] = places
    dense = (a.toarray() if hasattr(a, "toarray") else a for a in args)
    source = digest(b"".join(np.ascontiguousarray(a).tobytes() for a in dense))
    session.pair(
        "sklearn",
        seed,
        title(cell),
        source,
        want,
        out,
        base,
        arm,
        measure,
        units=cell[1],
    )


def drive(session, todo):
    """Run the comparisons."""
    for arm, cells in todo:
        arms = {name: load(name) for name in ("stock", "user", "draft", arm)}
        for seed in SEEDS:
            for cell in cells:
                run(session, arms, arm, seed, cell)


def memory():
    """The peak of the memory that a call takes. NumPy reports its arrays to tracemalloc."""
    arms = {arm: load(arm) for arm in ("stock", "pass")}
    for rows, labels in ((1000, 1000), (100000, 100)):
        for function in (LRAP, LOSS, "dcg_score", "ndcg_score"):
            cell = function, rows, labels, "ties", "stock"
            args, peaks = data(cell, SEEDS[0]), []
            for module in arms.values():
                tracemalloc.start()
                getattr(module, function)(*args)
                peaks.append(tracemalloc.get_traced_memory()[1] / args[1].nbytes)
                tracemalloc.stop()
            old, new = peaks
            print(f"{title(cell)}: {old:.2f} then {new:.2f} times the scores")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check", action="store_true")
    p.add_argument("--memory", action="store_true")
    p.add_argument("--out", type=Path)
    p.add_argument("--cpu", type=int)
    p.add_argument("--exploratory", action="store_true")
    p.add_argument("--part", type=int, help="see parts.py")
    a = p.parse_args()
    artifacts = built()
    warnings.filterwarnings("ignore", "overflow encountered|invalid value encountered")
    if a.memory:
        return memory()
    if a.check == bool(a.out) or (a.out and a.cpu is None):
        p.error("use --check, --memory, or --out with --cpu")
    if a.part is not None and not 0 <= a.part < PARTS:
        p.error("no such part")
    todo = plan(a.part)
    session = None
    if a.out:
        # The compiled part of NumPy that sorts and adds, in all arms
        libraries = [Path(np._core._multiarray_umath.__file__)]
        session = Session(a.out, a.cpu, libraries, a.exploratory)
        session.metadata["artifacts"] = artifacts
        session.metadata["packages"] = {
            "python": sys.version,
            "numpy": np.__version__,
            "scipy": scipy.__version__,
            "sklearn": sklearn.__version__,
        }
    drive(session, todo)
    if session:
        session.finish()
    else:
        count = len(SEEDS) * sum(len(cells) for _, cells in todo)
        print(f"{count} outputs equal those of scikit-learn {sklearn.__version__}")
    return None


if __name__ == "__main__":
    main()
