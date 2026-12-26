"""Compare scikit-learn's ranking metrics with and without ranking.patch on random calls.

Run with build/sklearn_ranking/venv/bin/python after benchmarks/sklearn_ranking/build.sh,
and with build/sklearn_ranking/oldest/bin/python for the oldest NumPy and SciPy. Every call
runs twice in one process, with the release's file and with the patched copy. Compared are
the type and the bytes of the result, every warning, and every exception with its text.
--defects first runs the patched copy as it is, which must show no difference, and then
plants one error at a time in it. Some errors show only with new or only with old versions
of NumPy and SciPy; each says where it must be found.
"""

import argparse
import collections
import importlib.util
import sys
import tracemalloc
import warnings
from pathlib import Path

import numpy as np
import scipy
import scipy.sparse as sp

BUILD = Path(__file__).resolve().parents[1] / "build/sklearn_ranking"
SEEDS = (11, 29, 47)
SPARSE = "label_ranking_average_precision_score", "label_ranking_loss"
TYPES = ("f8", "f4", "f2", "g", "i1", "i2", "i4", "i8", "u1", "u2", "u4", "u8", "?")
ROWS = (1, 2, 3, 5, 7, 8, 9, 20, 60)
LABELS = (1, 2, 3, 7, 8, 9, 10, 17, 33, 100, 130, 300)
# How many scores the patched code takes at once: a few, one row, or as in the patch
BLOCKS = (5, 64, 1000, None)
NEW_RANKS = int(scipy.__version__.split(".")[1]) >= 18  # in the type of the scores


def load(name, text):
    spec = importlib.util.spec_from_loader(f"sklearn.metrics.{name}", None)
    if spec is None:
        raise ImportError(f"no module in {name}")
    module = importlib.util.module_from_spec(spec)
    exec(compile(text, name, "exec"), module.__dict__)  # noqa: S102
    return module


def words(x):
    """The type and the bytes. The padding of an x87 number is left out."""
    a = np.ascontiguousarray(x)
    raw = a.tobytes()
    if a.dtype == np.longdouble:
        raw = b"".join(raw[i : i + 10] for i in range(0, len(raw), 16))
    return type(x).__name__, str(a.dtype), a.shape, raw


def outcome(call, *args, **options):
    with warnings.catch_warnings(record=True) as seen:
        warnings.simplefilter("always")
        try:
            found = "value", words(call(*args, **options))
        except Exception as e:  # noqa: BLE001 the exception is part of the result
            found = type(e).__name__, str(e)
    # Each as often as it came
    return found, sorted((w.category.__name__, str(w.message)) for w in seen)


class Once:
    """The release's side. The calls come in the same order for each defect, so each is
    computed once."""

    def __init__(self, module):
        self.module, self.known, self.next = module, [], 0

    def outcome(self, name, args, options):
        if self.next == len(self.known):
            found = outcome(getattr(self.module, name), *args, **options)
            self.known.append((name, found))
        same, found = self.known[self.next]
        if same != name:
            raise ValueError("the calls came in another order")
        self.next += 1
        return found


def scores(g, shape, kind, ties):
    if kind == "?":
        return g.random(shape) < 0.5
    if kind[0] in "iu":
        limits = np.iinfo(kind)
        high = {"none": limits.max, "few": 3, "some": 40, "all": 1}[ties]
        low = limits.min if ties == "none" else 0
        s = g.integers(low, high, shape, dtype=kind, endpoint=ties == "none")
    else:
        s = g.standard_normal(shape) * 10.0 ** g.integers(-3, 4)
        if ties != "none":
            s = np.round(s, {"few": 0, "some": 1, "all": -9}[ties])
        s = s.astype(kind)
        if g.random() < 0.2:  # zeros of both signs are ties
            s[g.random(shape) < 0.3] = 0
            s[g.random(shape) < 0.2] *= -1
    if ties == "none" and g.random() < 0.5:  # a tie in a single row
        row, one, two = g.integers(shape[0]), *g.integers(shape[1], size=2)
        s[row, one] = s[row, two]
    return s


def indicator(g, shape):
    """The true labels: dense, sparse, and sparse arrays that a user can build by hand."""
    true = g.random(shape) < g.choice([0.05, 0.3, 0.5, 0.9])
    true[g.random(shape[0]) < 0.1] = False
    true[g.random(shape[0]) < 0.1] = True
    true = true.astype(str(g.choice(["i8", "i4", "?", "f4", "f8", "u1"])))
    how = g.choice(["dense", "csr", "matrix", "csc", "coo", "mixed", "twice", "zeros"])
    if how in ("mixed", "twice", "zeros"):
        rows = [list(g.permutation(np.flatnonzero(row))) for row in true]
        if how == "twice":  # a label that is stored twice
            rows = [r + r[:1] * int(g.random() < 0.5) for r in rows]
        if how == "zeros":  # stored zeros
            some = g.integers(0, shape[1] + 1, shape[0])
            rows = [list(g.permutation(shape[1])[:n]) for n in some]
        index = np.array([c for r in rows for c in r], dtype="i4")
        value = [int(true[i, c] != 0) for i, r in enumerate(rows) for c in r]
        ends = np.cumsum([0, *map(len, rows)]).astype("i4")
        return sp.csr_array((np.array(value, dtype="i8"), index, ends), shape=shape)
    types = {"csr": sp.csr_array, "matrix": sp.csr_matrix}
    types |= {"csc": sp.csc_array, "coo": sp.coo_array, "dense": np.asarray}
    return types[str(how)](true)


def gains(g, shape):
    kind = str(g.choice(TYPES))
    y = g.integers(0, 5, shape)
    if kind[0] in "fg" and g.random() < 0.5:
        y = g.random(shape) * 10.0 ** g.integers(-3, 5, shape)
    y = np.minimum(y, 60000).astype(kind)
    if kind == "g":  # with bits that binary64 cannot hold
        y /= 3
    y[g.random(shape[0]) < 0.1] = 0
    if kind[0] in "fg" and g.random() < 0.2:
        y = -y
    return np.asfortranarray(y) if g.random() < 0.2 else y


def weights(g, rows):
    w = g.random(rows)
    some = (None, None, w, w.astype("f4"), w.astype("f2"), w.tolist())
    some += (g.integers(0, 4, rows), np.zeros(rows))
    return some[g.integers(len(some))]


def calls(g, shape):
    """Random calls on tables of this shape: a name, the arguments and the options."""
    ties = str(g.choice(["none", "few", "some", "all"]))
    kind = str(g.choice(TYPES))
    s, true, w = scores(g, shape, kind, ties), indicator(g, shape), weights(g, shape[0])
    if kind in ("f4", "f8") and g.random() < 0.05:  # refused
        s[0, 0] = g.choice([np.nan, np.inf])
    for name in SPARSE:
        yield name, (true, s), {"sample_weight": w}
    y = gains(g, shape)
    k = None if g.random() < 0.5 else int(g.integers(1, shape[1] + 3))
    base = float(g.choice([2, 2, np.e, 10, 0.5, 1]))
    options = {"k": k, "ignore_ties": bool(g.random() < 0.1)}
    yield "ndcg_score", (y, s), options | {"sample_weight": w}
    options["log_base"] = base
    yield "dcg_score", (y, s), options | {"sample_weight": w}
    if s.dtype.kind == "f" and g.random() < 0.5:  # the private function refuses nothing
        s = s.copy()
        for value, share in ((np.nan, 0.1), (np.inf, 0.1), (-np.inf, 0.05)):
            s[g.random(shape) < share] = value
        if y.dtype.kind == "f":
            y = y.copy()
            y[g.random(shape) < 0.03] = g.choice([np.nan, np.inf, -np.inf])
    yield "_dcg_sample_scores", (y, s), options
    if g.random() < 0.1:  # shapes that do not fit
        wide = gains(g, (shape[0], shape[1] + 1))
        yield "dcg_score", (wide, s), {}
        yield "_dcg_sample_scores", (wide, s), {}
        for name in SPARSE:
            yield name, (true, s[:, 1:]), {}


def odd(g):
    """Calls that random tables seldom make."""
    rows, labels = int(g.integers(8, 40)), int(g.integers(2, 60))
    shape = rows, labels
    s = np.round(g.random(shape), 1)
    # Gains with many NaNs and infinities, which only the private function takes
    y = np.round(g.random(shape) * 5).astype(str(g.choice(["f2", "f4", "f8", "g"])))
    for value in (np.nan, -np.nan, np.inf, -np.inf) if g.random() < 0.8 else ():
        y[g.random(shape) < 0.08] = value
    holes = s.copy()
    holes[g.random(shape) < 0.05] = np.nan
    yield "_dcg_sample_scores", (y, holes), {"k": 5 if g.random() < 0.3 else None}
    # One column for all labels, and more rows of one than of the other
    y = g.integers(0, 5, shape)
    for gain, score in ((y[:, :1], s), (y, s[:, :1]), (y[:-3], s), (y, s[:-3])):
        yield "_dcg_sample_scores", (gain, score), {}
    # Finite gains whose sums overflow
    y = g.random(shape) * g.choice([1.7e308, 1.7e307, 3e306])
    if g.random() < 0.3:
        y = y.astype("g") * (np.longdouble(10) ** 20 if g.random() < 0.5 else 1)
    y[g.random(rows) < g.choice([0, 0.9])] = 1
    signed = np.where(g.random(shape) < 0.2, -y, y)
    for name, gain in (
        ("dcg_score", signed),
        ("ndcg_score", y),
        ("_dcg_sample_scores", signed),
    ):
        yield name, (gain, s), {}
    # Gains so small that their products and quotients underflow
    y = np.round(g.random(shape) * 4) if g.random() < 0.3 else g.random(shape)
    y = y * g.choice([1e-322, 1e-320, 1e-312, 1e-308])
    for name in ("dcg_score", "ndcg_score", "_dcg_sample_scores"):
        yield name, (y, s), {}


def repeated(g, labels, least, most):
    """Nine rows with labels stored again. The first has few entries, the others from `least`
    to `most`, and one of them has `most`."""
    entries = g.integers(least, most + 1, 9)
    entries[0] = g.integers(1, 9)
    entries[g.integers(1, 9)] = most
    different = g.integers(1, labels + 1, 9)
    index = [
        np.sort(np.resize(g.permutation(labels)[:n], size))
        for n, size in zip(different, entries, strict=True)
    ]
    start = np.concatenate([[0], np.cumsum(entries)])
    data = np.ones(start[-1], dtype=int)
    return sp.csr_array((data, np.concatenate(index), start), shape=(9, labels))


def tables(count):
    """The number of scores that the patched code takes at once, the size of NumPy's
    buffer, and a call. The last tables pass the limits of the patch, the ranks that half
    precision holds, and buffers that a user made smaller."""
    usual = np.getbufsize()
    for seed in SEEDS:
        g = np.random.default_rng(seed)
        for i in range(count):
            shape = int(g.choice(ROWS)), int(g.choice(LABELS))
            for call in calls(g, shape):
                yield BLOCKS[i % len(BLOCKS)], usual, call
        for i in range(100):
            for call in odd(g):
                yield BLOCKS[i % len(BLOCKS)], usual, call
        for shape in (
            *((9, 255), (9, 256), (9, 257), (9, 2047), (9, 2048), (9, 2049)),
            *((9, 8191), (9, 8192), (9, 8193), (9, 9000), (4000, 3), (1200, 33)),
        ):
            for _ in range(6):
                for call in calls(g, shape):
                    yield None, usual, call
        # SciPy's ranks in half precision are exact up to 2047. One relevant label in each
        # row, at the highest ranks, and weights: else averages hide a wrong rank.
        for labels in (*range(2, 40), *range(2040, 2052), 5000):
            s = g.standard_normal((9, labels)).astype("f2")
            true = np.zeros(s.shape, dtype=int)
            at = np.maximum(labels - 1 - np.arange(9), 0)
            true[np.arange(9), np.argsort(-s, axis=1)[np.arange(9), at]] = 1
            yield None, usual, (SPARSE[0], (true, s), {"sample_weight": g.random(9)})
        # The entries of a row count for both limits, and labels stored again are entries too
        for size, labels in ((usual, 1500), (usual, 2047), (64, 40), (16, 12)):
            limit = min(size, 2047)
            for most in (limit - 1, limit, limit + 1, 2 * labels, 9000):
                for dtype in ("f2", "f4", "f8", "g"):
                    true = repeated(g, labels, 1, most)
                    scores = g.standard_normal(true.shape).astype(dtype)
                    yield None, size, (SPARSE[0], (true, scores), {})
                    yield None, size, (SPARSE[1], (true, scores), {})
        # Half precision rounds the average of a row, which hides most wrong ranks. So many
        # tables, with all rows but the first above the limit
        for _ in range(60):
            true = repeated(g, 1500, 2048, 2999)
            scores = g.standard_normal(true.shape).astype("f2")
            yield (
                None,
                usual,
                (SPARSE[0], (true, scores), {"sample_weight": g.random(9)}),
            )
        for size in (16, 64, 1024):
            for shape in ((9, size - 1), (9, size), (9, size + 1), (40, 33), (9, 1500)):
                for _ in range(6):
                    for call in calls(g, shape):
                        yield None, size, call


def grows(module):
    """Whether counting a block of 100 rows takes more memory in a table of 400,000 rows than
    in one of 4,000. Work on the whole table for every block would add up to a square."""
    rank, rows, peaks = np.tile(np.arange(1, 6), (100, 1)), np.arange(100), []
    for count in (4000, 400_000):
        y = sp.csr_array(np.eye(5, dtype=int)[np.arange(count) % 5])
        tracemalloc.start()
        module._count_relevant(y, rank, rows)
        peaks.append(tracemalloc.get_traced_memory()[1])
        tracemalloc.stop()
    return peaks[1] > 1.5 * peaks[0]


class Counting:
    """NumPy, and how many numbers its functions were given. Ufuncs do not count."""

    def __init__(self):
        self.seen = 0

    def __getattr__(self, name):
        f = getattr(np, name)
        if not callable(f) or isinstance(f, (type, np.ufunc)):
            return f

        def call(*args, **options):
            self.seen += sum(a.size for a in args if isinstance(a, np.ndarray))
            return f(*args, **options)

        return call


def whole_tables(module):
    """The metrics that give NumPy more numbers for each row if the table has more rows. A
    block of 10 rows makes work on the whole table stand out."""
    g, found, blocks = np.random.default_rng(3), [], module._ranking_blocks
    module._ranking_blocks = lambda rows, labels: module.gen_batches(rows, 10)
    for name in (*SPARSE, "dcg_score", "ndcg_score"):
        each = []
        for count in (400, 6400):
            true, scores = g.integers(0, 2, (count, 5)), g.random((count, 5)).round(1)
            module.np = Counting()
            getattr(module, name)(true, scores)
            each.append(module.np.seen / count)
            module.np = np
        if each[1] > 1.2 * each[0]:
            found.append(name)
    module._ranking_blocks = blocks
    return found


# What a caller can ask NumPy to do about overflow, underflow and the like
ERRORS = (
    *({}, {}, {}, {}, {}, {}, {"under": "warn"}, {"under": "raise"}),
    *({"all": "warn"}, {"all": "raise"}, {"all": "ignore"}),
)


def compare(old, new, count, show=3):
    differ, seen = collections.Counter(), collections.Counter()
    size, old.next = new._ranking_blocks, 0
    ranks, ranked = new._label_ranking_precision, []
    new._label_ranking_precision = lambda *args: ranked.append(1) or ranks(*args)
    # Drawn, not in turn: a table can have as many calls as there are states, and then each
    # kind of call would always meet the same one.
    states = np.random.default_rng(5)
    for block, buffer, (name, args, options) in tables(count):
        new._ranking_blocks = size
        if block:
            new._ranking_blocks = lambda rows, labels, block=block: new.gen_batches(
                rows, max(1, block // labels)
            )
        usual = np.setbufsize(buffer)
        with np.errstate(**ERRORS[states.integers(len(ERRORS))]):
            want = old.outcome(name, args, options)
            found = outcome(getattr(new, name), *args, **options)
        np.setbufsize(usual)
        seen[name] += 1
        seen["raised"] += want[0][0] != "value"
        seen["warned"] += bool(want[1])
        if want != found:
            differ[name] += 1
            if sum(differ.values()) <= show:
                kinds = [(str(a.dtype), a.shape) for a in args]
                print("DIFFERENT", name, kinds, options)
                print("  ", str(want)[:200], str(found)[:200], sep="\n  ")
    new._ranking_blocks = size
    if grows(new):
        differ["work on the whole table for each block"] += 1
    new._label_ranking_precision = ranks
    seen["average precision in blocks"] = len(ranked)
    for name in whole_tables(new):
        differ[f"{name}: work on the whole table for each block"] += 1
    return differ, seen


# name, old text, new text, and where it can show: with new ranks, old ranks or both, or where
# a long double is longer than a double, which it is not on a Mac or on Windows
LONG = np.finfo(np.longdouble).nmant > 52
DEFECTS = (
    ('rows: no zero in front of a row', 'np.insert(values, first, 0), first + np.arange(len(first))', 'values, first', 'both'),
    ('rows: first rank of a tie, not the last', 'last % n_labels + 1, np', 'last % n_labels + 2 - np.diff(last, prepend=-1), np', 'both'),
    ('rows: NaNs are no ties', '(score != following) & (score == score)', '(score != following)', 'both'),
    ('blocks: last row left out', '    return gen_batches(n_samples, max(1, 2**15 // n_labels))', '    return [slice(b.start, max(b.start + 1, b.stop - (b.stop == n_samples))) for b in gen_batches(n_samples, max(1, 2**15 // n_labels))]', 'both'),
    ('relevant: index of the first row of the file, not of the block', 'start = y_true.indptr[rows] - np.cumsum(size) + size', 'start = y_true.indptr[rows * 0] - np.cumsum(size) + size', 'both'),
    ('relevant: ranks below, without the label itself', 'counts = np.cumsum(counts, axis=1)\n', 'counts = np.cumsum(counts, axis=1) - counts\n', 'both'),
    ('relevant: a label stored twice counts once', 'np.bincount(position[relevant], minlength=rank.size)', '(np.bincount(position[relevant], minlength=rank.size) > 0).astype(int)', 'both'),
    ('relevant: differences of the whole table for each block', 'size = y_true.indptr[rows + 1] - y_true.indptr[rows]', 'size = np.diff(y_true.indptr)[rows]', 'both'),
    ('LRAP: ranks always in double precision', 'dtype = (rankdata(y_score[0, :1], "max") / 1).dtype', 'dtype = np.dtype(float)', 'new'),
    ('LRAP: ranks always in the type of the scores', 'dtype = (rankdata(y_score[0, :1], "max") / 1).dtype', 'dtype = np.result_type(y_score.dtype, 0.0) if y_score.dtype.kind == "f" else np.dtype(float)', 'old'),
    ('LRAP: half precision added in half precision', 'aux.astype(np.result_type(dtype, np.float32), copy=False)', 'aux', 'new'),
    ('LRAP: half precision for more than 2047 labels', 'min(2047, np.getbufsize())', 'np.getbufsize()', 'new'),
    ('LRAP: half precision for 2048 labels', 'min(2047, np.getbufsize())', 'min(2048, np.getbufsize())', 'new'),
    ('LRAP: more labels than the buffer in the new way', 'min(2047, np.getbufsize())', '2047', 'old'),
    ('LRAP: labels limited, but not the entries of a row', ' and n_relevant.max() <= max_labels', '', 'both'),
    ('LRAP: limit for the first row only', 'n_relevant.max() <=', 'n_relevant[0] <=', 'both'),
    ('LRAP: rows of only relevant labels ranked', '(n_relevant != 0) & (n_relevant != n_labels)', '(n_relevant != 0)', 'both'),
    ('LRAP: sizes of the whole table for each block', '        block = rows[block]\n', '        block = rows[block]\n        size = np.diff(y_true.indptr)\n', 'both'),
    ('LRAP: trivial row as np.float64', '            aux = 1.0\n        elif precision', '            aux = np.float64(1.0)\n        elif precision', 'new'),
    ('loss: relevant labels counted as wrong', 'loss[block] -= np.bincount(relevant[0], n_wrong[relevant], len(rows))', 'pass', 'both'),
    ('dcg: gains added from the last label', 'np.add.at(ranked, group, y_true.ravel())', 'np.add.at(ranked, group[::-1], y_true.ravel()[::-1])', 'both'),
    ('dcg: scores negated as floats', '_rank_rows(-y_score)', '_rank_rows(-y_score.astype(float))', 'both'),
    ("dcg: a row's first discount minus the row before", '    discount_sums[first] = cumsum[first]\n', '', 'both'),
    ('dcg: row without ties by BLAS', '(ranked.reshape(y_score.shape) * discount).sum(axis=1)', 'ranked.reshape(y_score.shape) @ discount', 'both'),
    ('dcg: discounts instead of differences of their sum', '(ranked.reshape(y_score.shape) * discount)', '(ranked.reshape(y_score.shape) * (1 / (np.log(np.arange(n_labels) + 2) / np.log(2)) if discount_cumsum[-1] > discount_cumsum[-2:][0] and abs(discount[0] - 1) < 1e-15 else discount))', 'both'),
    ('dcg: long doubles rounded first', 'np.result_type(y_true, np.float64)', 'np.float64', 'long'),
    ('dcg: warnings of the array form', 'with np.errstate(over="ignore", invalid="ignore"):', 'if True:', 'both'),
    ('dcg: no warnings after an overflow', 'or not np.isfinite(cumulative_gains).all()', 'or False', 'both'),
    ('dcg: only NaN sent to the loop', 'or not np.isfinite(cumulative_gains).all()', 'or np.isnan(cumulative_gains).any()', 'both'),
    ('dcg: more labels than the buffer in the new way', 'and n_labels <= np.getbufsize()', 'and True', 'old'),
    ("dcg: the buffer's usual size instead of its size", 'and n_labels <= np.getbufsize()', 'and n_labels <= 8192', 'old'),
    ('dcg: underflows not left to the loop', 'and np.geterr()["under"] == "ignore"', 'and True', 'both'),
    ('dcg: shapes not compared', 'and y_true.shape == y_score.shape', 'and True', 'both'),
)  # fmt: skip


def defects(old, text, count):
    if compare(old, load("_same", text), count)[0]:
        raise ValueError("the patch itself differs, so no defect can be judged")
    missed = 0
    for i, (name, before, after, where) in enumerate(DEFECTS):
        if text.count(before) != 1:
            raise ValueError(f"{name}: {text.count(before)} times {before!r}")
        differ, _ = compare(old, load(f"_{i}", text.replace(before, after)), count, 0)
        here = where in ("both", "new" if NEW_RANKS else "old", "long" if LONG else "")
        word = "found" if differ else "MISSED" if here else "not visible here"
        missed += here and not differ
        print(f"{name}: {word} {dict(differ)}", flush=True)
    print(f"{missed} of {len(DEFECTS)} missed")
    return missed


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--defects", action="store_true")
    p.add_argument("--tables", type=int, default=1500, help="for each of three seeds")
    a = p.parse_args()
    old = Once(load("_stock", (BUILD / "ranking_stock.py").read_text()))
    text = (BUILD / "ranking_pass.py").read_text()
    versions = f"NumPy {np.__version__}, SciPy {scipy.__version__}"
    # Overflow in the tables that this file makes, not in the metrics
    warnings.simplefilter("ignore")
    if a.defects:
        print(versions)
        sys.exit(defects(old, text, min(a.tables, 150)) > 0)
    differ, seen = compare(old, load("_pass", text), a.tables)
    print(f"{versions}: calls {dict(seen)}, {sum(differ.values())} differ")
    sys.exit(bool(differ))


if __name__ == "__main__":
    main()
