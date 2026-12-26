"""Compare nancorr and nancorr_spearman of benchmarks/pandas/shared_corr.pyx with the
functions in the pandas wheel, word for word, NaN bits included.

Run with build/pandas/venv/bin/python after benchmarks/pandas/build.sh. The functions are
compiled alone, once as they are and once with limits that send small tables through every
path. A third check finds out which loop runs next to each limit. --defects plants an
error at a time, and each must be found.
"""

import argparse
import importlib.machinery
import importlib.util
import itertools
import os
import subprocess
import sys
import sysconfig
import warnings
from pathlib import Path

import numpy as np
import pandas as pd
from pandas.core import frame

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / "build/pandas/test"
SOURCE = ROOT / "benchmarks/pandas/shared_corr.pyx"
FUNCTIONS = ("nancorr", "nancorr_spearman")
STOCK = {f: getattr(frame.libalgos, f) for f in FUNCTIONS}
CC = os.environ.get("CC", "gcc")
LIMITS = (
    (" CORR_GROUP = 4 ", " CORR_GROUP = 2 "),
    (" CORR_COLUMNS = 16 ", " CORR_COLUMNS = 1 "),
    (" CORR_SMALL = 65536 ", " CORR_SMALL = 1 "),
    (" SPEARMAN_SMALL = 16384 ", " SPEARMAN_SMALL = 1 "),
)
# name, check that finds it, old text, new text. "usual" is "corr" with the limits as they are.
DEFECTS = (
    ("later", "corr", "while low < m and other[low] < a[p] + (nb == 0):", "while low < m:"),
    ("finite", "corr", ">= CORR_LANES and total == 0:", ">= CORR_LANES:"),
    ("order", "corr", "c[y] + w0 * m0[y] + w1 * m1[y] + w2", "c[y] + w1 * m1[y] + w0 * m0[y] + w2"),
    ("masked", "corr", "dy = (vy[y] - meany[y]) * ok[y]", "dy = vy[y] - meany[y]"),
    ("rows", "corr", "if mask[i, a[0]] and mask[i, other[0]]:", "if mask[i, other[0]]:"),
    ("mean", "corr", "        e[k] = v[k] - new\n", "        e[k] = dx\n"),
    ("clip", "corr", "\n            if val > 1.0:\n", "\n            if val > 1.5:\n"),
    ("periods", "corr", "\n    if nobs < minpv:\n", "\n    if nobs <= minpv:\n"),
    ("state", "corr", "        meany[y] = state[CORR_PANEL + y]\n", "        meany[y] = state[y]\n"),
    ("alike", "limits", "corr_groups(valid, valid.all(),", "corr_groups(valid, True,"),
    ("fifteen", "path", " CORR_COLUMNS = 16 ", " CORR_COLUMNS = 15 "),
    ("seventeen", "path", " CORR_COLUMNS = 16 ", " CORR_COLUMNS = 17 "),
    ("below", "path", "if K >= CORR_COLUMNS and N * K * (K + 1) // 2 >= CORR_SMALL:", "if K >= CORR_COLUMNS:"),
    ("covariance", "usual", "return nancorr_pairs(mat, cov, minp)", "return nancorr_pairs(mat, False, minp)"),
    ("values", "usual", "return nancorr_pairs(mat, cov, minp)", "return nancorr_pairs(mat, cov)"),
    ("first", "infinities", "np.where(np.isnan(mat), np.inf, mat)", "np.where(np.isnan(mat), -np.inf, mat)"),
    ("inside", "infinities", "np.where(np.isnan(mat), np.inf, mat)", "np.where(np.isnan(mat), 0, mat)"),
    ("ties", "spearman", "        has_ties[0] |= j > i + 1\n", "        has_ties[0] = False\n"),
    ("rerank", "spearman", "has_ties[y], &mask[0, x], &scratch[0, 1])", "has_ties[y], &mask[0, y], &scratch[0, 1])"),
    ("group", "spearman", "&mask[0, b[0]], &scratch[0, w])", "&mask[0, a[0]], &scratch[0, w])"),
    ("minp", "spearman", "if nobs >= minp and divisor != 0", "if divisor != 0"),
    ("same", "spearman", "                if same:\n", "                if False:\n"),
)  # fmt: skip
# No result may depend on this. The old function never reads the rank of an infinity, and the
# new one multiplies it by zero. So a NaN that joins the tie of the infinities changes nothing.
UNUSED = (
    (
        "            rank[order[k]] = mean\n            if mask[order[k]]:\n",
        "            rank[order[k]] = -7.25\n            if mask[order[k]]:\n                rank[order[k]] = mean\n",
    ),
)


def build(name, text, *flags):
    BUILD.mkdir(parents=True, exist_ok=True)
    source, out = BUILD / f"{name}.pyx", BUILD / f"{name}.so"
    source.write_text(text)
    subprocess.run(
        [sys.executable, "-m", "cython", "-3", source, "-o", BUILD / f"{name}.c"],
        check=True,
    )
    subprocess.run(
        [CC, "-O3", "-ffp-contract=off", *flags, "-DNDEBUG", "-w", "-fPIC", "-shared",
         f"-I{np.get_include()}", f"-I{sysconfig.get_path('include')}",
         BUILD / f"{name}.c", "-lm", "-o", out], check=True)  # fmt: skip
    loader = importlib.machinery.ExtensionFileLoader(name, str(out))
    spec = importlib.util.spec_from_file_location(name, out, loader=loader)
    if spec is None:
        raise ImportError(f"no module in {out}")
    module = importlib.util.module_from_spec(spec)
    loader.exec_module(module)
    vars(module)["nancorr_pairs"] = STOCK["nancorr"]
    return module


def swap(text, pairs):
    for old, new in pairs:
        if text.count(old) != 1:
            raise ValueError(f"{text.count(old)} times {old!r}")
        text = text.replace(old, new)
    return text


def values(r, shape):
    a = r.standard_normal(shape)
    kind = r.integers(0, 8)
    with np.errstate(all="ignore"):
        if kind == 1:
            a *= 10.0 ** r.integers(-300, 300, shape)
        elif kind == 2:  # subnormal
            a *= 5e-324 * 2.0 ** r.integers(0, 60, shape)
        elif kind == 3:  # ties
            a = r.integers(-3, 4, shape).astype(float)
        elif kind == 4:
            a += 1e15
        elif kind == 5:
            a[r.random(shape) < 0.5] = -0.0
        elif kind == 6:  # overflow
            a *= 1e308
        elif kind == 7:
            a[:] = r.standard_normal()
    return a


def specials(r, a, p):
    m = r.random(a.shape)
    a[m < p] = np.nan
    if r.random() < 0.3:
        a[m < p / 5] = np.inf
        a[m < p / 10] = -np.inf


def missing(r, a):
    n, k = a.shape
    kind = r.integers(0, 7)
    if kind in (1, 2):
        specials(r, a, 0.02 if kind == 1 else 0.5)
    elif kind == 3:
        a[: r.integers(0, n + 1)] = np.nan
    elif kind == 4:
        for c in range(k):
            a[: r.integers(0, n + 1), c] = np.nan
    elif kind == 5:  # few patterns, shared by many columns
        groups = r.integers(1, 5)
        pattern = r.random((n, groups)) < r.uniform(0, 0.5)
        for c in range(k):
            g = r.integers(0, groups + 1)
            if r.random() < 0.2:
                a[r.random(n) < 0.1, c] = np.nan
            elif g < groups:
                a[pattern[:, g], c] = (np.nan, np.inf, -np.inf)[r.integers(0, 3)]
    elif kind == 6:
        a[:, r.random(k) < 0.4] = np.nan
        a[1:, r.random(k) < 0.2] = np.nan
    if r.random() < 0.2:
        a[:, 0] = np.where(np.isnan(a[:, 0]), a[:, 0], 3.25)
    if r.random() < 0.5:
        a = np.asfortranarray(a)
    return a[::-1, ::-1] if r.random() < 0.2 else a


def shape(r, columns):
    u = r.random()
    n = (
        r.integers(0, 4)
        if u < 0.2
        else r.integers(1000, 4000)
        if u > 0.97
        else r.integers(4, 140)
    )
    return int(n), int(r.integers(1, 9) if r.random() < 0.4 else r.integers(9, columns))


def corr(seed, new, count):
    r = np.random.default_rng(seed)
    for _ in range(count):
        a = missing(r, values(r, shape(r, 90)))
        options = {
            "cov": bool(r.integers(0, 2)),
            "minp": (None, 0, 1, 2, 30)[r.integers(0, 5)],
        }
        yield (
            "nancorr",
            STOCK["nancorr"](a, **options),
            new.nancorr(a, **options),
            a.shape,
        )


def spearman(seed, new, count):
    r = np.random.default_rng(seed)
    for _ in range(count):
        n, k = shape(r, 40)
        a = missing(r, values(r, (min(n, 400), k)))
        minp = (0, 1, 2, 30)[r.integers(0, 4)]
        name = "nancorr_spearman"
        # The wheel's function takes a mutable array.
        yield name, STOCK[name](a, minp=minp), getattr(new, name)(a, minp=minp), a.shape


FILLS = {
    "plain": lambda a: None,
    "column": lambda a: a.__setitem__((slice(None), 0), np.nan),
    "all": lambda a: a.fill(np.nan),
    "inf": lambda a: a.__setitem__((slice(0, 1), slice(0, None, 2)), np.inf),
    "minus": lambda a: a.__setitem__((slice(0, 1), slice(0, None, 2)), -np.inf),
    "constant": lambda a: a.__setitem__((slice(None), slice(0, None, 3)), 0.1),
    "first": lambda a: a.__setitem__(slice(0, 1), np.nan),
    "disjoint": lambda a: (a[::2, ::2].fill(np.nan), a[1::2, 1::2].fill(np.nan)),
    "tiny": lambda a: a.__imul__(5e-324),
    "huge": lambda a: a.__imul__(1e308),
    "gap": lambda a: (a.__imul__(1e308), a.__setitem__((slice(0, 1), 0), np.nan)),
}


def edges(seed, new, _count):
    """Every combination of small shapes, fills and min_periods, through DataFrame."""
    r = np.random.default_rng(seed)
    methods = {
        "corr": lambda d, m: d.corr(min_periods=m),
        "cov": lambda d, m: d.cov(min_periods=m),
        "spearman": lambda d, m: d.corr(method="spearman", min_periods=m),
    }
    for n in (0, 1, 2, 3, 4, 40, 65):
        for k in (0, 1, 2, 5, 33):
            for fill in FILLS.values():
                a = r.standard_normal((n, k))
                if a.size:
                    fill(a)
                d = pd.DataFrame(a)
                for m in (0, 1, 2, 3, 41):
                    for name, call in methods.items():
                        found = []
                        for functions in (STOCK, vars(new)):
                            for f in FUNCTIONS:
                                setattr(frame.libalgos, f, functions[f])
                            found.append(call(d, m).to_numpy())
                        yield name, *found, (n, k)
    for f in FUNCTIONS:
        setattr(frame.libalgos, f, STOCK[f])


def infinities(seed, new, _count):
    """NaN beside infinities in Spearman."""
    r = np.random.default_rng(seed)
    kinds = (np.nan, np.inf, -np.inf, 1.0, 2.0)
    name = "nancorr_spearman"
    # Every pair of columns with four such values
    columns = np.array(list(itertools.product(kinds, repeat=4))).T.copy()
    tables = [columns]
    tables += [columns[:, r.integers(0, columns.shape[1], 2)] for _ in range(300)]
    # Many equal infinities beside many NaN, and other finite values
    for _ in range(100):
        a = r.choice(kinds, (300, 3), p=r.dirichlet(np.ones(5)))
        a[a == 2] = r.standard_normal((a == 2).sum())
        tables.append(a)
    for a in tables:
        yield name, STOCK[name](a), getattr(new, name)(a), a.shape
    for a in tables[-50:]:
        d = pd.DataFrame(a.astype(np.float32))
        found = []
        for functions in (STOCK, vars(new)):
            frame.libalgos.nancorr_spearman = functions[name]
            found.append(d.corr(method="spearman").to_numpy())
        yield "float32", *found, a.shape
    frame.libalgos.nancorr_spearman = STOCK[name]


def near(r):
    """Tables next to the limits of nancorr, and whether many pairs run side by side."""
    for missing, rows, columns, many in (
        ("none", 5000, 1, False),
        ("none", 5000, 15, False),
        ("none", 481, 16, False),
        ("none", 482, 16, True),
        ("same", 5000, 15, False),
        ("same", 481, 16, False),
        ("same", 482, 16, True),
        ("starts", 5000, 15, False),
        ("starts", 481, 16, False),
        ("starts", 482, 16, True),
        ("starts", 15, 95, True),
        ("starts", 14, 95, False),
    ):
        a = r.standard_normal((rows, columns))
        if missing == "same":
            a[0] = np.nan
        elif missing == "starts":
            for c in range(columns):
                a[:c, c] = np.nan
        yield a, many


def limits(seed, new, _count):
    for a, _ in near(np.random.default_rng(seed)):
        yield "nancorr", STOCK["nancorr"](a), new.nancorr(a), a.shape


def path(seed, new, _count):
    """Which function runs. The results do not tell, because both give the same words."""
    for a, many in near(np.random.default_rng(seed)):
        found = []
        new.nancorr_many = lambda *_, found=found: found.append(True)
        new.nancorr_pairs = lambda *_, found=found: found.append(False)
        new.nancorr(a)
        yield "nancorr", [many], found, a.shape


CHECKS = {
    "corr": (corr, 1500),
    "spearman": (spearman, 700),
    "edges": (edges, 0),
    "infinities": (infinities, 0),
    "limits": (limits, 0),
}
OTHERS = {"usual": (corr, 1500), "path": (path, 0)}


def compare(check, seed, new, count=None):
    generate, usual = (CHECKS | OTHERS)[check]
    results = differ = 0
    for _, want, found, _ in generate(seed, new, count or usual):
        results += 1
        differ += np.asarray(want).tobytes() != np.asarray(found).tobytes()
    return results, differ


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--defects", action="store_true")
    a = p.parse_args()
    warnings.filterwarnings("ignore")
    text = SOURCE.read_text()
    bad = 0
    if a.defects:
        for name, check, old, new in DEFECTS:
            # Columns that miss the same rows reach the line of "same" only in a small
            # table, which makes no groups.
            change = [x for x in LIMITS if name != "same" or "SPEARMAN" not in x[0]]
            if check in OTHERS:
                change = ()
            module = build(f"defect_{name}", swap(text, ((old, new), *change)), "-O1")
            results, differ = compare(check, 7, module, 200)
            bad += not differ
            word = "found" if differ else "MISSED"
            print(f"{name}: {word}, {differ} of {results} results differ", flush=True)
    else:
        for name, source in (("plain", text), ("every", swap(text, LIMITS))):
            module = build(f"corr_{name}", source)
            for check in CHECKS:
                results, differ = compare(check, 11, module)
                bad += differ
                print(f"{name} {check}: {results} results, {differ} differ", flush=True)
        module = build("corr_unused", swap(text, UNUSED))
        for check in ("spearman", "infinities"):
            results, differ = compare(check, 11, module)
            bad += differ
            print(f"unused {check}: {results} results, {differ} differ", flush=True)
        results, differ = compare("path", 11, build("corr_path", text))
        bad += differ
        print(f"path: {results} tables, {differ} take another loop", flush=True)
    sys.exit(bad > 0)


if __name__ == "__main__":
    main()
