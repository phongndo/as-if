"""Compare LightGBM, built with benchmarks/lightgbm/blocks.patch, with the wheel, byte by byte.

Run with build/lightgbm/venv/bin/python after benchmarks/lightgbm/build.sh. Without a mode it
compares every build with its baseline: random models made to be awkward, a few trained ones, every kind of
input and output, and on which side of the limits the new code runs. --defects plants an error at a time in
the C++ code, and each must be found. --own runs LightGBM's own tests of the Python package on
the patched library. It needs `build.sh main`, which fetches them and also adds LightGBM main to the comparison.
"""

import argparse
import ctypes
import itertools
import json
import os
import shlex
import shutil
import subprocess
import sys
import tempfile
import warnings
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

os.environ["OPENBLAS_NUM_THREADS"] = "1"

import lightgbm
import numpy as np
import pandas as pd
import pyarrow as pa
from lightgbm import basic
from scipy import sparse

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / "build/lightgbm"
ZERO = float(np.float32(1e-35))  # up to here LightGBM takes a value for 0
AWKWARD = np.array(
    [
        *(0.0, -0.0, ZERO, -ZERO, np.nextafter(ZERO, 1), 1e-36, -1e-36, 5e-324),
        *(1.0, -1.0, np.nextafter(1.0, 2), np.nextafter(1.0, 0), 0.5, 2.0, 3.0),
        *(31.0, 32.0, 33.0, 64.0, 100.0, 1e300, -1e300, np.finfo(float).max),
        *(0.1, float(np.float32(0.1))),
    ]
)
ROWS = (1, 5, 31, 32, 33, 40, 63, 64, 65, 96, 127, 128, 129, 150, 200, 257, 300, 400)
LIMIT = 32  # rows for each thread, or the old code runs
WORK = 4800  # and rows for each thread times trees
OBJECTIVES = (
    ("regression", 1, False),
    ("binary sigmoid:1", 1, False),
    ("regression", 1, True),
    ("poisson", 1, False),
    ("multiclass num_class:3", 3, False),
)

BLOCK, HEADER, API = (
    "src/application/block_predictor.cpp",
    "src/application/block_predictor.hpp",
    "src/c_api.cpp",
)
KNOWN = "if (feature.first < num_feature_"
TINY = "dst[j] = std::fabs(value) <= kZeroThreshold ? 0.0 : value;"
# name, check that finds it, file, old text, new text
DEFECTS = (
    ("less", "words", BLOCK, "go_left = fval <= threshold[node]", "go_left = fval < threshold[node]"),
    ("nan-as-zero", "words", BLOCK, "((is_nan_missing ^ 1) & zero_left)", "0"),
    ("direction", "words", BLOCK, "(is_nan_missing & default_left)", "(is_nan_missing & (default_left ^ 1))"),
    ("zero-missing", "words", BLOCK, "= kCategoricalMask | (MissingType::Zero << 2);", "= kCategoricalMask;"),
    ("category", "words", BLOCK, "= kCategoricalMask | (MissingType::Zero << 2);", "= MissingType::Zero << 2;"),
    ("nan-table", "words", BLOCK, "return found != 0;", "return false;"),
    ("nan-rows", "words", BLOCK, "has_nan |= std::isnan(feature.second);", ""),
    ("other-row", "words", BLOCK, "rows[num_feature * row +", "rows[num_feature * (row & 31) +"),
    ("reverse", "words", BLOCK, "*model_->models_[i * num_output + k];", "*model_->models_[(2 * start_iteration + num_iteration - 1 - i) * num_output + k];"),
    ("first-tree", "words", BLOCK, "for (int i = start_iteration; i < start_iteration + num_iteration; ++i)", "for (int i = 0; i < num_iteration; ++i)"),
    ("leaf-trees", "words", BLOCK, "*model_->models_[start_tree + i]", "*model_->models_[i]"),
    ("tiny-rows", "words", BLOCK, f"static_cast<double>(src[j]);\n          {TINY}", "static_cast<double>(src[j]);\n          dst[j] = value;"),
    ("tiny-columns", "words", BLOCK, f"static_cast<double>(src[step * j]);\n          {TINY}", "static_cast<double>(src[step * j]);\n          dst[j] = value;"),
    ("not-cleared", "words", BLOCK, "buffer[num_feature * j + feature.first] = 0.0;", ""),
    ("block-table", "words", BLOCK, "get_block(first, size,", "get_block(begin, size,"),
    ("block-rows", "words", BLOCK, "get_row(first + j)", "get_row(begin + j)"),
    ("lost-row", "words", BLOCK, "(num_rows) * (share + 1) / num_shares)", "(num_rows) / num_shares * (share + 1))"),
    ("wide-sparse", "words", BLOCK, f"{KNOWN}) {{\n              buffer", f"{KNOWN} + (j + 1 < size)) {{\n              buffer"),
    ("average", "words", BLOCK, "if (model_->average_output_) {", "if (false) {"),
    ("transform", "words", BLOCK, "  if (is_raw_score) {", "  if (true) {"),
    ("linear", "words", BLOCK, "if (tree->is_linear()) {", "if (false) {"),
    ("early-stop", "words", API, "config.pred_early_stop || predict_type == C_API_PREDICT_CONTRIB", "predict_type == C_API_PREDICT_CONTRIB"),
    ("contributions", "words", API, "config.pred_early_stop || predict_type == C_API_PREDICT_CONTRIB", "config.pred_early_stop"),
    ("rows-limit", "paths", HEADER, "kMinRows = 32;", "kMinRows = 33;"),
    ("threads-limit", "paths", HEADER, "num_rows / OMP_NUM_THREADS() >= kMinRows", "num_rows >= kMinRows"),
    ("work-limit", "paths", HEADER, "* num_trees >= kMinWork", "* num_trees > kMinWork"),
    ("work-rows", "paths", HEADER, "(num_rows / OMP_NUM_THREADS()) * num_trees", "(num_rows) * num_trees"),
    ("work-trees", "paths", API, "NumPredictOneRow(start_iteration, num_iteration, true, false)", "NumPredictOneRow(0, -1, true, false)"),
    ("columns-limit", "paths", BLOCK, "(1 << 16) / num_feature_", "(1 << 17) / num_feature_"),
    ("halves-limit", "paths", HEADER, "max_rows_ >= 2 * kMinRows", "max_rows_ >= kMinRows"),
)  # fmt: skip


class Filled:
    """numpy for LightGBM's Python package, with NaN where an array holds what the memory held."""

    def __getattr__(self, name):
        return getattr(np, name)

    @staticmethod
    def empty(shape, dtype=float):
        return np.full(shape, np.nan if np.dtype(dtype).kind == "f" else 0, dtype)


basic.np = Filled()


def load(path):
    if path == "stock":
        path = BUILD / "lib-stock.so"
    library = ctypes.CDLL(str(path))
    library.LGBM_GetLastError.restype = ctypes.c_char_p
    return library


def tree(r, number, columns, shape):
    """The text of a random tree. Nodes have numbers as in LightGBM: a split keeps its left leaf's."""
    low, high = {
        "leaf": (1, 2),
        "split": (2, 3),
        "chain": (3, 70),
        "any": (2, 64),
        "big": (200, 700),
    }[shape]
    leaves = int(r.integers(low, high))
    nodes = leaves - 1
    child = [[0] * nodes, [0] * nodes]
    places: list[tuple[int, int] | None] = [None]
    for node in range(nodes):
        last = shape == "chain" and r.random() < 0.97
        at = len(places) - 1 if last else int(r.integers(len(places)))
        place = places[at]
        if place is not None:
            side, parent = place
            child[side][parent] = node
        places[at] = (0, node)
        places.append((1, node))
        if shape == "chain" and r.random() < 0.5:
            places[at], places[-1] = places[-1], places[at]
    for leaf, place in enumerate(places):
        if place is not None:
            side, parent = place
            child[side][parent] = ~leaf
    threshold, decision, ends, sets = [], [], [0], []
    for _ in range(nodes):
        left = int(r.integers(2)) << 1
        if r.random() < 0.2:  # by category, missing type none or NaN
            words = int(r.integers(1, 5))
            threshold.append(len(ends) - 1)
            sets += r.integers(0, 2**32, words).tolist()
            ends.append(ends[-1] + words)
            decision.append(1 | left | int(r.choice([0, 2])) << 2)
        else:
            special = r.random() < 0.5
            threshold.append(float(r.choice(AWKWARD) if special else r.normal()))
            decision.append(left | int(r.integers(3)) << 2)
    values = r.normal(size=leaves) * 10.0 ** r.integers(-12, 12, leaves)
    extreme = r.random(leaves) < 0.1
    values[extreme] = r.choice([0.0, -0.0, 1e300, -1e300, 1e-300], extreme.sum())
    fields = {"num_leaves": [leaves], "num_cat": [len(ends) - 1]}
    if nodes:
        fields |= {
            "split_feature": r.integers(0, columns, nodes).tolist(),
            "split_gain": [1] * nodes,
            "threshold": threshold,
            "decision_type": decision,
            "left_child": child[0],
            "right_child": child[1],
        }
    fields["leaf_value"] = values.tolist()
    if nodes:
        fields |= {
            "leaf_weight": [1] * leaves,
            "leaf_count": [1] * leaves,
            "internal_value": [1] * nodes,
            "internal_weight": [1] * nodes,
            "internal_count": [1] * nodes,
        }
    if sets:
        fields |= {"cat_boundaries": ends, "cat_threshold": sets}
    lines = [f"{name}={' '.join(map(repr, some))}" for name, some in fields.items()]
    more = ["is_linear=0", "shrinkage=1"]
    return "\n".join([f"Tree={number}", *lines, *more]) + "\n\n\n"


def awkward(r, columns, trees):
    """The text of a random model, and its number of classes."""
    objective, classes, average = OBJECTIVES[r.integers(len(OBJECTIVES))]
    shapes = ["leaf", "split", "chain", "any", "any", "big"]
    some = [tree(r, i, columns, str(r.choice(shapes))) for i in range(trees * classes)]
    head = [
        *("tree", "version=v4", f"num_class={classes}"),
        *(f"num_tree_per_iteration={classes}", "label_index=0"),
        *(f"max_feature_idx={columns - 1}", f"objective={objective}"),
        *(["average_output"] if average else []),
        "feature_names=" + " ".join(f"f{i}" for i in range(columns)),
        "feature_infos=" + " ".join(["[-1e300:1e300]"] * columns),
        "tree_sizes=" + " ".join(str(len(t)) for t in some),
    ]
    end = "end of trees\n\nfeature_importances:\n\nparameters:\nend of parameters\n\npandas_categorical:null\n"
    return "\n".join(head) + "\n\n" + "".join(some) + end


def values(r, rows, columns):
    """Plain numbers, those next to every rule, categories, NaN and infinities."""
    x, kind = r.normal(size=(rows, columns)), r.random((rows, columns))
    if r.random() < 0.2:  # a table without any of these
        return x
    for low, high, some in (
        (0.0, 0.35, AWKWARD),
        (0.35, 0.5, [np.nan]),
        (0.5, 0.65, np.arange(-3.0, 170.0)),
        (0.65, 0.67, [np.inf, -np.inf]),
    ):
        at = (low <= kind) & (kind < high)
        x[at] = r.choice(some, at.sum())
    return x


def forms(x):
    """The table in every form that predict takes."""
    yield "rows", x
    yield "columns", np.asfortranarray(x)
    with np.errstate(over="ignore"):
        yield "float32", x.astype(np.float32)
        yield "float32 columns", np.asfortranarray(x.astype(np.float32))
    csr = sparse.csr_matrix(np.where(np.abs(x) < 0.3, 0.0, x))
    yield "csr", csr
    yield "csc", csr.tocsc()
    stored = sparse.csr_matrix(x)  # with zeros and tiny values in their places
    stored.data[::7], stored.data[1::11] = 0.0, -1e-36
    yield "stored zeros", stored
    yield "frame", pd.DataFrame(x)
    names = [f"c{i}" for i in range(x.shape[1])]
    yield "arrow", pa.table(list(map(pa.array, x.T)), names=names)


def by_pointers(booster, x, kind, threads):
    """LGBM_BoosterPredictForMats takes a pointer for each row. Python has no way to it."""
    count = booster.num_trees() if kind == 2 else booster.num_model_per_iteration()
    answer, size = np.full(len(x) * count, np.nan), ctypes.c_int64(0)
    table = (ctypes.c_void_p * len(x))(*(row.ctypes.data for row in x))
    plain = map(ctypes.c_int, (1, len(x), x.shape[1], kind, 0, -1))
    basic._safe_call(
        basic._LIB.LGBM_BoosterPredictForMats(
            *(booster._handle, table, *plain),
            f"num_threads={threads} predict_disable_shape_check=true".encode(),
            *(ctypes.byref(size), ctypes.c_void_p(answer.ctypes.data)),
        )
    )
    return answer


def predictions(r, x, trees, everything):
    """Names and functions of a booster, for every kind of call."""
    threads = int(r.integers(1, 5))
    if r.random() < 0.7:  # as many as the new code accepts
        most = max(LIMIT, -(-WORK // max(1, trees * 4 // 5)))
        threads = min(threads, max(1, len(x) // most))
    plain = {"num_threads": threads, "predict_disable_shape_check": True}
    outputs = ({}, {"raw_score": True}, {"pred_leaf": True})
    for (form, table), output in itertools.product(forms(x), outputs):
        if everything or r.random() < 0.3:
            given = plain | output
            yield (
                f"{form} {given}",
                lambda b, table=table, given=given: b.predict(table, **given),
            )
    for kind in range(3):
        yield (
            f"pointers {kind} {threads}",
            lambda b, kind=kind: by_pointers(b, x, kind, threads),
        )
    start, count = int(r.integers(trees)), int(r.integers(1, trees + 1))
    if r.random() < 0.7:  # most of the trees, enough for the new code
        start, count = int(r.integers(1, trees // 5 + 2)), max(1, trees * 4 // 5)
    for more in (
        *({"start_iteration": start, "num_iteration": count, **o} for o in outputs),
        {
            "pred_early_stop": True,
            "pred_early_stop_freq": 3,
            "pred_early_stop_margin": 0.5,
        },
        *([{"pred_contrib": True}] if len(x) < 130 else []),
    ):
        given = plain | more
        yield f"{given}", lambda b, given=given: b.predict(x, **given)
    narrow, wide = x[:, : max(1, x.shape[1] - 2)], np.hstack([x, x[:, :3]])
    for width, some in (("narrow", narrow), ("wide", wide)):
        for form, table in forms(some):
            yield f"{width} {form}", lambda b, table=table: b.predict(table, **plain)
        yield (
            f"{width} pointers",
            lambda b, some=some: by_pointers(b, some, 0, threads),
        )


class Pair:
    """One model in two libraries."""

    def __init__(self, libraries, **source):
        self.libraries, self.boosters = libraries, []
        for basic._LIB in libraries:
            self.boosters.append(lightgbm.Booster(**source))

    def answers(self, call):
        for library, booster in zip(self.libraries, self.boosters, strict=True):
            basic._LIB = library
            try:
                y = call(booster)
            except (basic.LightGBMError, ValueError) as error:
                yield "error", str(error)
                continue
            y = np.asarray(y.toarray() if sparse.issparse(y) else y)
            yield y.dtype, y.shape, y.tobytes()

    def close(self):
        for basic._LIB, booster in zip(self.libraries, self.boosters, strict=True):
            booster.__del__()
            booster._handle = None


def both(name, pair, some):
    for what, call in some:
        old, new = pair.answers(call)
        if old[0] == "error":  # not from the library that is right
            raise ValueError(f"{name} {what}: {old[1]}")
        yield f"{name} {what}", old == new


def words(old, new, seed, count):
    """Random models with random tables, and small trained models."""
    libraries = load(old), load(new)
    for i in range(count):
        r = np.random.default_rng([seed, i])
        columns = int(r.choice([1, 2, 3, 7, 20, 60, 1000]))
        trees, rows = int(r.integers(1, 40)), int(r.choice(ROWS))
        if rows >= LIMIT and r.random() < 0.8:  # enough for the new code
            trees = max(trees, -(-WORK // rows) * 5 // 4 + 1)
        pair = Pair(libraries, model_str=awkward(r, columns, trees))
        x = values(r, rows, columns)
        some = predictions(r, x, trees, columns < 100)
        yield from both(f"model {seed} {i}, {x.shape}", pair, some)
        pair.close()
    r = np.random.default_rng([seed, count])
    x = r.normal(size=(3000, 12))
    x[r.random(x.shape) < 0.05] = np.nan
    y = np.nansum(x[:, :3], 1) + np.nan_to_num(x[:, 3] * x[:, 4])
    basic._LIB = load("stock")
    for more in ({}, {"linear_tree": True}, {"boosting": "dart"}):
        given = {"verbosity": -1, "num_leaves": 15, "num_threads": 2, **more}
        model = lightgbm.train(given, lightgbm.Dataset(x, y), 30)
        text = model.model_to_string()
        pair = Pair(libraries, model_str=text)
        if not more:
            # At 30 trees, 160 rows per worker just meet the work threshold.
            # The odd last row is left at the NaN sentinel if the partition
            # divides the row count before multiplying by the share number.
            rows = x[: 2 * (WORK // 30) + 1]
            uneven = [
                ("321 rows, 2 threads", lambda b, rows=rows: by_pointers(b, rows, 0, 2))
            ]
            yield from both("uneven shares", pair, uneven)
        some = predictions(r, x[: r.integers(200, 700)].copy(), 30, True)
        if "linear_tree" in more:  # contributions do not exist for these
            some = (s for s in some if "pred_contrib" not in s[0])
        yield from both(f"trained {more}", pair, some)
        pair.close()
        basic._LIB = libraries[0]


def paths(_old, new, seed, _count):
    """On which side of the limits the new code runs. In the library new it ends with an error."""
    some = {
        "start_iteration": 1,
        "num_iteration": -(-WORK // 128),
    }  # and not the whole model
    library = basic._LIB = load(new)
    r = np.random.default_rng(seed)
    for columns, sizes in (
        (5, (1, 16, 31, 32, 33, 63, 64, 65, 95, 96, 127, 128, 129)),
        (1024, (31, 32, 65, 127, 128)),
        (1025, (32, 128, 300)),
    ):
        total = -(-WORK // LIMIT) + 1
        booster = lightgbm.Booster(model_str=awkward(r, columns, total))
        exact = WORK // LIMIT // booster.num_model_per_iteration()
        for rows, threads, given in itertools.product(
            sizes,
            (1, 2, 4),
            (
                {},
                {"pred_leaf": True},
                {**some, "raw_score": True},
                {"num_iteration": 1},
                {"num_iteration": exact},
                {"pred_early_stop": True},
                {"pred_contrib": True},
            ),
        ):
            old = columns > 1024 or {*given} & {"pred_early_stop", "pred_contrib"}
            trees = min(given.get("num_iteration", total), total)
            trees *= booster.num_model_per_iteration()
            each = rows // threads
            want = each >= LIMIT and each * trees >= WORK and not old
            x = values(r, rows, columns)
            try:
                booster.predict(x, num_threads=threads, **given)
                found = False
            except basic.LightGBMError as error:
                found = str(error) == "trap"
            yield f"{x.shape} {threads} threads {given}: {found}", found == want
        basic._LIB = library
        booster.__del__()
        booster._handle = None


CHECKS = {"words": words, "paths": paths}


def compare(check, old, new, seed, count):
    """The number of results, how many differ, and the first of these."""
    warnings.filterwarnings("ignore")
    np.seterr(all="ignore")
    calls, bad = 0, []
    for text, same in CHECKS[check](old, new, seed, count):
        calls += 1
        if not same:
            bad.append(text)
    return calls, len(bad), bad[:3]


def plant(folder, defect):
    """The patched library with one error in its source."""
    name, check, file, old, new = defect
    source, objects = folder / f"tree-{name}", folder / f"objects-{name}"
    shutil.copytree(BUILD / "tree-pass", source)
    shutil.copytree(BUILD / "objects-pass", objects)
    text = (source / file).read_text()
    if text.count(old) != 1:
        raise ValueError(f"{name}: {text.count(old)} times {old!r}")
    (source / file).write_text(text.replace(old, new))
    if check == "paths":
        text = (source / BLOCK).read_text()
        start = "  const int num_shares = OMP_NUM_THREADS();\n"
        if text.count(start) != 1:
            raise ValueError("no place for the trap")
        text = text.replace(start, f'  Log::Fatal("trap");\n{start}')
        (source / BLOCK).write_text(text)
    # objects of files that include the changed one
    again = {BLOCK: [BLOCK], API: [API], HEADER: [BLOCK, API]}[file]
    commands = json.loads((BUILD / "objects-pass/compile_commands.json").read_text())
    for entry in commands:
        if any(entry["file"].endswith(f"tree-pass/{f}") for f in again):
            command = entry["command"].replace(str(BUILD / "tree-pass"), str(source))
            command = command.replace(str(BUILD / "objects-pass"), str(objects))
            subprocess.run([*shlex.split(command), "-w"], check=True, cwd=objects)
            linker = shlex.split(command)[0]
    library = folder / f"{name}.so"
    [archive] = objects.rglob("libnanoarrow_static.a")
    parts = sorted(objects.rglob("*.cpp.o"))
    command = [linker, "-shared", "-fopenmp", *parts, archive, "-o", library]
    subprocess.run(command, check=True)
    shutil.rmtree(source)
    shutil.rmtree(objects)
    return library


def defects(pool, only):
    missed = 0
    todo = [d for d in DEFECTS if not only or d[0] in only]
    with tempfile.TemporaryDirectory(dir=BUILD) as folder:
        jobs = [pool.submit(plant, Path(folder), d) for d in todo]
        found = [
            pool.submit(compare, d[1], "stock", job.result(), 7, 25)
            for d, job in zip(todo, jobs, strict=True)
        ]
        for d, job in zip(todo, found, strict=True):
            calls, bad, _ = job.result()
            missed += not bad
            word = "found" if bad else "MISSED"
            print(f"{d[0]}: {word}, {bad} of {calls} differ ({d[1]})", flush=True)
    return missed


def equality(pool, count, seeds):
    library = {name: BUILD / f"lib-{name}.so" for name in ("main", "main-pass")}
    pairs: list[tuple[str | Path, Path]] = [
        ("stock", BUILD / f"lib-{x}.so")
        for x in ("again", "again-alt", "pass", "pass-alt")
    ]
    if library["main-pass"].exists():
        pairs.append((library["main"], library["main-pass"]))
    jobs = [
        (Path(new).stem, pool.submit(compare, "words", old, new, seed, count))
        for old, new in pairs
        for seed in range(seeds)
    ]
    trap = BUILD / "lib-trap.so"
    jobs.append(("which code runs", pool.submit(compare, "paths", None, trap, 0, 0)))
    reach = [
        pool.submit(compare, "words", "stock", trap, seed, count)
        for seed in range(seeds)
    ]
    bad = 0
    for name, found in itertools.groupby(jobs, lambda j: j[0]):
        calls, differ, first = zip(*(j.result() for _, j in found), strict=True)
        print(
            f"{name}: {sum(calls)} results, {sum(differ)} differ",
            *itertools.chain(*first),
            flush=True,
        )
        bad += sum(differ)
    calls, new, _ = zip(*(j.result() for j in reach), strict=True)
    print(f"{sum(new)} of {sum(calls)} results come from the new code", flush=True)
    return bad


def own(name, files):
    """LightGBM's own tests of its Python package, with one of the libraries."""
    folder = BUILD / "tree-tests/tests/python_package_test"
    if not folder.is_dir():
        raise SystemExit("run benchmarks/lightgbm/build.sh main")
    with tempfile.TemporaryDirectory(dir=BUILD) as place:
        package = Path(place) / "lightgbm"
        shutil.copytree(Path(lightgbm.__file__).parent, package)
        shutil.copy(BUILD / f"lib-{name}.so", package / "lib/lib_lightgbm.so")
        command = [sys.executable, "-B", "-m", "pytest", "-q", "-p", "no:cacheprovider"]
        command += [f"--basetemp={place}/tmp", *files]
        env = os.environ | {"PYTHONPATH": place, "OMP_NUM_THREADS": "2"}
        return subprocess.run(command, cwd=folder, env=env, check=False).returncode


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--defects", nargs="*", metavar="NAME")
    p.add_argument("--own", metavar="LIBRARY", help="pass, or again to compare")
    p.add_argument("--models", type=int, default=60, help="random ones for each seed")
    p.add_argument("--seeds", type=int, default=4)
    p.add_argument("--jobs", type=int, default=2)
    a = p.parse_args()
    if a.own:
        names = "basic", "engine", "arrow", "sklearn", "consistency"
        sys.exit(own(a.own, [f"test_{name}.py" for name in names]))
    with ProcessPoolExecutor(a.jobs) as pool:
        if a.defects is not None:
            bad = defects(pool, a.defects)
        else:
            bad = equality(pool, a.models, a.seeds)
    sys.exit(bad > 0)


if __name__ == "__main__":
    main()
