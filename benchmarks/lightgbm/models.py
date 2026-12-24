"""Make the data of lightgbm-predict-plan.md and train its models, with the released wheel.

usage: python3 models.py FOLDER JOBS [NAME...]
Writes FOLDER/NAME.txt for each model, and FOLDER/rows-DATA.npy with rows that no model has seen.
Trains JOBS models at a time, each with one thread, so that models.sha256 can name the results.
Files that exist are kept.
"""

import hashlib
import io
import os
import sys
import tarfile
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import lightgbm
import numpy as np

# Forest covertypes and California housing, the files that scikit-learn takes. build.sh fetches them.
FILES = {
    "covtype.data.gz": "614360d0257557dd1792834a85a1cdebfadc3c4f30b011d56afee7ffb5b15771",
    "cal_housing.tgz": "aaa5c9a6afe2225cc2aed2723682ae403280c4a3695a2ddda4ffb5d8215ea681",
}
BINARY = {"objective": "binary"}
FOREST = {
    **BINARY,
    "boosting": "rf",
    "bagging_freq": 1,
    "bagging_fraction": 0.63,
    "feature_fraction": 0.3,
    "min_data_in_leaf": 1,
}
# data, trees (for each class), leaves, parameters
MODELS = {
    "covtype-100x31": ("covtype", 100, 31, BINARY),
    "covtype-500x31": ("covtype", 500, 31, BINARY),
    "covtype-100x255": ("covtype", 100, 255, BINARY),
    "covtype-500x255": ("covtype", 500, 255, BINARY),
    "california-300x31": ("california", 300, 31, {"objective": "regression"}),
    "missing-500x63": ("missing", 500, 63, BINARY),
    "columns200-200x63": ("columns200", 200, 63, {"objective": "regression"}),
    "columns1000-200x63": ("columns1000", 200, 63, {"objective": "regression"}),
    "columns2000-200x63": ("columns2000", 200, 63, {"objective": "regression"}),
    "classes7-100x31": (
        "classes7",
        100,
        31,
        {"objective": "multiclass", "num_class": 7},
    ),
    "categories-100x31": ("categories", 100, 31, BINARY),
    "forest-100x4095": ("covtype", 100, 4095, FOREST),
    # little work for each block, so the least gain near the limit
    "covtype-20x31": ("covtype", 20, 31, BINARY),
    "covtype-100x4": ("covtype", 100, 4, BINARY),
}
# Rows for training, and rows that are kept for predictions
SPLIT = {
    "california": (15000, 5000),
    "columns200": (40000, 5000),
    "columns1000": (30000, 5000),
    "columns2000": (15000, 2000),
    "covtype": (400000, 100000),
}


def source(folder, name):
    path = folder / name
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != FILES[name]:
        raise ValueError(f"{path} is another file")
    return path, raw


def covtype(folder):
    path, _ = source(folder, "covtype.data.gz")
    table = np.loadtxt(path, delimiter=",")
    table = table[np.random.default_rng(0).permutation(len(table))]
    return table[:, :-1], table[:, -1]


def california(folder):
    """Eight columns, averages for each household, as scikit-learn has them."""
    _, raw = source(folder, "cal_housing.tgz")
    with tarfile.open(fileobj=io.BytesIO(raw)) as files:
        member = files.extractfile("CaliforniaHousing/cal_housing.data")
        table = np.loadtxt(member, delimiter=",")
    table = table[np.random.default_rng(0).permutation(len(table))]
    longitude, latitude, age, rooms, bedrooms, people, homes, income, value = table.T
    x = (income, age, rooms / homes, bedrooms / homes, people, people / homes)
    return np.column_stack([*x, latitude, longitude]), value / 100000.0


def synthetic(columns, rows, gaps=0.0):
    """Every column counts a little, and the target is not linear."""
    r = np.random.default_rng([3, columns])
    x, weights = r.standard_normal((rows, columns)), r.standard_normal((columns, 5))
    weights *= (30 / columns) ** 0.5
    # Without a matrix product and tanh, whose last bits depend on the processor
    parts = np.zeros((rows, 5))
    for column, some in zip(x.T, weights, strict=True):
        parts += column[:, None] * some
    a, b, c, d, e = parts.T
    y = a / (1 + abs(a)) + b / (1 + abs(b)) + c / (1 + abs(c)) + d * e / 30
    y += 0.5 * r.standard_normal(rows)
    x[r.random(x.shape) < gaps] = np.nan
    return x, y


def data(folder, name):
    """Features, target, and the number of the categorical columns."""
    if name == "california":
        return *california(folder), []
    if name == "missing":  # 5% of the values
        x, y = synthetic(30, 420000, 0.05)
        return x, y > 0, []
    if name.startswith("columns"):
        return *synthetic(int(name[7:]), sum(SPLIT[name])), []
    x, kind = covtype(folder)
    if name == "classes7":
        return x, kind - 1, []
    if name == "categories":  # wilderness area and soil type as they are meant
        area, soil = x[:, 10:14].argmax(1), x[:, 14:].argmax(1)
        return np.column_stack([x[:, :10], area, soil]), kind == 2, [10, 11]
    return x, kind == 2, []


def train(folder, name):
    which, trees, leaves, more = MODELS[name]
    path, rows = folder / f"{name}.txt", folder / f"rows-{which}.npy"
    if path.is_file() and rows.is_file():
        return
    x, y, categories = data(folder, which)
    count, keep = SPLIT.get(which, (400000, 20000))
    part = folder / f"part-{name}"
    with part.open("wb") as f:
        np.save(f, x[-keep:])
    os.replace(part, rows)
    parameters = {
        "num_threads": 1,  # with more, two of the models depended on their number
        "num_leaves": leaves,
        "seed": 1,
        "deterministic": True,
        "force_row_wise": True,
        "verbosity": -1,
        **more,
    }
    table = lightgbm.Dataset(x[:count], y[:count], categorical_feature=categories)
    lightgbm.train(parameters, table, trees).save_model(part)
    os.replace(part, path)
    print(f"{name}: {hashlib.sha256(path.read_bytes()).hexdigest()}", flush=True)


def main():
    folder, jobs, names = Path(sys.argv[1]), int(sys.argv[2]), sys.argv[3:]
    names = names or sorted(MODELS, key=lambda n: -MODELS[n][1] * MODELS[n][2])
    with ProcessPoolExecutor(jobs) as pool:
        list(pool.map(train, [folder] * len(names), names))


if __name__ == "__main__":
    main()
