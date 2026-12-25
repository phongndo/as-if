"""Read the exploratory record of bits.patch: the rule for its two limits, the run that failed twice, and the diagnoses.

See boolean-distances-plan.md and docs/boolean-distances.md. The unit tests compare both texts with what this finds.
No official session ran, so nothing here is a claim about speed.
"""

import gzip
import json
import re
from itertools import pairwise
from pathlib import Path
from statistics import median

from record import require

HERE = Path(__file__).parent
RECORD = HERE / "evidence/boolean-distances-screens.json.gz"
PATCH = HERE / "scipy_distance/bits.patch"
METRICS = (
    "jaccard",
    "hamming",
    "dice",
    "rogerstanimoto",
    "russellrao",
    "sokalsneath",
    "yule",
)
COLUMNS = 4, 8, 12, 16, 20, 24, 32, 48, 64, 96, 128
PAIRS = 0, 1, 2, 4, 8, 16, 24, 32, 50, 64, 100, 150  # for each row that is read
LEAST = 0.95


def value(cell):
    """Seconds, control and ratio in the worse of its forms: one table again and again, or another in every call."""
    return min(cell[4].values(), key=lambda form: form[2])


def pairs(cell):
    """The pairs of rows for each row that is read."""
    rows = cell[2]
    if len(rows) == 2:
        return rows[0] * rows[1] / (rows[0] + rows[1])
    return (rows[0] - 1) / 2


def smallest(steps, cells, size):
    """The first step from which on no cell loses, and the next step, which is the limit."""
    for step, limit in pairwise(steps):
        some = [c for c in cells if size(c) >= step]
        if some and all(value(c)[2] >= LEAST for c in some):
            return step, limit
    raise ValueError("no step holds")


def limits(cells):
    """((C0, limit of the columns), (P0, limit of the pairs for each row))"""
    columns = smallest(COLUMNS, [c for c in cells if c[1] == "bool"], lambda c: c[3])
    doubles = [c for c in cells if c[1] != "bool" and c[3] >= columns[1]]
    return columns, smallest(PAIRS, doubles, pairs)


def failures(cells):
    """Point 6: the cells that lose more than 5% while the control is within 2%, and those where it is not."""
    lost = [c for c in cells if value(c)[2] < LEAST]
    fail = [c for c in lost if abs(value(c)[1] - 1) <= 0.02]
    return fail, [c for c in lost if c not in fail]


def compiled():
    """The limits in the patch."""
    names = r"bits_least_cols = (\d+), bits_least_pairs = (\d+)"
    [found] = re.findall(names, PATCH.read_text())
    return [int(x) for x in found]


def first_look(record):
    """How many times faster each way was than SciPy with booleans, by metric, shape and way."""
    ms = {(m, tuple(shape), way): t for m, shape, way, t in record["first_look"]}
    return {
        (m, shape, way): ms[m, shape, "stock"] / t for (m, shape, way), t in ms.items()
    }


def quiet(record):
    """How many times as fast as the wheel each arm was in the quiet run, by metric, shape and kind of table."""
    found = {}
    for metric, shape, kind, arm, _, ratio, _, _ in record["quiet"]["times"]:
        found.setdefault((metric, *shape, kind), {})[arm] = ratio
    return found


def more_work(record):
    """How many more instructions the patch runs in calls that keep the old loop.

    By whether the patch names the metric, by cdist or pdist, and by the other arm.
    """
    found = {}
    for metric, _, rows, _, arms in record["counts"]:
        for arm in ("wheel", "copy", "again"):
            more = arms["patch"][0] - arms[arm][0]
            key = metric in METRICS, "cdist" if len(rows) == 2 else "pdist", arm
            found.setdefault(key, []).append(more)
    return {key: (min(some), max(some)) for key, some in found.items()}


def tiny(record, base, kinds=("bool", "f8", "random", "other")):
    """The last quiet run by CPU and arm. The name of an arm ends with the number of its file.

    How many cells are below 0.95 of the speed of the base, the lowest and the median ratio, each in the worse
    of the two forms of a call, and the median of the extra nanoseconds over cells and forms.
    """
    found = {}
    for run in record["tiny"]:
        cells = [c for c in run["cells"] if c[1] in kinds]
        at = run["arms"].index(f"{base}-0")
        for i, arm in enumerate(run["arms"]):
            ratios = [
                min(form[i] for form in c[5 if base == "again" else 6].values())
                for c in cells
            ]
            more = [form[i] - form[at] for c in cells for form in c[4].values()]
            below = sum(r < LEAST for r in ratios)
            found[run["cpu"], arm] = below, min(ratios), median(ratios), median(more)
    return found


def main():
    record = json.loads(gzip.decompress(RECORD.read_bytes()))
    a, b = record["scan"]
    require([a["cpu"], b["cpu"]] == [11, 14], "scan of other CPUs")
    require(a["patch_sha256"] == b["patch_sha256"], "scans of two builds")
    require(
        [c[:4] for c in a["cells"]] == [c[:4] for c in b["cells"]], "scans of two lists"
    )
    (c0, columns), (p0, least) = limits(a["cells"] + b["cells"])
    print(
        f"scan of {len(a['cells'])} cells on each CPU: C0 {c0}, P0 {p0}, "
        f"limits {columns} columns and {least} pairs for each row"
    )
    require(compiled() == [columns, least], "the patch has other limits")
    for number, both in enumerate(record["checks"], 1):
        for check in both:
            require(check["limits"] == [columns, least], "a check of other limits")
            fail, unclear = failures(check["cells"])
            print(
                f"check {number}, CPU {check['cpu']}: {len(check['cells'])} cells, "
                f"{len(fail)} fail, {len(unclear)} unclear"
            )
            for c in sorted(fail, key=lambda c: value(c)[2]):
                seconds, _, ratio = value(c)
                more = (1 / ratio - 1) * seconds * 1e9
                shape = "x".join(map(str, c[2]))
                print(
                    f"  {ratio:.3f}, {more:.0f} ns more, {c[0]} {c[1]} {shape}x{c[3]}"
                )
    for (named, call, arm), (low, high) in more_work(record).items():
        print(
            f"small {call}, metric {'' if named else 'not '}in the patch: "
            f"{low} to {high} more instructions than {arm}"
        )
    for base in ("again", "wheel"):
        for (cpu, arm), (below, low, ratio, more) in tiny(record, base).items():
            print(
                f"tiny calls, CPU {cpu}, {arm} against {base}: {below} cells below {LEAST}, "
                f"lowest {low:.3f}, median {ratio:.3f}, {more:.1f} ns more"
            )
    differ = sum(c["differ"] for c in record["random_calls"])
    faults = sum(b["faults"] for b in record["borders"])
    print(
        f"{len(record['random_calls'])} comparisons of random calls, {differ} differ. "
        f"Borders: {faults} faults. {len(record['planted'])} planted errors, all found"
    )
    require(not differ and not faults, "results differ")
    require(all(by for _, by in record["planted"]), "a planted error was missed")


if __name__ == "__main__":
    main()
