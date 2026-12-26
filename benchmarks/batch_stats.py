"""Duration checks for a complete series of paired measurements.

Compare raw batch durations with the calibration goal before dividing by
repetitions. Equal ratios can hide drift in both arms.
"""

from statistics import median
from typing import NamedTuple

import paired_batches
from record import require


class Duration(NamedTuple):
    below_goal: int
    first_ns_per_call: float
    last_ns_per_call: float
    short: bool
    drift: bool


def duration(rows, column, repetitions, goal):
    """Use only the 30 measured blocks, in acquisition order."""
    ns = [int(r[column]) for r in rows]
    if len(ns) != 30 or min(ns) <= 0 or repetitions <= 0 or goal <= 0:
        raise ValueError("expected 30 positive batches, repetitions and goal")
    early, late = median(ns[:10]), median(ns[-10:])
    return Duration(
        sum(t < goal for t in ns),
        early / repetitions,
        late / repetitions,
        2 * median(ns) < goal,
        100 * max(early, late) > 115 * min(early, late),
    )


class Result(NamedTuple):
    cpu: int
    part: int
    case: str
    layout: str
    seed: int
    baseline: str
    candidate: str
    n: int
    repetitions: int
    batches: int
    warmup_pairs: int
    baseline_ns_per_call: float
    candidate_ns_per_call: float
    baseline_ns_per_unit: float
    candidate_ns_per_unit: float
    ratio: float
    low: float
    high: float
    losses: int
    ties: int
    first_ten: float
    last_ten: float
    candidate_first_count: int
    candidate_first: float
    baseline_first: float
    baseline_below_goal: int
    baseline_first_ns_per_call: float
    baseline_last_ns_per_call: float
    baseline_short: bool
    baseline_drift: bool
    candidate_below_goal: int
    candidate_first_ns_per_call: float
    candidate_last_ns_per_call: float
    candidate_short: bool
    candidate_drift: bool


def result(cpu, part, c, n, reps, count, warm, rows, stats, losses, ties):
    """Per-call and per-unit costs with call-order and time diagnostics."""
    ratios = [int(r["baseline_ns"]) / int(r["candidate_ns"]) for r in rows]
    per_order = {c.baseline: [], c.candidate: []}
    for r, ratio in zip(rows, ratios, strict=True):
        per_order[r["first"]].append(ratio)
    require(all(per_order.values()), "missing call order")
    row_ns = [
        median(int(r[col]) for r in rows) / reps
        for col in ("baseline_ns", "candidate_ns")
    ]
    return Result(
        cpu,
        part,
        c.case,
        c.layout,
        c.seed,
        c.baseline,
        c.candidate,
        n,
        reps,
        count,
        warm,
        row_ns[0],
        row_ns[1],
        stats["baseline_ns_per_unit"],
        stats["candidate_ns_per_unit"],
        stats["median_speedup"],
        stats["bootstrap_95"][0],
        stats["bootstrap_95"][1],
        losses,
        ties,
        median(ratios[:10]),
        median(ratios[-10:]),
        len(per_order[c.candidate]),
        median(per_order[c.candidate]),
        median(per_order[c.baseline]),
        *durations(rows, reps),
    )


class Comparison(NamedTuple):
    case: str
    baseline: str
    candidate: str
    decision: str
    cells: int
    median_min: float
    median_max: float
    interval_low: float
    interval_high: float
    losses: int
    ties: int
    first_ten_min: float
    first_ten_max: float
    last_ten_min: float
    last_ten_max: float
    baseline_first_min: float
    baseline_first_max: float
    candidate_first_min: float
    candidate_first_max: float
    baseline_ns_per_call_min: float
    baseline_ns_per_call_max: float
    candidate_ns_per_call_min: float
    candidate_ns_per_call_max: float
    baseline_below_goal: int
    candidate_below_goal: int
    short_cells: int
    drifting_cells: int


def durations(rows, reps):
    return (
        *duration(rows, "baseline_ns", reps, paired_batches.GOAL),
        *duration(rows, "candidate_ns", reps, paired_batches.GOAL),
    )


def bounds(rows, field):
    values = [getattr(r, field) for r in rows]
    return min(values), max(values)


def comparison(case, baseline, candidate, rows):
    low = min(r.low for r in rows)
    high = max(r.high for r in rows)
    short = sum(r.baseline_short or r.candidate_short for r in rows)
    drift = sum(r.baseline_drift or r.candidate_drift for r in rows)
    if short or drift:
        decision = "inconclusive"
    elif low > 1:
        decision = "advantage"
    elif high < 1:
        decision = "loss"
    else:
        decision = "inconclusive"
    return Comparison(
        case,
        baseline,
        candidate,
        decision,
        len(rows),
        *bounds(rows, "ratio"),
        low,
        high,
        sum(r.losses for r in rows),
        sum(r.ties for r in rows),
        *bounds(rows, "first_ten"),
        *bounds(rows, "last_ten"),
        *bounds(rows, "baseline_first"),
        *bounds(rows, "candidate_first"),
        *bounds(rows, "baseline_ns_per_call"),
        *bounds(rows, "candidate_ns_per_call"),
        sum(r.baseline_below_goal for r in rows),
        sum(r.candidate_below_goal for r in rows),
        short,
        drift,
    )


def analyze(data, keys, matches):
    """Build the full product here independently of the part schedule."""
    matrix = {}
    for r in data:
        group = matrix.setdefault((r.case, r.baseline, r.candidate), {})
        match = (r.cpu, r.layout, r.seed)
        require(match not in group, "duplicate cell")
        group[match] = r
    require(matrix.keys() == set(keys), "comparisons")
    result = []
    for key in keys:
        group = matrix[key]
        require(group.keys() == set(matches), "incomplete comparison")
        result.append(comparison(*key, list(group.values())))
    return result
