"""Prespecified decisions on the complete BF16 matrix. No archive I/O."""

from collections import Counter
from itertools import product

import batch_stats
import row_plan as plan
from row_dispatch import MASKED, ROW
from row_inputs import CASES, SEEDS

MATCH = tuple(product(plan.CPUS, plan.LAYOUTS, SEEDS))
CONTRASTS = (("first", "last"), ("group", "spread"))
MEASURES = ("ratio", "first_ten", "last_ten", "baseline_first", "candidate_first")


def analyze(data):
    keys = [(case, *pair) for case, pair in product(CASES, plan.PAIRS)]
    return batch_stats.analyze(data, keys, MATCH)


def contrasts(data):
    """Within a fixed CPU, layout and seed, contrast two separate workloads."""
    row = {
        (r.case, r.cpu, r.layout, r.seed): r
        for r in data
        if (r.baseline, r.candidate) == (ROW, MASKED)
    }
    for a, b in CONTRASTS:
        for field in MEASURES:
            diffs = [
                getattr(row[a, *match], field) - getattr(row[b, *match], field)
                for match in MATCH
            ]
            yield a, b, field, diffs


def field_wins(analysis):
    return [
        case
        for case in CASES
        if all(
            r.decision == "advantage"
            for r in analysis
            if r.case == case and r.candidate == MASKED
        )
    ]


def display(data, analysis):
    print(
        "Measured durations",
        f"baseline below goal={sum(r.baseline_below_goal for r in analysis)}",
        f"candidate below goal={sum(r.candidate_below_goal for r in analysis)}",
        f"short cells={sum(r.short_cells for r in analysis)}",
        f"drifting cells={sum(r.drifting_cells for r in analysis)}",
    )
    for name in (MASKED, ROW):
        decisions = Counter(r.decision for r in analysis if r.candidate == name)
        print(
            f"{name} comparisons",
            *(f"{k}={decisions[k]}" for k in ("advantage", "loss", "inconclusive")),
        )
    print(
        "Masked ahead of every comparator on",
        ", ".join(field_wins(analysis)) or "no workload",
    )
    for a, b, field, diffs in contrasts(data):
        positive = sum(d > 0 for d in diffs)
        print(
            f"Original/masked {a} minus {b} on {field} "
            f"positive={positive}/{len(diffs)} range=[{min(diffs):.6f}, {max(diffs):.6f}]"
        )
