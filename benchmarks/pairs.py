"""Summarize paired timing blocks for a single workload and build layout."""

import csv
import gzip
import json
import math
import random
import statistics
import sys


def summarize(rows, *, draws=10000):
    ratios = {}
    for row in rows:
        block = row["block"]
        if not block or block in ratios:
            raise ValueError(f"missing or duplicate block: {block!r}")
        if not row["baseline_hash"] or row["baseline_hash"] != row["candidate_hash"]:
            raise ValueError(f"output hash mismatch in block {block}")
        before, after = float(row["baseline_ns"]), float(row["candidate_ns"])
        if not all(math.isfinite(t) and t > 0 for t in (before, after)):
            raise ValueError(f"invalid timing in block {block}")
        ratios[block] = before / after
    if len(ratios) < 2:
        raise ValueError("need at least two independent paired blocks")
    return bootstrap(list(ratios.values()), draws=draws)


def bootstrap(sample, *, draws=10000):
    """Paired baseline/candidate ratios after workload-specific validation."""
    if len(sample) < 2 or not all(math.isfinite(x) and x > 0 for x in sample):
        raise ValueError("invalid ratio sample")
    rng = random.Random(257)
    medians = sorted(
        statistics.median(rng.choices(sample, k=len(sample))) for _ in range(draws)
    )
    return {
        "blocks": len(sample),
        "median_speedup": statistics.median(sample),
        "bootstrap_95": [medians[draws // 40], medians[draws - 1 - draws // 40]],
    }


if __name__ == "__main__":
    opener = gzip.open if sys.argv[1].endswith(".gz") else open
    with opener(sys.argv[1], "rt", newline="", encoding="utf-8") as source:
        print(json.dumps(summarize(csv.DictReader(source)), indent=2))
