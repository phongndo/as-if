"""Time a fixed pair protocol or replay the returned clock and dispatch records.

All phases produce receipts. The study owns the work, identity of the
measured code, destination poisoning or fresh allocation, and comparison
with a reference. Only the measurement loop invokes the study's timer.
"""

import csv
import gzip
import random
import statistics

import resample
from record import HEADER, require

GOAL = 500_000
WARM_LIMIT = 120


def flat(warm):
    """For each arm, two adjacent three-batch medians agree within 5%."""
    if len(warm) < 6:
        return False
    for times in zip(*warm[-6:], strict=True):
        a, b = statistics.median(times[:3]), statistics.median(times[3:])
        if 20 * abs(a - b) > min(a, b):
            return False
    return True


def warmup(session, checked):
    history = []
    for _ in range(WARM_LIMIT):
        session.monitor()
        session.check_pin()
        history.append(checked())
        if flat(history):
            return
    raise ValueError("unstable warmup")


def measure(session, cell, units, source, output, checked, result_hash, verify):
    """Run all batches, checking the full measured result on each block."""
    key = cell.key
    runs = session.metadata["runs"]
    require(key not in runs, f"duplicate configuration {key}")
    arms = cell.baseline, cell.candidate

    def pair(phase):
        return tuple(checked(n, reps, phase) for n in arms)

    reps = 1
    pair("preflight")
    while (fastest := min(pair("calibration"))) < GOAL:
        require(reps <= 1 << 30, f"{key} unbounded calibration")
        reps *= min(64, max(2, int(GOAL * 1.2 / fastest)))
    pair("warmup")
    warmup(session, lambda: pair("settling"))

    rng = random.Random(f"{cell.seed}:{key}")
    rows = []
    for block in range(30):
        session.monitor()
        session.check_pin()
        order = [0, 1]
        rng.shuffle(order)
        ns, hashes = [0, 0], ["", ""]
        for side in order:
            ns[side] = checked(arms[side], reps, f"block {block}")
            hashes[side] = result_hash()
            require(hashes[side] == output, f"{key} changed during block {block}")
        row = (str(block), *ns, *hashes, arms[order[0]], reps)
        rows.append(dict(zip(HEADER, row, strict=True)))
    verify()
    with gzip.open(session.out / f"{key}.csv.gz", "wt", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=HEADER)
        writer.writeheader()
        writer.writerows(rows)
    stats = resample.summarize(rows, draws=10000)
    for role in ("baseline", "candidate"):
        median = statistics.median(int(r[f"{role}_ns"]) for r in rows)
        stats[f"{role}_ns_per_unit"] = median / reps / units
    runs[key] = dict(
        stats,
        input_sha256=source,
        output_sha256=output,
        units=units,
        repetitions=reps,
        seed=cell.seed,
    )
    session.save()


def replay(cell, receipts, reps, rows, verify):
    """Reconstruct all phases in order, including the first stable warmup."""
    require(isinstance(receipts, list), "missing batch log")
    a, b = cell.baseline, cell.candidate
    i = total = 0

    def take(name, count, phase, expected=None):
        nonlocal i, total
        require(i < len(receipts), f"missing {name} batch")
        batch = receipts[i]
        require(isinstance(batch, dict) and "elapsed_ns" in batch, "batch clock")
        r = batch.copy()
        require(
            type(r.get("ordinal")) is int
            and r.pop("ordinal") == i
            and r.pop("phase", None) == phase,
            "batch phase or ordinal",
        )
        ns = r["elapsed_ns"] if expected is None else expected
        require(type(ns) is int and ns > 0, "batch duration")
        verify(r, name, count, ns)
        total += ns
        i += 1
        return ns

    def pair(count, phase):
        return take(a, count, phase), take(b, count, phase)

    pair(1, "preflight")
    count = 1
    while (fastest := min(pair(count, "calibration"))) < GOAL:
        require(count <= 1 << 30, "unbounded calibration")
        count *= min(64, max(2, int(GOAL * 1.2 / fastest)))
    require(count == reps, "calibration disagrees with repetition count")
    pair(count, "warmup")
    warm = []
    while not flat(warm):
        require(len(warm) < WARM_LIMIT, "warmup never stabilized")
        warm.append(pair(count, "settling"))
    for r in rows:
        order = (a, b) if r["first"] == a else (b, a)
        for name in order:
            take(
                name,
                count,
                f"block {r['block']}",
                int(r["baseline_ns" if name == a else "candidate_ns"]),
            )
    require(i == len(receipts), "extra batches")
    return i, len(warm), total
