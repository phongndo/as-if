"""Predict mean costs by identifying sites that always occur together.

A question is an AND of waivers. Replace all columns with identical
incidence by one coordinate equal to their AND. The weight of a logical
configuration depends on how many raw policies it represents. The scan
uses only previously returned answers, never those multiplicities.
"""

from collections import Counter, defaultdict
from math import prod

import shift_decisions as decision
import shift_record
import shift_tests
from scalar_words import require

from tests.observations import accessible, guards


def blocks(masks):
    """Group only columns with identical signatures across *all* questions."""
    parts = defaultdict(int)
    for bit in guards.bits(guards.union(masks)):
        column = tuple(i for i, m in enumerate(masks) if m & bit)
        parts[column] |= bit
    return tuple(sorted(parts.values()))


def project(parts, waived):
    # Retain the least numbered site in each block as its name.
    return sum(part & -part for part in parts if waived & part == part)


def count(masks, parts):
    require(
        all(
            part and part & guards.union(parts[:i]) == 0 for i, part in enumerate(parts)
        )
        and guards.union(parts) == guards.union(masks),
        "not a partition of the observed sites",
    )
    require(
        all(m & part in (0, part) for m in masks for part in parts),
        "a question separates sites assigned to one block",
    )
    reduced = tuple(project(parts, m) for m in masks)
    require(len(set(reduced)) == len(masks), "lost questions in projection")
    require(
        all(p.bit_count() <= 1 for p in guards.private(reduced).values()),
        "two private sites survive in a mask",
    )
    active = guards.union(masks)
    retained = guards.union(reduced)
    # Each row is one class. Compute fixed coordinates from all members
    # directly, independently of the order in which a scan queries them.
    rows = defaultdict(list)
    population = Counter()
    for raw in decision.subsets(active):
        x = project(parts, raw)
        reply = tuple(raw & q == q for q in masks)
        require(reply == tuple(x & q == q for q in reduced), "a verdict changed")
        rows[reply].append((raw, x))
        population[x] += 1
    for x in decision.subsets(retained):
        weight = prod((1 << p.bit_count()) - 1 for p in parts if not x & p)
        require(population[x] == weight, "logical population")
    histogram = Counter()
    raw_total = 0
    for reply, points in rows.items():
        yes, no = active, active
        all_on, all_off = retained, retained
        for raw, x in points:
            yes &= raw
            no &= ~raw
            all_on &= x
            all_off &= ~x
        require(
            accessible.scan(reduced, reply) == (all_on, all_off),
            "unrecovered coordinate",
        )
        histogram[(all_on | all_off).bit_count()] += len(points)
        raw_total += len(points) * (yes | no).bit_count()
    require(len(rows) == guards.messages(masks), "bad reply classes")
    return raw_total, histogram


def sensitivity(masks):
    """Count changed answers on individual flips, in both directions."""
    active = guards.union(masks)
    replies = {s: decision.answers(masks, s) for s in decision.subsets(active)}
    flips = sum(
        answer != replies[s ^ bit]
        for s, answer in replies.items()
        for bit in guards.bits(active)
    )
    require(
        flips == 2 * sum(guards.support(masks, s).bit_count() for s in replies),
        "downward edges disagree with the passing union",
    )
    return flips


def price(histogram, depth):
    """The integer lower bound including the surcharge on long paths."""

    def cost(k):
        r = max(0, k - depth)
        return k + 2 * ((1 << r) - 1) - r

    return sum(cost(k) * n for k, n in histogram.items())


def study(full):
    positions = dict(shift_tests.positions(full))
    for mode in ("call", "conjunction"):
        masks = tuple(sorted({q for (q,) in positions[mode].values()}))
        parts = blocks(masks)
        merged = [shift_tests.indices(p) for p in parts if p.bit_count() > 1]
        raw, histogram = count(masks, parts)
        total = sum(k * n for k, n in histogram.items())
        flips = sensitivity(masks)
        require(flips == total, "cost exceeds the sensitivity bound")
        if mode == "call":
            require(not merged and histogram == {14: 16384, 15: 16384}, mode)
        else:
            require(
                merged == [[85, 101], [160, 171]]
                and raw == 202752
                and total == 227328
                and [price(histogram, d) for d in (11, 12)] == [230400, 227840],
                mode,
            )
        print(
            f"Shift layers {mode} sites={guards.union(masks).bit_count()} "
            f"blocks={len(parts)} policies={sum(histogram.values())} "
            f"fixed={raw} flips={flips} scan={total} depth={max(histogram)}"
        )


if __name__ == "__main__":
    study(shift_record.read(shift_record.RECORD)[2])
