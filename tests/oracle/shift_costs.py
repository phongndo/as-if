"""Exact mean versus worst cost for one merged shift verdict per word.

The policy is fixed. Each active site independently waives its check with
probability 1/2. Distinct policies with identical replies share a leaf but
each contributes its full path length to the total. The mean is that total
divided by the number of policies. The input distribution of the native
sweep has no bearing on this prior.

Keep all distinct conjunctions from the full archive, including the empty
one. The only questions discarded at a node are constant there. Splicing
out such a question preserves every distinction and shortens every path
through it. No factorization or fixed order of tests is assumed.
"""

from collections import Counter
from collections.abc import Mapping
from functools import cache
from itertools import product
from typing import NamedTuple

import shift_decisions as decision
import shift_record
import shift_tests
from scalar_words import ENTRY, require

BUDGETS = (10, 11, 12, 13, None)


class Plan(NamedTuple):
    total: int
    depth: int
    ask: dict[str, str]


def problem(full):
    """Bit i of a reply is the pass bit of the ith representative word."""
    require(
        sum(p.count for p in full.batches.values()) == 1 << 32,
        "expected the full input domain",
    )
    merged = dict(shift_tests.positions(full))["conjunction"]
    representatives = {}
    for word, (mask,) in sorted(merged.items()):
        representatives.setdefault(mask, word)
    active = shift_tests.g.union(representatives)
    counts = Counter(
        decision.answers(representatives, waived) for waived in decision.subsets(active)
    )
    return tuple(representatives.values()), counts


def frontier(
    words: tuple[int, ...], counts: Mapping[int, int]
) -> tuple[int, list[Plan]]:
    """Return the number of reachable nonempty subsets and all efficient plans.

    Each set bit indexes one *distinct* row. A set has a mass equal to
    its policy count. At a split the total is the sum of both child totals
    plus this mass, and the depth is one plus the larger child depth.
    Both operations are monotone, so a dominated child cannot improve
    any parent. Keep the best cost for each depth, then remove ties or
    losses against shallower trees. The last point has unrestricted cost.
    """
    require(
        counts
        and len(set(words)) == len(words)
        and all(type(w) is int and 0 <= w < 1 << 32 for w in words),
        "invalid question table",
    )
    require(
        all(
            type(row) is type(n) is int and 0 <= row < 1 << len(words) and n > 0
            for row, n in counts.items()
        ),
        "invalid answer row or multiplicity",
    )
    weights = tuple(counts.values())
    columns = [
        sum(1 << i for i, row in enumerate(counts) if row & (1 << j))
        for j in range(len(words))
    ]

    @cache
    def best(state: int) -> tuple[int, list[tuple[int, int, int]]]:
        if state.bit_count() == 1:
            return weights[state.bit_length() - 1], [(0, 0, -1)]
        choices = {}
        mass = 0
        for j, column in enumerate(columns):
            yes = state & column
            if not yes or yes == state:
                continue
            left, failures = best(state ^ yes)
            right, passes = best(yes)
            mass = left + right
            for a, da, _ in failures:
                for b, db, _ in passes:
                    depth = 1 + max(da, db)
                    cost = mass + a + b
                    if depth not in choices or cost < choices[depth][0]:
                        choices[depth] = cost, depth, j
        efficient = []
        for depth in sorted(choices):
            point = choices[depth]
            if not efficient or point[0] < efficient[-1][0]:
                efficient.append(point)
        return mass, efficient

    def tree(state, budget, prefix, ask):
        if state.bit_count() == 1:
            return
        # With the split fixed, both children get the entire remaining budget.
        _, _, j = next(p for p in reversed(best(state)[1]) if p[1] <= budget)
        ask[prefix] = f"{words[j]:08x}"
        yes = state & columns[j]
        tree(state ^ yes, budget - 1, prefix + "0", ask)
        tree(yes, budget - 1, prefix + "1", ask)

    root = (1 << len(counts)) - 1
    mass, points = best(root)
    require(mass == sum(weights), "lost policy mass")
    result = []
    for cost, depth, _ in points:
        ask = {}
        tree(root, depth, "", ask)
        result.append(Plan(cost, depth, ask))
    subsets = best.cache_info().currsize
    best.cache_clear()
    return subsets, result


def literal(full, words, counts):
    """Answer from the per-entry replay witnesses for each signed subset."""
    calls = {}
    first = {}
    active = 0
    for part in full.batches.values():
        calls[part.first] = tuple(
            t.negative | t.overflow
            for entry in range(len(ENTRY))
            if (t := full.witnesses[entry, part.first]) is not None
        )
        mask = 0
        for hazard in calls[part.first]:
            mask |= hazard
        first[mask] = min(first.get(mask, part.first), part.first)
        active |= mask
    require(tuple(sorted(first.values())) == words, "missing or wrong query word")
    bits = [1 << i for i in range(active.bit_length()) if active & (1 << i)]
    replies = []
    for selection in product((0, 1), repeat=len(bits)):
        signed = sum(b for b, use in zip(bits, selection, strict=True) if use)
        replies.append(
            "".join(
                "0" if any(signed & m for m in calls[word]) else "1" for word in words
            )
        )
    require(
        Counter(int(reply[::-1], 2) for reply in replies) == counts,
        "wrong policy frequencies",
    )
    return replies


def verify(plan: Plan, words, replies, budget: int | None):
    """Trace every assignment. Verify realizability independently of the DP."""
    index = {f"{word:08x}": i for i, word in enumerate(words)}
    require(all(w in index for w in plan.ask.values()), "unwitnessed query word")
    queries = {path: index[w] for path, w in plan.ask.items()}
    leaves = {}
    total = 0
    for reply in replies:
        path = ""
        while path in queries:
            path += reply[queries[path]]
        require(leaves.setdefault(path, reply) == reply, "ambiguous leaf")
        total += len(path)
    # Equality holds only when every node is reached on both branches.
    require(len(leaves) == len(queries) + 1, "unused or redundant question")
    depth = max(map(len, leaves))
    require(budget is None or depth <= budget, "exceeded depth limit")
    require((total, depth) == (plan.total, plan.depth), "wrong total or depth")


def study(full=None):
    if full is None:
        full = shift_record.read(shift_record.RECORD)[2]
    words, counts = problem(full)
    replies = literal(full, words, counts)
    subsets, points = frontier(words, counts)
    for plan in points:
        verify(plan, words, replies, plan.depth)
    return len(words), len(replies), len(counts), subsets, points


def choose(points, budget):
    return next(
        (p for p in reversed(points) if budget is None or p.depth <= budget), None
    )


def plans(full=None) -> dict[int | None, dict[str, str]]:
    """Return feasible trees keyed by budget. None denotes no depth cap.

    Keys within a tree are answer prefixes starting at "". A failure appends
    "0", a pass "1". Values are eight-digit raw input words in hexadecimal.
    A prefix absent from the dictionary ends the run.
    """
    *_, points = study(full)
    return {
        cap: plan.ask.copy()
        for cap in BUDGETS
        if (plan := choose(points, cap)) is not None
    }


def main():
    masks, policies, rows, subsets, points = study()
    scores = []
    for cap in BUDGETS:
        plan = choose(points, cap)
        name = "free" if cap is None else f"d{cap}"
        scores.append(f"{name}={plan.total if plan else 'impossible'}")
    print(
        f"Shift costs masks={masks} policies={policies} replies={rows} "
        f"subsets={subsets} {' '.join(scores)}"
    )


if __name__ == "__main__":
    main()
