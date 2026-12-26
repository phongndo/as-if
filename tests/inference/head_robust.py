"""Check winner-only search with unobserved, answer-independent probe prices.

A tree sees score replies only. First enumerate sound trees as sets of probes
at each score vector. Then charge the same trees under every price vector and
find the least expensive tree against a joint score and price adversary.
The adversary is fixed before the tree is drawn.

With high leader price H, total high middle price W and survey risk M/W,
the proposed budget is b*H*M <= M*f(low_k) + H*W*f(high_k). Here low_k
and high_k refer to the low and high *score witnesses*. Their certificate
prices need not be ordered. The check keeps all denominators cleared.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, product
from math import lcm
from typing import NamedTuple

from head_weighted import Box, completions
from head_weighted_support import three, two


def blind_trees(rows):
    """Bit i*n+j means the tree asks for label j on score vector i."""
    winners = tuple(row.index(max(row)) for row in rows)
    n = len(rows[0])

    @cache
    def visit(ids):
        if len({winners[i] for i in ids}) == 1:
            return (0,)
        choices = set()
        for j in range(n):
            groups = {}
            for i in ids:
                groups.setdefault(rows[i][j], []).append(i)
            # A repeated or known answer can be skipped at nonnegative prices.
            if len(groups) == 1:
                continue
            probe = sum(1 << (i * n + j) for i in ids)
            # Distinct children have disjoint score vectors and never ask j.
            for children in product(*(visit(tuple(g)) for g in groups.values())):
                choices.add(probe + sum(children))
        # Prune only by set inclusion on every input, before assigning prices.
        result = []
        for mask in sorted(choices, key=int.bit_count):
            if not any((x & mask) == x for x in result):
                result.append(mask)
        return result

    root = visit(tuple(range(len(rows))))
    visit.cache_clear()
    return tuple(
        tuple((path >> (n * i)) & ((1 << n) - 1) for i in range(len(rows)))
        for path in root
    )


class Loss(NamedTuple):
    k: int
    leader: int
    rotations: tuple[int, ...]
    trees: tuple[int, ...]


def costs(box, trees, prices):
    bills = [0]
    for price in prices:
        bills += [x + price for x in bills]
    for i, (valid, (leader, *surveys)) in enumerate(box.plans):
        # These certificates were found by testing every subset for a
        # pair of indistinguishable score vectors with different winners.
        k = min(bills[mask] for mask in valid)
        losses = tuple(bills[tree[i]] - k for tree in trees)
        if min(losses) != 0:
            raise ValueError(f"certificate and tree minima disagree at {prices, i}")
        yield Loss(k, bills[leader] - k, tuple(bills[j] - k for j in surveys), losses)


def table(scores):
    box = Box(scores)
    trees = blind_trees(box.rows)
    for i, (valid, _) in enumerate(box.plans):
        if any(t[i] not in valid for t in trees):
            raise ValueError(f"uncertified decision at {scores, box.rows[i]}")
    data = {
        v: tuple(costs(box, trees, v)) for v in product(range(3), repeat=len(scores))
    }
    return box, data


def dual(cases, target):
    """One common tree must serve all (mass, score-price loss) pairs."""
    totals = [0] * len(cases[0][1].trees)
    for mass, row in cases:
        for i, loss in enumerate(row.trees):
            totals[i] += mass * loss
    if min(totals) != target:
        raise ValueError(f"wrong price-blind tree minimum {min(totals)} vs {target}")


def fixed(rows, tickets):
    """Best additive and relative excess with a prescribed list of draw masses.

    Assign every ticket to any one tree, permitting repeats. None means that
    every assignment spends money on some zero-price certificate.
    """
    rules = set(rows)
    choices = len(next(iter(rules))[1])
    scale = lcm(*(k for k, _ in rules if k))
    mass = sum(tickets)
    additive = relative = None
    for policy in product(range(choices), repeat=len(tickets)):
        absolute = ratio = 0
        free = True
        for k, losses in rules:
            loss = sum(t * losses[i] for t, i in zip(tickets, policy, strict=True))
            absolute = max(absolute, loss)
            if k:
                ratio = max(ratio, loss * (scale // k))
            elif loss:
                free = False
        if additive is None or absolute < additive:
            additive = absolute
        if free and (relative is None or ratio < relative):
            relative = ratio
    if additive is None:
        raise ValueError("no policy")
    return Fraction(additive, mass), (
        None if relative is None else Fraction(relative, scale * mass)
    )


def check_tickets(full, vertices, prices, high, cheap, low_k, high_k, totals):
    # One leader-first tree and one survey for every rival order. The
    # latter can exceed a certificate by W-C or a cost through a target.
    orders = tuple(completions(prices))
    miss = max(0, sum(prices) - cheap)
    reduced = [
        (low_k, (high,) + (0,) * len(orders)),
        (high_k, (0,) + (miss,) * len(orders)),
        *((high_k, (0, *prefix)) for prefix in zip(*orders, strict=True)),
    ]
    for tickets in ((1,), (1, 1), (3, 1), (4, 1), (6, 1, 1)):
        expected = fixed(reduced, tickets)
        for samples in (full, vertices):
            actual = fixed(((r.k, r.trees) for r in samples), tickets)
            if actual != expected:
                raise ValueError(
                    f"lost fixed masses {tickets, prices, expected, actual}"
                )
        totals["tickets"] += 1


def check(box, data, intervals, tickets, totals):
    lo, hi = zip(*intervals, strict=True)
    h = box.h
    cheap, high = lo[h], hi[h]
    p = sum(lo[j] for j in box.above)
    q = box.middle
    prices = tuple(hi[j] for j in q)
    w = sum(prices)
    low_k = p + sum(lo[j] for j in q)
    high_k = p + cheap
    a = data[tuple(hi[i] if i == h else v for i, v in enumerate(lo))]
    b = data[tuple(hi[i] if i in q else v for i, v in enumerate(lo))]
    all_prices = product(*(range(l, u + 1) for l, u in intervals))
    full = [row for price in all_prices for row in data[price]]
    totals["boxes"] += 1
    totals["cases"] += len(full)
    if tickets:
        check_tickets(full, a + b, prices, high, cheap, low_k, high_k, totals)

    if not high or not w:
        if any((r.leader if not high else r.rotations[0]) for r in full):
            raise ValueError("missed exactness with free leader or free rivals")
        dual([(1, r) for r in full], 0)
        totals["free"] += 1
        return

    hit = (w * w + sum(x * x for x in prices)) // 2
    miss = w * (w - cheap)
    m = max(hit, miss)
    # The leader and rotation masses before applying the allowance are
    # m and high*prices[j]. Multiply the two groups by f(low_k), f(high_k).
    # Each nonzero charge then gains at most f(k) for any increasing f.
    for row in full:
        x = m * row.leader
        y = high * sum(v * d for v, d in zip(prices, row.rotations, strict=True))
        if x + y > high * m or (x and row.k < low_k) or (y and row.k < high_k):
            raise ValueError(f"missed robust allowance at {intervals, row}")

    # At the two extremal prices, mix the floor input with high witnesses.
    # When a hit and a miss yield the same lower bound, check both.
    if a[0].k != low_k:
        raise ValueError("wrong floor certificate")
    if hit == m:
        raised = [(high * v, b[i]) for v, i in zip(prices, box.together, strict=True)]
        if any(row.k != high_k for _, row in raised):
            raise ValueError("wrong strong-rival certificate")
        dual([(m, a[0]), *raised], high * m)
        totals["hit"] += 1
    if miss == m:
        if b[box.alone].k != high_k:
            raise ValueError("wrong all-weak certificate")
        dual([(m, a[0]), (high * w, b[box.alone])], high * m)
        totals["miss"] += 1


def fixtures():
    spans = tuple(combinations_with_replacement(range(3), 2))
    for n in range(1, 4):
        yield from product(spans, repeat=n)
    yield ((0, 1),) * 4
    # Row 1 leads at the floors. Row 0 wins the lower tie, row 2 loses
    # the upper tie and row 3 can outrank the leader's ceiling.
    yield ((0, 1), (1, 2), (0, 2), (0, 3))


def exhaust():
    totals = Counter()
    for scores in fixtures():
        n = len(scores)
        box, data = table(scores)
        for prices in product(combinations_with_replacement(range(3), 2), repeat=n):
            tickets = (n in (2, 3) and scores == ((0, 1),) * n) or (
                n == 4 and prices == ((1, 2),) * n
            )
            check(box, data, prices, tickets, totals)
    return totals


def feedback(box, data):
    """Control in a different model where a probe discloses its own price."""

    def bill(mask, prices):
        return sum(price for i, price in enumerate(prices) if mask & (1 << i))

    blind = visible = Fraction(0)
    for prices in product((1, 2), repeat=3):
        for i, (valid, (leader, *orders)) in enumerate(box.plans):
            row = data[prices][i]
            # Start with masses 5,1,1. If the first rival was weak and
            # expensive, switch to leader search, reusing that observation.
            total = 5 * row.leader + sum(row.rotations)
            blind = max(blind, Fraction(total, 7 * row.k))
            for j, order in enumerate(orders, 1):
                if prices[j] == 2 and box.rows[i][j] == 0:
                    switched = leader | (1 << j)
                    if switched not in valid:
                        raise ValueError("uncertified feedback path")
                    total += bill(switched, prices) - bill(order, prices)
            visible = max(visible, Fraction(total, 7 * row.k))
    if (blind, visible) != (Fraction(6, 7), Fraction(5, 7)):
        raise ValueError("lost strict benefit from revealing one price")

    # Allow feedback after *every* probe in the lower bound. Branches with
    # no adversarial mass still constrain stopping via the full certificates.
    def minimum(cases, seen):
        if seen in box.plans[cases[0][1]][0]:
            return 0
        options = []
        for j in range(3):
            if seen & (1 << j):
                continue
            groups = {}
            cost = 0
            for mass, i, prices in cases:
                reply = box.rows[i][j], prices[j]
                groups.setdefault(reply, []).append((mass, i, prices))
                cost += mass * prices[j]
            options.append(
                cost + sum(minimum(group, seen | (1 << j)) for group in groups.values())
            )
        return min(options)

    left, right = box.together
    cases = [(5, 0, (2, 1, 1)), (2, left, (1, 2, 1)), (2, right, (1, 1, 2))]
    baseline = sum(mass * data[p][i].k for mass, i, p in cases)
    if baseline != 14 or minimum(cases, 0) != 24:
        raise ValueError("feedback adversary missed the 12/7 boundary")


def controls():
    _, pair = table(((0, 1),) * 2)
    uniform = pair[1, 1] + pair[2, 2]
    all_four = uniform + pair[1, 2] + pair[2, 1]

    def losses(rows):
        return [(r.k, r.trees) for r in rows]

    # A fair draw has ratio 3/2 at both uniform prices. Choosing a fresh
    # policy after learning the prices can maintain that bound. One blind
    # policy needs ratio 2 when the two opposite prices are included.
    fair = (1, 1)
    informed = max(fixed(losses(pair[v]), fair)[1] for v in product((1, 2), repeat=2))
    if (
        fixed(losses(uniform), fair)[1] != Fraction(1, 2)
        or informed != Fraction(1, 2)
        or fixed(losses(all_four), fair)[1] != 1
    ):
        raise ValueError(
            "uniform prices or price disclosure no longer change the ratio"
        )

    # With prices in [0,1], every tree spends on some zero-cost certificate.
    free = pair[0, 1] + pair[1, 0]
    if any(
        max(column) == 0
        for column in zip(*(r.trees for r in free if not r.k), strict=True)
    ):
        raise ValueError("missed incompatible free decisions")
    if fixed(losses(free), fair)[1] is not None:
        raise ValueError("divided away a zero-cost certificate")

    # Keep the total leader probability 3/4 but split the other ticket.
    # Optimize over arbitrary two- and three-tree masses independently.
    box, triple = table(((0, 1),) * 3)
    samples = [r for v in product((1, 2), repeat=3) for r in triple[v]]
    rows = losses(samples)
    plans = tuple(
        zip(*(tuple(Fraction(d, k) for d in ds) for k, ds in rows), strict=True)
    )
    if (two(plans), three(plans)) != (Fraction(4, 5), Fraction(3, 4)):
        raise ValueError("lost strict improvement from the third tree")
    if (
        fixed(rows, (3, 1))[1] != 1
        or fixed(rows, (4, 1))[1] != Fraction(4, 5)
        or fixed(rows, (6, 1, 1))[1] != Fraction(3, 4)
        or fixed(rows, (3, 1, 1))[0] != Fraction(6, 5)
    ):
        raise ValueError("changed fixed-ticket optima")
    feedback(box, triple)

    # A particular policy can fit both vertices and still fail elsewhere.
    # Probe a fixed losing row unnecessarily, then use a fair draw.
    _, padded = table(((0, 1), (0, 1), (0, 0)))

    def waste(prices):
        return max(
            Fraction(r.leader + r.rotations[0] + 2 * prices[2], 2 * r.k)
            for r in padded[prices]
        )

    if (waste((2, 1, 0)), waste((1, 2, 0)), waste((2, 1, 1))) != (1, 1, 2):
        raise ValueError("lost the redundant-probe counterexample")


if __name__ == "__main__":
    controls()
    counts = exhaust()
    if counts != {
        "boxes": 50580,
        "cases": 1650100,
        "free": 41555,
        "hit": 7491,
        "miss": 4265,
        "tickets": 1270,
    }:
        raise ValueError(f"changed robust support coverage {counts}")
    print(
        f"Robust head queries checked {counts['boxes']} boxes, "
        f"{counts['cases']} score-price cases, {sum(counts[k] for k in ('free', 'hit', 'miss'))} "
        f"tree minima and {counts['tickets']} fixed-mass comparisons"
    )
