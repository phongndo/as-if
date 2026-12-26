"""Check the winner-only bounds for a fixed rival count and a fixed box.

Probe one exact score at a time. All other information comes from the given
intervals. The smallest index wins ties. This is an independent executable
model, separate from the Lean definitions and the native projection code.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, product
from math import lcm


def best(scores):
    return max(range(len(scores)), key=scores.__getitem__)


def score_search(lo, hi, scores):
    """Repeatedly collapse the interval of the largest upper endpoint."""
    lower, upper = list(lo), list(hi)
    seen = []
    while True:
        i = best(upper)
        if lower[i] == upper[i]:
            return i, tuple(seen)
        seen.append(i)
        lower[i] = upper[i] = scores[i]


def scan(lo, hi, scores, h, order):
    """Skip rivals below h's floor. A decisive score avoids reading the suffix."""

    def decisive(i):
        return all(i == j or (scores[i], -i) > (u, -j) for j, u in enumerate(hi))

    for t, i in enumerate(order):
        if (scores[i], -i) <= (lo[h], -h):
            continue
        if decisive(i):
            return i, order[: t + 1]
        seen = order[: t + 1] + (h,)
        if decisive(h):
            return h, seen
        choices = (h, *order[t:])
        return max(choices, key=lambda j: (scores[j], -j)), seen + order[t + 1 :]
    return h, order


def paths(lo, hi, scores):
    h, peak = best(lo), best(hi)
    rivals = tuple(j for j, u in enumerate(hi) if j != h and (u, -j) > (lo[h], -h))
    if h == peak:
        left, right = rivals, rivals[::-1]
    else:
        left = right = (peak,) + tuple(j for j in rivals if j != peak)
    return (
        len(rivals),
        score_search(lo, hi, scores),
        scan(lo, hi, scores, h, left),
        scan(lo, hi, scores, h, right),
    )


def partition(lo, hi):
    """Split the rivals by the rank of h at its own upper endpoint."""
    h = best(lo)
    floor, peak = (lo[h], -h), (hi[h], -h)
    above = [i for i, u in enumerate(hi) if (u, -i) > peak]
    above.sort(key=lambda i: (-hi[i], i))
    inside = tuple(i for i, u in enumerate(hi) if floor < (u, -i) < peak)
    return h, tuple(above), inside


def instance_paths(lo, hi, scores):
    """A and two surveys for this particular box. Only the surveys change."""
    h, above, inside = partition(lo, hi)
    p, q = len(above), len(inside)
    a = score_search(lo, hi, scores)
    lower, upper = list(lo), list(hi)
    for count, i in enumerate(above, 1):
        lower[i] = upper[i] = scores[i]
        if (scores[i], -i) > (lo[h], -h):
            winner, tail = score_search(lower, upper, scores)
            result = winner, above[:count] + tail
            return p, q, a, result, result

    def survey(order):
        # The old ceilings of the already observed rows cannot block h.
        winner, tail = scan(lower, upper, scores, h, order)
        return winner, above + tail

    return p, q, a, survey(inside), survey(inside[::-1])


def excess(q):
    return max(2 * (q - 1), q + 1) if q else 0


def instance_ratio(p, q):
    """Least factor at least one. A free box requires zero probes."""
    d = excess(q)
    return 1 + Fraction(d, (p + q) * d + 2 * (p + 1))


def check_instance_cost(p, q, a, b, c, k):
    """Three trees with weights m*d, p+1, p+1. A has zero weight if q=0."""
    m, d = p + q, excess(q)
    x, y, z = (len(t[1]) - k for t in (a, b, c))
    if min(x, y, z) < 0 or bool(k) != bool(m):
        raise ValueError(f"inconsistent minimum {k} for {(p, q)}")
    # The thresholds also decide every nondecreasing allowance f(K).
    # No excess from A can coincide with excess from a survey.
    if x and (x > 1 or k < m or y + z):
        raise ValueError(f"unpaid score probe for {(p, q)}, K={k}")
    if y + z and (k < p + 1 or y + z > d or max(y, z) > q):
        raise ValueError(f"unpaid survey probes for {(p, q)}, K={k}")
    if m * d * x + (p + 1) * (y + z) > d * k:
        raise ValueError(f"instance bound failed for {(p, q)}, K={k}, {x, y, z}")
    # A single survey mixed with A gives the sharp two-tree bound.
    if m * q * x + (p + 1) * max(y, z) > q * k:
        raise ValueError(f"two-tree bound failed for {(p, q)}, K={k}")


def certificates(rows):
    """Group all completions by what each subset of probes reveals."""
    n = len(rows[0])
    index = {x: set() for x in rows}
    score = {x: set() for x in rows}
    for mask in range(1 << n):
        seen = tuple(i for i in range(n) if mask >> i & 1)
        groups = defaultdict(list)
        for x in rows:
            groups[tuple(x[i] for i in seen)].append(x)
        for group in groups.values():
            winners = {x.index(max(x)) for x in group}
            if len(winners) != 1:
                continue
            w = winners.pop()
            fixed = len({x[w] for x in group}) == 1
            for x in group:
                index[x].add(seen)
                if fixed:
                    score[x].add(seen)
    return index, score


def check_path(tree, x, result, valid):
    """Equal observations must lead to the same next probe or stopping point."""
    winner, trace = result
    if winner != x.index(max(x)) or tuple(sorted(trace)) not in valid:
        raise ValueError(f"wrong or uncertified answer on {x}: {result}")
    prefix = ()
    for i in (*trace, None):
        if tree.setdefault(prefix, i) != i:
            raise ValueError(f"query depends on hidden scores after {prefix}")
        if i is not None:
            prefix += ((i, x[i]),)


def check_cost(m, a, b, c, k):
    """Weights m*d, 1, 1. For m=0 both scans answer without a probe."""
    d = max(2 * (m - 1), m + 1)
    cost = m * d * len(a[1]) + len(b[1]) + len(c[1])
    limit = (m * d + 2 + d) * k
    if cost > limit or bool(k) != bool(m):
        raise ValueError(f"query bound failed for m={m}, K={k}, {cost} vs {limit}")
    return cost == limit


def optimal_costs(rows, weights, minima=None):
    """Independently minimize the worst deterministic ratio and weighted cost.

    A bit in possible denotes a complete input. A leaf requires a single
    winner, even among completions with zero weight. Every probe that gives
    information partitions possible into strictly smaller sets. With no
    certificate minima supplied we need only the weighted objective.
    """
    n = len(rows[0])
    labels = [0] * n
    answers = [defaultdict(int) for _ in range(n)]
    support = []
    sizes = [0] * (n + 1)
    for r, x in enumerate(rows):
        bit = 1 << r
        labels[x.index(max(x))] |= bit
        for i, value in enumerate(x):
            answers[i][value] |= bit
        if x in weights:
            support.append((bit, weights[x]))
        if minima is not None:
            sizes[minima[x]] |= bit
    scale = lcm(*range(1, n + 1))

    @cache
    def solve(possible, depth):
        mass = sum(weight for bit, weight in support if possible & bit)
        if not mass and minima is None:
            return 0, 0
        if sum(bool(possible & group) for group in labels) == 1:
            # The shortest certificate in a leaf gives its worst ratio.
            # At a free root depth is zero. Scale keeps ratios integral.
            k = next((i for i, group in enumerate(sizes) if group & possible), 0)
            return depth * scale // max(1, k), depth * mass
        options = []
        for by_value in answers:
            children = [possible & g for g in by_value.values() if possible & g]
            if len(children) > 1:
                costs = [solve(child, depth + 1) for child in children]
                options.append((max(a for a, _ in costs), sum(b for _, b in costs)))
        # The two optima can be attained by different trees.
        return min(a for a, _ in options), min(b for _, b in options)

    ratio, cost = solve((1 << len(rows)) - 1, 0)
    solve.cache_clear()
    return (Fraction(ratio, scale) if minima is not None else None), cost


def check_optima(lo, hi, rows, minima):
    """Use only low and up to two high inputs to force the mixed lower bound."""
    h, above, inside = partition(lo, hi)
    p, q = len(above), len(inside)
    m, d = p + q, excess(q)
    weights = Counter({lo: d if q else 1})
    for j in range(2 if q else 0):
        high = list(lo)
        high[h] = hi[h]
        if q <= 2:
            i = inside[j % q]
            high[i] = hi[i]
        if minima[tuple(high)] != p + 1:
            raise ValueError(f"wrong high certificate for {high}")
        weights[tuple(high)] += 1
    if minima[lo] != m:
        raise ValueError(f"wrong low certificate for {lo}")
    ratio, cost = optimal_costs(rows, weights, minima)
    want = 1 + Fraction(1, m) if q else int(m > 0)
    baseline = sum(weight * minima[x] for x, weight in weights.items())
    if ratio != want or cost != baseline + d or cost != baseline * instance_ratio(p, q):
        raise ValueError(f"wrong optima for {lo, hi}: {ratio}, {cost}")
    return p, q


def exhaust():
    boxes = inputs = subsets = valid = 0
    tight = Counter()
    classes = Counter()
    intervals = list(combinations_with_replacement((-1, 0, 1), 2))
    for n in range(1, 6):
        for box in product(intervals, repeat=n):
            boxes += 1
            lo, hi = zip(*box)
            rows = list(product(*(range(a, b + 1) for a, b in box)))
            index, score = certificates(rows)
            minima = {x: min(map(len, index[x])) for x in rows}
            p, q = check_optima(lo, hi, rows, minima)
            classes[p, q] += 1
            trees = [{}, {}, {}, {}, {}]
            for x in rows:
                inputs += 1
                subsets += 1 << n
                valid += len(index[x])
                m, a, b, c = paths(lo, hi, x)
                check_path(trees[0], x, a, score[x])
                check_path(trees[1], x, b, index[x])
                check_path(trees[2], x, c, index[x])
                # Every score certificate contains A's probes. Every index
                # certificate can omit at most the winner among those probes.
                needed = set(a[1])
                if not all(needed.issubset(t) for t in score[x]):
                    raise ValueError(f"unnecessary score probe on {box}, {x}")
                needed.discard(a[0])
                if not all(needed.issubset(t) for t in index[x]):
                    raise ValueError(f"unnecessary rival probe on {box}, {x}")
                # A minimum certificate gives the strongest inequality.
                k = minima[x]
                if check_cost(m, a, b, c, k):
                    tight[m] += 1
                r, t, score_path, forward, reverse = instance_paths(lo, hi, x)
                if (r, t, score_path) != (p, q, a) or p + q != m:
                    raise ValueError(f"inconsistent partition for {box}, {x}")
                check_path(trees[3], x, forward, index[x])
                check_path(trees[4], x, reverse, index[x])
                check_instance_cost(p, q, a, forward, reverse, k)
    counts = boxes, inputs, subsets, valid
    if counts != (9330, 111110, 3368420, 1597200):
        raise ValueError(f"changed upper-bound coverage {counts}")
    if tight != {0: 19680, 1: 2594, 2: 3995, 3: 3407, 4: 385}:
        raise ValueError(f"changed tight cases {tight}")
    print(
        f"Head queries checked {boxes} boxes, {inputs} inputs, {subsets} subsets, "
        f"{valid} index certificates"
    )
    optimal = sum(count for (_, q), count in classes.items() if q == 0)
    sharper = sum(
        count
        for (p, q), count in classes.items()
        if instance_ratio(p, q) < instance_ratio(0, p + q)
    )
    if (len(classes), optimal, sharper) != (15, 7654, 4724):
        raise ValueError(f"changed box coverage {classes}")
    print(
        f"Head query optima on {boxes} boxes, {optimal} admit an optimal deterministic "
        f"tree on every input, {sharper} sharper randomized bounds"
    )


def minimum_cost(m):
    """Optimize the original adversarial family on [0,2]^(m+1)."""
    n = m + 1
    d = max(2 * (m - 1), m + 1)
    weights = Counter({(0,) * n: d})
    for j in (1, 2):
        high = (2,) + tuple(int(m <= 2 and i == min(j, m)) for i in range(1, n))
        weights[high] += 1  # The two high inputs can coincide.
    rows = list(product(range(3), repeat=n))
    # Check the claimed certificates against every completion. For the low
    # vector each omitted rival could alone rise to 1 and become the winner.
    for x in weights:
        seen = (0,) if x[0] == 2 else tuple(range(1, n))
        if any(y.index(max(y)) != 0 and all(x[i] == y[i] for i in seen) for y in rows):
            raise ValueError(f"invalid lower witness for {x}")
        lo, hi = (0,) * n, (2,) * n
        if not check_cost(*paths(lo, hi, x), len(seen)):
            raise ValueError(f"upper bound loose on lower witness {x}")

    return optimal_costs(rows, weights)[1]


def controls():
    lo, hi, scores = (0, 0, 0), (2, 2, 2), (2, 0, 1)
    m, a, b, c = paths(lo, hi, scores)
    check_cost(m, a, b, c, 1)
    # Scanning in the same direction twice exceeds the tight budget.
    try:
        check_cost(m, a, b, b, 1)
    except ValueError:
        pass
    else:
        raise ValueError("accepted two forward scans")
    # Changing either score alone preserves the winner at (2,0), yet
    # changing both to (0,1) defeats an empty index certificate.
    index, _ = certificates(list(product(range(3), repeat=2)))
    if index[2, 0] != {(0,), (1,), (0, 1)}:
        raise ValueError("missed the simultaneous-change counterexample")
    # Both positive-weight inputs have winner 0. The zero-weight (0,1)
    # still prevents the root from being a leaf.
    rows = list(product(range(2), repeat=2))
    if optimal_costs(rows, {(0, 0): 1, (1, 1): 1})[1] != 3:
        raise ValueError("ignored zero-weight completions")
    lo = (0, 0, 0, 0)
    hi, x = (2, 3, 2, 2), (2, 0, 0, 2)
    p, q, a, b, c = instance_paths(lo, hi, x)
    if (p, q, a, b, c) != (1, 2, (0, (1, 0)), (0, (1, 2, 3, 0)), (0, (1, 3, 0))):
        raise ValueError("incorrect tie or collapsed upper endpoint")
    # Leaving row 1's old ceiling in place forces an extra suffix probe.
    winner, stale = scan(lo, hi, x, 0, (3, 2))
    try:
        check_instance_cost(p, q, a, b, (winner, (1,) + stale), 2)
    except ValueError:
        pass
    else:
        raise ValueError("accepted a stale ceiling")
    # A strong result in P must resume the search without reprobing it.
    expected = (2, (2, 1, 0))
    p, q, a, b, c = instance_paths(lo, (1, 2, 3, 1), (0, 0, 1, 0))
    if (p, q) != (2, 1) or not a == b == c == expected:
        raise ValueError("wrong continuation after a challenger")
    # Q is empty. h is uncertain but can be omitted after the weak prefix.
    p, q, a, b, c = instance_paths((0, 0), (1, 2), (0, 0))
    if (p, q, a) != (1, 0, (0, (1, 0))) or not b == c == (0, (1,)):
        raise ValueError("missed the optimal survey for an empty Q")


if __name__ == "__main__":
    controls()
    exhaust()
    costs = [minimum_cost(m) for m in range(1, 8)]
    if costs != [6, 11, 18, 32, 50, 72, 98]:
        raise ValueError(f"changed adversarial policy costs {costs}")
    print("Minimum weighted costs for m=1 through 7", *costs)
