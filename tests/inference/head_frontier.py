"""Check support-one and support-two query budgets by exact enumeration.

A sound deterministic tree gives one cost per possible input. Compute every
undominated vector without knowing the proposed policies or thresholds. For
each pair solve for the whole interval of feasible mixing probabilities.
"""

from functools import cache
from itertools import combinations_with_replacement, product


def profiles(rows, costs=None):
    """All Pareto-minimal cost vectors of adaptive winner-only trees."""
    if costs is None:
        costs = (1,) * len(rows[0])
    if len(costs) != len(rows[0]) or any(type(c) is not int or c <= 0 for c in costs):
        raise ValueError("one positive integer cost per probe required")
    winners = [x.index(max(x)) for x in rows]

    @cache
    def solve(ids):
        # A homogeneous node can answer for free. Repeated or uninformative
        # probes are dominated by continuing directly in the sole child.
        if len({winners[i] for i in ids}) == 1:
            return [(0,) * len(ids)]
        choices = set()
        for column, price in enumerate(costs):
            groups = {}
            for i in ids:
                groups.setdefault(rows[i][column], []).append(i)
            if len(groups) < 2:
                continue
            # Select one continuation independently for each possible answer.
            children = [solve(tuple(g)) for g in groups.values()]
            offsets = {
                i: (j, t)
                for j, g in enumerate(groups.values())
                for t, i in enumerate(g)
            }
            order = [offsets[i] for i in ids]
            for plan in product(*children):
                choices.add(tuple(price + plan[j][t] for j, t in order))
        # Any strictly dominating vector has a smaller sum. Replacing a
        # dominated continuation cannot hurt any mixture at the parent.
        result = []
        for x in sorted(choices, key=sum):
            if not any(all(a <= b for a, b in zip(y, x, strict=True)) for y in result):
                result.append(x)
        return result

    result = solve(tuple(range(len(rows))))
    solve.cache_clear()
    return result


def constraints(trees):
    # A shortest certificate can be asked first, with full search on a
    # differing answer. Thus coordinatewise minima recover certificate sizes.
    sizes = tuple(map(min, zip(*trees, strict=True)))
    singles, pairs = set(), set()
    for left, right in combinations_with_replacement(trees, 2):
        rules = frozenset(
            (k, a - k, c - k)
            for k, a, c in zip(sizes, left, right, strict=True)
            if a != k or c != k
        )
        (singles if left == right else pairs).add(rules)
    return singles, pairs


def feasible(rules, b, f):
    """Intersect 0 ≤ t ≤ 1 and b * (t*x + (1-t)*y) ≤ f(k) using integers."""
    low, high = (0, 1), (1, 1)
    for k, x, y in rules:
        if b * min(x, y) > f[k]:
            return False
        if x > y:
            num, den = f[k] - b * y, b * (x - y)
            if num * high[1] < high[0] * den:
                high = num, den
        if x < y:
            num, den = b * y - f[k], b * (y - x)
            if num * low[1] > low[0] * den:
                low = num, den
        if low[0] * high[1] > high[0] * low[1]:
            return False
    return True


def support(plans, b, f):
    """Which of one and at most two trees can meet the budget?"""
    singles, pairs = plans
    one = any(feasible(rules, b, f) for rules in singles)
    return one, one or any(feasible(rules, b, f) for rules in pairs)


def boxes():
    for n in range(1, 5):
        for box in product(combinations_with_replacement((-1, 0, 1), 2), repeat=n):
            yield tuple(product(*(range(a, b + 1) for a, b in box)))
    # Include every split with four rivals. The first p rival maxima are
    # strictly larger, the remaining maxima tie the first row numerically.
    for p in range(5):
        yield tuple(product(range(2), *[range(3)] * p, *[range(2)] * (4 - p)))


def budgets(n, p, q):
    # All nondecreasing f on 1..n with 0 ≤ f(k) ≤ 2b for b in 1..3.
    # Nonnegative f(0) has no effect since zero probes are possible there.
    for b in range(1, 4):
        for values in combinations_with_replacement(range(2 * b + 1), n):
            yield b, (0, *values)
    if q:
        m, d = p + q, max(2 * (q - 1), q + 1)
        # Probe the relative thresholds and the stricter next denominator.
        for a, b in ((1, m), (q, m * q + p + 1), (d, m * d + 2 * (p + 1))):
            for den in (b, b + 1):
                yield den, tuple(a * k for k in range(n + 1))


def exhaust():
    cases = vectors = pairs = checks = 0
    classes = set()
    for rows in boxes():
        lo, hi = rows[0], rows[-1]
        h = lo.index(max(lo))
        m = sum(i != h and (v, -i) > (lo[h], -h) for i, v in enumerate(hi))
        p = sum((v, -i) > (hi[h], -h) for i, v in enumerate(hi))
        q = m - p
        classes.add((p, q))
        trees = profiles(rows)
        plans = constraints(trees)
        cases += 1
        vectors += len(trees)
        pairs += len(trees) * (len(trees) + 1) // 2
        for b, f in dict.fromkeys(budgets(len(lo), p, q)):
            expected = q == 0 or b <= f[m], b * q <= q * f[m] + f[p + 1]
            actual = support(plans, b, f)
            if actual != expected:
                raise ValueError(
                    f"wrong support on {lo, hi, b, f}: {actual} vs {expected}"
                )
            checks += 1
    counts = cases, vectors, pairs, checks, len(classes)
    if counts != (1559, 2624, 21362, 416225, 15):
        raise ValueError(f"changed query budget coverage {counts}")
    print(
        f"Head query support checked {cases} boxes, {vectors} undominated cost vectors, "
        f"{pairs} pairs and {checks} box-budget combinations"
    )


def controls():
    # A deterministic tree is insufficient at 7/5. Even two trees cannot
    # attain the unrestricted 11/8. At the exact boundary the allowed
    # interval can be a single rational point.
    plans = constraints(profiles(tuple(product(range(2), repeat=3))))
    if support(plans, 5, (0, 2, 4, 6)) != (False, True):
        raise ValueError("lost two-tree boundary")
    if support(plans, 8, (0, 3, 6, 9)) != (False, False):
        raise ValueError("two-tree budget incorrectly accepts the unrestricted ratio")
    # Each constraint is feasible separately. Their common interval is empty.
    if feasible([(1, 1, 0), (1, 0, 1)], 3, (0, 1)):
        raise ValueError("used a different mixture for different inputs")


if __name__ == "__main__":
    controls()
    exhaust()
