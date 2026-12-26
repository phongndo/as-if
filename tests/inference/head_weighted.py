"""Test the winner-only minimax bound for unequal, fixed, nonnegative row costs.

Compare complete integer boxes. Compute certificates by separating pairs
of inputs with different winners. Optimize the lower-bound distributions
over adaptive trees, without assuming the proposed survey or score order.
All masses and allowances are integral, with denominators cleared.
"""

from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product


def certificates(rows, winners):
    """Every set of probes that determines the winner at a particular input."""
    for x, winner in zip(rows, winners, strict=True):
        avoid = {
            sum(1 << i for i, value in enumerate(y) if value != x[i])
            for y, other in zip(rows, winners, strict=True)
            if other != winner
        }
        yield tuple(m for m in range(1 << len(x)) if all(m & d for d in avoid))


def decision_tree(rows, winners):
    """Build the graph of information sets once for all costs on this box."""
    graph = []

    @cache
    def visit(ids):
        if len({winners[i] for i in ids}) == 1:
            return 0
        options = []
        for j in range(len(rows[0])):
            branches = {}
            for i in ids:
                branches.setdefault(rows[i][j], []).append(i)
            # Omit known answers, including repeats. This never raises the cost.
            if len(branches) > 1:
                options.append((j, tuple(visit(tuple(b)) for b in branches.values())))
        graph.append((ids, options))
        return len(graph)

    root = visit(tuple(range(len(rows))))
    visit.cache_clear()

    def minimum(cost, mass):
        # Zero-mass inputs still constrain where the tree may answer.
        values = [0]
        for ids, options in graph:
            weight = sum(mass[i] for i in ids)
            values.append(
                min(
                    weight * cost[j] + sum(values[v] for v in children)
                    for j, children in options
                )
                if weight
                else 0
            )
        return values[root]

    return minimum


def rank(scores):
    # Each one-point score advantage dominates any index difference.
    return tuple(len(scores) * score - i for i, score in enumerate(scores))


def run(low, high, scores, h, order):
    """Probe a survey prefix if given, then resolve the surviving score."""
    seen = 0
    upper = list(high)
    if order is not None:
        for i in order:
            if seen & (1 << i):
                raise ValueError("repeated survey query would undercount its cost")
            seen |= 1 << i
            upper[i] = scores[i]
            if upper[i] > low[h]:
                break
        else:
            return h, seen
    while True:
        i = upper.index(max(upper))
        if seen & (1 << i) or low[i] == high[i]:
            return i, seen
        upper[i] = scores[i]
        seen |= 1 << i


class Box:
    """Winner certificates and policy paths are independent of the price vector."""

    def __init__(self, intervals):
        rows = tuple(product(*(range(a, b + 1) for a, b in intervals)))
        winners = tuple(x.index(max(x)) for x in rows)
        self.rows = rows
        self.minimum = decision_tree(rows, winners)
        low, high = rank(rows[0]), rank(rows[-1])
        self.h = h = low.index(max(low))
        self.above = tuple(
            i
            for i in sorted(range(len(low)), key=high.__getitem__, reverse=True)
            if high[i] > high[h]
        )
        self.middle = q = tuple(i for i, u in enumerate(high) if low[h] < u < high[h])
        orders = [self.above + q[i:] + q[:i] for i in range(len(q))]
        self.plans = []
        for x, winner, valid in zip(
            rows, winners, certificates(rows, winners), strict=True
        ):
            masks = []
            for order in [None, *(orders or [self.above])]:
                answer, mask = run(low, high, rank(x), h, order)
                if answer != winner or mask not in valid:
                    raise ValueError(f"unsound search at {intervals, x, order}")
                masks.append(mask)
            self.plans.append((valid, masks))

        def raised(*indices):
            return rows.index(
                tuple(b if i in indices else a for i, (a, b) in enumerate(intervals))
            )

        self.alone = raised(h)
        self.together = [raised(h, j) for j in q]

    def check(self, cost, totals):
        if len(cost) != len(self.rows[0]) or any(
            type(c) is not int or c < 0 for c in cost
        ):
            raise ValueError("one nonnegative integer cost per row required")
        prices = [0]
        for weight in cost:
            prices += [v + weight for v in prices]
        # The leader costs c. Upper and middle rivals cost p and w in total.
        # m is the survey allowance multiplied by the total rotation mass w.
        p = sum(cost[i] for i in self.above)
        c = cost[self.h]
        rivals = tuple(cost[i] for i in self.middle)
        w = sum(rivals)
        t = (w * w + sum(v * v for v in rivals)) // 2
        m = max(t, w * (w - c))
        low, high = p + w, p + c
        minima = []
        for valid, (score, *orders) in self.plans:
            k = min(prices[i] for i in valid)
            minima.append(k)
            if not w or not c:
                if not w and any(prices[i] != k for i in orders):
                    raise ValueError("inexact survey with free middle rivals")
                if not c and prices[score] != k:
                    raise ValueError("inexact score search with free leader")
                continue
            a = prices[score] - k
            d = sum(v * (prices[i] - k) for v, i in zip(rivals, orders, strict=True))
            # These two pointwise bounds suffice for every nondecreasing
            # allowance, including a jump at either critical certificate.
            if a > c or d > m or (a and (k != low or d)) or (d and k < high):
                raise ValueError(f"wrong excess at {cost, k, a, d}")
            if m * low * a + c * high * d > c * m * k or m * a + c * d > c * m:
                raise ValueError("relative or additive optimum missed")
        totals["weighted"] += 1
        totals["inputs"] += len(minima)
        if 0 in cost:
            totals["zero"] += 1
        if not w or not c:
            # Uniform positive mass forces simultaneous equality everywhere.
            if self.minimum(cost, [1] * len(minima)) != sum(minima):
                raise ValueError("positive optimum regret on an exact box")
            totals["duals"] += 1
            return

        # Each dual is a lower bound for every deterministic tree, hence
        # also for every distribution on them. Check both even when slack.
        def dual(scale, support):
            mass = [0] * len(minima)
            mass[0] = scale
            for i, weight in support:
                if minima[i] != high:
                    raise ValueError("wrong high witness certificate")
                mass[i] += weight * c
            baseline = sum(k * v for k, v in zip(minima, mass, strict=True))
            if (
                minima[0] != low
                or baseline != scale * low + w * c * high
                or self.minimum(cost, mass) - baseline != c * scale
            ):
                raise ValueError(f"wrong dual optimum at {cost, scale}")
            totals["duals"] += 1

        dual(t, zip(self.together, rivals, strict=True))
        if w >= c:
            dual(w * (w - c), [(self.alone, w)])
        den = m * low + w * c * high
        if 2 * c * m > den or (2 * c * m == den) != (
            p == 0 and c == w and sum(v > 0 for v in rivals) == 1
        ):
            raise ValueError("wrong equality cases for the 3/2 bound")


def completions(cost):
    for order in permutations(range(len(cost))):
        prefix = 0
        row = [0] * len(cost)
        for i in order:
            prefix += cost[i]
            row[i] = prefix
        yield tuple(row)


def balanced_pair(cost, rows):
    # The weighted mean of the coordinates is the same in every order.
    # Two orders can attain that mean everywhere iff their centered rows
    # point in opposite directions.
    w = sum(cost)
    t = (w * w + sum(v * v for v in cost)) // 2
    centered = [tuple(w * x - t for x in row) for row in rows]
    for a, b in combinations(centered, 2):
        i = next(j for j, x in enumerate(a) if x)
        if a[i] * b[i] < 0 and all(
            a[i] * y == b[i] * x for x, y in zip(a, b, strict=True)
        ):
            return True
    return False


def spans_constant(rows):
    """Can even a signed combination of these completion rows give all ones?"""
    basis = {}
    for row in (*rows, (1,) * len(rows[0])):
        for i, pivot in sorted(basis.items()):
            if row[i]:
                row = tuple(
                    pivot[i] * x - row[i] * y for x, y in zip(row, pivot, strict=True)
                )
        if any(row):
            first = next(i for i, x in enumerate(row) if x)
            basis[first] = row
    return not any(row)


def support(totals):
    for n in range(2, 5):
        for cost in combinations_with_replacement(range(1, 7), n):
            rows = tuple(completions(cost))
            invariant = sum(cost) ** 2 + sum(c * c for c in cost)
            if any(
                2 * sum(c * x for c, x in zip(cost, row, strict=True)) != invariant
                for row in rows
            ):
                raise ValueError("order-dependent weighted completion sum")
            geometric = all(
                cost[i] ** 2 == cost[i - 1] * cost[i + 1] for i in range(1, n - 1)
            )
            if balanced_pair(cost, rows) != geometric:
                raise ValueError(f"wrong two-order criterion at {cost}")
            totals["profiles"] += 1
    # At c = W the completion-time bound is active. A sharp mixture
    # needs a score tree plus at least four distinct survey orders here.
    rows = tuple(completions((1, 2, 3, 8)))
    for triple in combinations(rows, 3):
        if spans_constant(triple):
            raise ValueError("three survey orders span the constant vector")
        totals["triples"] += 1
    if not spans_constant(rows):
        raise ValueError("lost the unrestricted mixture")


def controls():
    problem = Box(((0, 2), (0, 2), (0, 1)))
    for bad in [(1, -1, 2), (1, True, 2), (1, 2)]:
        try:
            problem.check(bad, Counter())
        except ValueError as error:
            if "nonnegative integer" not in str(error):
                raise
        else:
            raise ValueError(f"accepted invalid costs {bad}")
    # The adversary can concentrate on a single input. The algorithm must
    # still identify its winner among all inputs, including zero-mass ones.
    if problem.minimum((2, 1, 2), [1] + [0] * (len(problem.rows) - 1)) != 3:
        raise ValueError("the tree saw the adversary's support")

    # c=2, W=3, T=7. A step allowance pays exactly 7 times the excess
    # for the mixture with integer masses (4, 1, 2). Eight is impossible.
    prices = (0, 2, 1, 3, 2, 4, 3, 5)
    allowed = (0, 0, 7, 8, 8, 8)
    minima = []
    for valid, (a, d, e) in problem.plans:
        k = min(prices[i] for i in valid)
        minima.append(k)
        if 4 * prices[a] + prices[d] + 2 * prices[e] > 7 * k + allowed[k]:
            raise ValueError("missed the step allowance at equality")
    mass = [0] * len(problem.rows)
    mass[0] = 7
    for i, v in zip(problem.together, (2, 4), strict=True):
        mass[i] = v
    regret = problem.minimum((2, 1, 2), mass) - sum(
        m * k for m, k in zip(mass, minima, strict=True)
    )
    budget = sum(m * allowed[k] for m, k in zip(mass, minima, strict=True))
    if not 7 * regret == budget < 8 * regret:
        raise ValueError("missed the dual obstruction above the step allowance")

    # Replacing the two weighted starts by a fair coin fails at h and
    # the second rival high. Its extra cost averages 5/2 instead of 7/3.
    _, (a, d, e) = problem.plans[problem.together[1]]
    if 8 * prices[a] + 3 * (prices[d] + prices[e]) <= 14 * 2 + 2 * allowed[2]:
        raise ValueError("a uniform survey unexpectedly balanced unequal costs")

    # With unit weights the nonmonotone f(1)=2, f(2)=0 passes the scalar
    # inequality. At these two inputs of certificate size two it cannot pay
    # for a tree that has to spend at least five in total.
    adverse = problem.rows.index((1, 0, 1))
    mass = [int(i in (0, adverse)) for i in range(len(problem.rows))]
    sizes = [min(m.bit_count() for m in problem.plans[i][0]) for i in (0, adverse)]
    if sizes != [2, 2] or problem.minimum((1, 1, 1), mass) != 5:
        raise ValueError("lost the counterexample without monotonicity")
    tie = Box(((0, 1), (1, 2)))
    if tie.h != 1 or tie.middle != (0,):
        raise ValueError("a rival tying the floor can win by index")


def costs(n):
    yield from product((1, 2, 3), repeat=n)
    for cost in product((0, 1), repeat=n):
        if 0 in cost:
            yield cost


def exhaust():
    totals = Counter()
    intervals = tuple(combinations_with_replacement((-1, 0, 1), 2))
    for n in range(1, 5):
        for box in product(intervals, repeat=n):
            problem = Box(box)
            totals["boxes"] += 1
            for cost in costs(n):
                problem.check(cost, totals)
    # Four rivals, each possible split. The first extra case also checks
    # the example where no three survey orders suffice.
    for p in range(5):
        problem = Box(((0, 1),) + ((0, 2),) * p + ((0, 1),) * (4 - p))
        totals["boxes"] += 1
        for cost in costs(5):
            problem.check(cost, totals)
        if p == 0:
            problem.check((14, 1, 2, 3, 8), totals)
    support(totals)
    return totals


if __name__ == "__main__":
    controls()
    counts = exhaust()
    if counts != {
        "boxes": 1559,
        "weighted": 133587,
        "zero": 21221,
        "inputs": 1110900,
        "duals": 152926,
        "profiles": 203,
        "triples": 2024,
    }:
        raise ValueError(f"changed weighted search coverage {counts}")
    print(
        f"Weighted head queries checked {counts['boxes']} boxes, "
        f"{counts['weighted']} cost assignments ({counts['zero']} with zeros), "
        f"{counts['inputs']} inputs and {counts['duals']} tree minima, "
        f"{counts['profiles']} pair criteria and {counts['triples']} triples"
    )
