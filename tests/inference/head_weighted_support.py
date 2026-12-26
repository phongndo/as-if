"""Exact support limits for winner-only search with positive integer prices.

Compare the proposed order and tree budgets with unrestricted choices of
orders and adaptive trees at the same support size. Minimize the largest
expected cost over those choices by intersecting lines or planes. Use exact
fractions throughout, including when several constraints meet at one point.
"""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import lcm

from head_frontier import profiles
from head_weighted import certificates, completions


def segment(left, right):
    """Minimize the upper envelope of affine functions on a closed segment."""
    best = Fraction(min(max(left), max(right)))
    lines = set(zip(left, right, strict=True))
    for (x, y), (u, v) in combinations(lines, 2):
        # lambda*x + (1-lambda)*y = lambda*u + (1-lambda)*v.
        num, den = v - y, (x - y) - (u - v)
        if den < 0:
            num, den = -num, -den
        if 0 < num < den:
            value = max(num * a + (den - num) * b for a, b in lines)
            best = min(best, Fraction(value, den))
    return best


def two(rows):
    return min(segment(x, y) for x, y in combinations_with_replacement(rows, 2))


def three(rows):
    """The boundary uses at most two rows. An interior vertex ties three planes."""
    best = two(rows)
    for triple in combinations(rows, 3):
        planes = set(zip(*triple, strict=True))
        for a, b, c in combinations(planes, 3):
            x, y, z = (v - u for u, v in zip(a, b, strict=True))
            p, q, r = (v - u for u, v in zip(a, c, strict=True))
            # The cross product gives masses up to a common factor. A zero
            # or mixed sign gives no unique intersection inside the triangle.
            i, j, k = y * r - z * q, z * p - x * r, x * q - y * p
            if i < 0 and j < 0 and k < 0:
                i, j, k = -i, -j, -k
            if min(i, j, k) > 0:
                value = max(i * x + j * y + k * z for x, y, z in planes)
                best = min(best, Fraction(value, i + j + k))
    return best


def reversal(order, limit, *, strict=False):
    """Can this order and its reverse meet (or strictly beat) the limit?

    The displayed order receives probability lambda >= 1/2. A job costing w
    and finishing at L in this order finishes at W+w-L in its reverse.
    """
    limit = Fraction(limit)
    low, high = Fraction(1, 2), Fraction(1)
    total, prefix = sum(order), 0
    for price in order:
        prefix += price
        reverse = total + price - prefix
        slope = prefix - reverse
        if slope > 0:
            high = min(high, (limit - reverse) / slope)
        elif slope < 0:
            low = max(low, (limit - reverse) / slope)
        elif reverse > limit or (strict and reverse == limit):
            return False
    # Strict feasibility at either endpoint persists in a neighborhood.
    return low < high if strict else low <= high


def check_orders():
    optima = {}
    pairs = 0
    for n in range(1, 5):
        for prices in combinations_with_replacement(range(1, 5), n):
            rows = tuple(completions(prices))
            value = two(rows)
            pairs += len(rows) * (len(rows) + 1) // 2
            order = prices[::-1]
            if not reversal(order, value) or reversal(order, value, strict=True):
                raise ValueError(f"descending order missed the optimum {prices, value}")
            optima[prices] = value
    return optima, pairs


def scaled_excess(rows, prices):
    """Materialize every undominated tree's relative excess with a common scale."""
    trees = profiles(rows, prices)
    winners = [x.index(max(x)) for x in rows]
    charge = [
        sum(price for j, price in enumerate(prices) if mask & (1 << j))
        for mask in range(1 << len(prices))
    ]
    minima = tuple(
        min(charge[m] for m in valid) for valid in certificates(rows, winners)
    )
    if min(minima) <= 0 or minima != tuple(map(min, zip(*trees, strict=True))):
        raise ValueError(f"wrong certificate costs at {prices}")
    scale = lcm(*minima)
    costs = [
        tuple((v - k) * (scale // k) for v, k in zip(plan, minima, strict=True))
        for plan in trees
    ]
    return costs, scale


def alternatives(p, c, w, previous, current):
    """Excess with one leader tree and t-1 survey orders, or t surveys only."""
    d = max(w - c, previous)
    mixed = Fraction(c * d, (p + w) * d + c * (p + c))
    surveys = Fraction(max(w - c, current), p + c)
    return mixed, surveys


def boxes(optima):
    count = inputs = vectors = 0
    for q, p in ((1, 0), (2, 0), (3, 0), (1, 2), (2, 2)):
        # Lowest index wins ties. Row zero leads at all floors. The optional
        # final row can outrank row zero's ceiling and has compulsory cost p.
        upper = (2,) + (1,) * q + ((3,) if p else ())
        for domains in ([(0, u) for u in upper], [range(u + 1) for u in upper]):
            rows = tuple(product(*domains))
            for rivals in combinations_with_replacement(range(1, 4), q):
                w = sum(rivals)
                for c in (1, 3, 4, 9, 100):
                    prices = (c, *rivals, *((p,) if p else ()))
                    costs, scale = scaled_excess(rows, prices)
                    one = min(Fraction(c, p + w), Fraction(w, p + c))
                    pair = min(alternatives(p, c, w, w, optima[rivals]))
                    if (
                        min(map(max, costs)) != scale * one
                        or two(costs) != scale * pair
                    ):
                        raise ValueError(f"wrong tree optimum at {domains, prices}")
                    count += 1
                    inputs += len(rows)
                    vectors += len(costs)
    return count, inputs, vectors


def crossing(optima):
    # Three orders achieve 11/4, while two need 14/5. With p=12 the
    # mixed and all-survey branches coincide exactly at c=44.
    rivals = (1, 1, 2)
    before = optima[rivals]
    after = three(tuple(completions(rivals)))
    if (before, after) != (Fraction(14, 5), Fraction(11, 4)):
        raise ValueError("lost the strict three-order improvement")
    rows = tuple(product(range(3), range(2), range(2), range(2), range(4)))
    hits = 0
    for c in (43, 44, 45):
        costs, scale = scaled_excess(rows, (c, *rivals, 12))
        mixed, surveys = alternatives(12, c, sum(rivals), before, after)
        optimum = three(costs)
        if optimum != scale * min(mixed, surveys) or optimum >= two(costs):
            raise ValueError(f"wrong three-tree optimum at c={c}")
        if (mixed < surveys) != (c < 44) or (mixed > surveys) != (c > 44):
            raise ValueError(f"wrong crossing direction at c={c}")
        if c == 44 and mixed != Fraction(11, 224):
            raise ValueError("wrong three-tree crossing value")
        hits += 1
    return hits


def controls(optima):
    # Even for geometric prices, an arbitrary permutation and its reverse
    # can miss the optimum. So can a fair coin on the correct pair.
    optimum = optima[1, 2, 4]
    if optimum != 5 or reversal((4, 1, 2), optimum):
        raise ValueError("accepted the wrong geometric order")
    first, *_, last = completions((4, 2, 1))
    fair = max(Fraction(a + b, 2) for a, b in zip(first, last, strict=True))
    if fair <= optimum or reversal((2, 1, 1), Fraction(11, 4)):
        raise ValueError("lost a strict two-order obstruction")

    # Reserving one of two trees for the leader can waste support.
    mixed, surveys = alternatives(0, 4, 2, 2, optima[1, 1])
    if (mixed, surveys) != (Fraction(2, 5), Fraction(3, 8)):
        raise ValueError("lost the pure-survey counterexample")

    rows = tuple(product(range(2), repeat=3))
    if profiles(rows) != profiles(rows, (1, 1, 1)):
        raise ValueError("unit-cost profile changed")
    for invalid in ((1, 1), (1, 0, 1), (1, -1, 1), (1, True, 1)):
        try:
            profiles(rows, invalid)
        except ValueError as error:
            if "positive integer" not in str(error):
                raise
        else:
            raise ValueError(f"invalid cost vector accepted {invalid}")


def main():
    optima, pairs = check_orders()
    controls(optima)
    cases, inputs, vectors = boxes(optima)
    triples = crossing(optima)
    counts = len(optima), pairs, cases, inputs, vectors, triples
    if counts != (69, 10954, 280, 5150, 1180, 3):
        raise ValueError(f"changed weighted support coverage {counts}")
    print(
        f"Weighted head support checked {len(optima)} rival profiles, {pairs} order pairs, "
        f"{cases} priced boxes ({inputs} inputs, {vectors} tree vectors) "
        f"and {triples} three-tree optima"
    )


if __name__ == "__main__":
    main()
