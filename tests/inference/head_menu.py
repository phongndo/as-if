"""Exact finite price menus for winner search with post-payment feedback.

Prices are positive integers in a common scale. Divide by the cheapest
price to recover the rational menu in [1,R]. Every label has that menu,
independently of scores and other prices. Only a paid reply reveals a price.

Check the full policies against completion certificates and adaptive tree
minima. Separately, minimize support for two rivals by solving the feasible
switch probabilities with up to three tickets per direction. These checks
make no inference about attainment on an infinite menu.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import lcm

from head_feedback import certificate, charge, lower, survey
from head_queries import certificates, partition, score_search

# The intervals for 16 and 19 are [15,59] and [60,236] in units of 1/330.
# Rounding across this one-unit gap would hide the third ticket.
ADJACENT = (15, 16, 19, 22)


def cap(menu):
    if not menu or any(type(v) is not int or v <= 0 for v in menu):
        raise ValueError("expected positive integer price units")
    if tuple(sorted(set(menu))) != menu:
        raise ValueError("prices must increase strictly")
    return Fraction(menu[-1], menu[0])


def coins(menu, risk):
    """A fresh ticket at each step. Switch at v with probability a(v−1)."""
    top = cap(menu)
    a = min(risk / top, 1 / (top - 1)) if top > 1 else 0
    previous = 0
    for j, v in enumerate(menu[1:], 1):
        p = a * (Fraction(v, menu[0]) - 1)
        yield p - previous, menu[j:]
        previous = p
    if previous < 1:
        yield 1 - previous, ()


def lottery(n, rivals, alpha, tickets):
    """Flatten private coins into deterministic trees before seeing either vector."""
    draws = [(alpha, (), ())]
    for order in (rivals, rivals[::-1]):
        for choices in product(tickets, repeat=len(order) - 1):
            weight = (1 - alpha) / 2
            switches = [()] * n
            for i, (p, values) in zip(order[:-1], choices, strict=True):
                switches[i] = values
                weight *= p
            draws.append((weight, order, switches))
    scale = lcm(*(w.denominator for w, _, _ in draws))
    if sum(w for w, _, _ in draws) != 1 or any(w <= 0 for w, _, _ in draws):
        raise ValueError("invalid draw probabilities")
    return [(int(w * scale), order, stops, {}) for w, order, stops in draws]


def spend(draws, lo, hi, h, scores, prices, valid):
    total = 0
    for weight, order, stops, tree in draws:
        if order:
            # The integer survey tests > 1 on the row just paid for.
            # Only that row's price enters its switch flag. Bill actual prices.
            flags = [1 + (v in s) for v, s in zip(prices, stops, strict=True)]
            path = survey(lo, hi, scores, h, order, flags)
        else:
            path = score_search(lo, hi, scores)
        total += weight * charge(tree, path, scores, prices, valid, True)
    return total


def check(rows, menu, counts, tickets=None):
    lo, hi = rows[0], rows[-1]
    h, above, rivals = partition(lo, hi)
    q, top = len(rivals), cap(menu)
    if above or q < 2 or (tickets is not None and q != 2):
        raise ValueError("wrong rival domain")
    risks = 2 * top + q - 1, 2 * (q - 1)
    d = max(risks) / Fraction(2)
    alpha = q * d / (top + q * d)
    ratio = 1 + (1 - alpha) * d
    if tickets is None:
        tickets = tuple(coins(menu, d))
    draws = lottery(len(lo), rivals, alpha, tickets)
    if q == 2 and len(draws) != 1 + 2 * len(tickets):
        raise ValueError(f"wrong number of two-rival trees at {menu}")
    bound = sum(w for w, *_ in draws) * ratio
    valid, _ = certificates(rows)
    tight = False
    for scores, prices in product(rows, product(menu, repeat=len(lo))):
        k = certificate(valid[scores], prices)
        price = spend(draws, lo, hi, h, scores, prices, valid[scores])
        if price > k * bound:
            raise ValueError(f"overspent at {scores, prices, k, price, bound}")
        tight |= price == k * bound
        counts["inputs"] += 1
    if not tight:
        raise ValueError(f"unattained ratio at {lo, hi, menu}")
    lower(rows, valid, top, (("feedback", risks, q),), counts)
    counts["policies"] += 1


def intervals(menu):
    """Hit and floor witnesses constrain the stop mass in each direction.

    In normalized prices the interval is [(v−1)/R, (2R+1)(v−1)/R].
    Scale by the product of the original endpoints for integer arithmetic.
    """
    cap(menu)
    unit, top = menu[0], menu[-1]
    return unit * top, [
        ((v - unit) * unit, (v - unit) * (2 * top + unit)) for v in menu
    ]


def greedy(menu):
    """Buy the largest ticket covering the first still unreachable lower bound."""
    total, limits = intervals(menu)
    weights = []
    paid = 0
    while paid < total:
        right = next((b for a, b in limits if a > paid), total)
        weights.append(min(right, total - paid))
        paid += weights[-1]
    sums = {0: 0}
    for i, w in enumerate(weights):
        sums.update({s + w: mask | (1 << i) for s, mask in sums.items()})
    # Prefer a sure switch whenever feasible. Other prices may need
    # different subsets of the same deterministic tickets.
    masks = []
    for a, b in limits:
        best = max((s for s in sums if a <= s <= b), default=None)
        if best is None:
            raise ValueError(f"no subset of {weights} meets {(a, b)} at {menu}")
        masks.append(sums[best])
    return tuple(
        (
            Fraction(w, total),
            tuple(v for v, m in zip(menu, masks, strict=True) if m >> i & 1),
        )
        for i, w in enumerate(weights)
    )


def small_minimum(menu):
    """Exact through three tickets, returning 4 if all such supports fail.

    Every proper nonempty subset is one ticket or its complement. For a
    feasible assignment of subsets some vertex fixes all but one weight to
    zero, one, an interval endpoint or its complement. Test those vertices
    without assuming an order of the tickets or nesting of the subsets.
    """
    total, limits = intervals(menu)
    required = [(a, b) for a, b in limits if a and b < total]
    if not required:
        return 1
    cuts = {0, total}
    for a, b in required:
        cuts.update((a, b, total - a, total - b))

    def feasible(values):
        return all(any(a <= v <= b for v in values) for a, b in required)

    if any(feasible((x, total - x)) for x in cuts):
        return 2
    for x, y in combinations_with_replacement(cuts, 2):
        z = total - x - y
        if z >= 0 and feasible((x, y, z, total - x, total - y, total - z)):
            return 3
    return 4


def support():
    menus: set[tuple[int, ...]] = {
        (u, *mid, u + d)
        for u in range(1, 5)
        for d in range(1, 6)
        for k in range(d)
        for mid in combinations(range(u + 1, u + d), k)
    }
    menus.add(ADJACENT)
    for m in (*range(1, 20), 107, 108):
        menu = tuple(range(m, 2 * m + 1))
        menus.add(menu)
        t = len(greedy(menu))
        if not 6 ** (t - 1) < 2 * m + 1 <= 6**t:
            raise ValueError(f"wrong support {1 + 2 * t} at grid {m}")
    for menu in sorted(menus):
        tickets = greedy(menu)
        t = len(tickets)
        if len({stop for _, stop in tickets}) != t or t > 4 or t != small_minimum(menu):
            raise ValueError(f"wrong ticket minimum at {menu, t}")
    return len(menus)


def controls(rows, counts):
    # Normalizing {4,5} gives R=5/4. Stopping at every nonminimum reply
    # overspends on 000. Split both directions, keeping score mass 28/38.
    scores, prices = rows[0], (5, 5, 4)
    valid = certificates(rows)[0][scores]
    old = ((1, (5,)),)
    split = ((Fraction(1, 5), (5,)), (Fraction(4, 5), ()))
    if certificate(valid, prices) != 9 or small_minimum((4, 5)) != 2:
        raise ValueError("lost the five-tree obstruction")
    budget = 9 * Fraction(111, 76)
    for tickets, want in ((old, 507), (split, 487)):
        draws = lottery(3, (1, 2), Fraction(28, 38), tickets)
        price = spend(draws, rows[0], rows[-1], 0, scores, prices, valid)
        mean = Fraction(price, sum(w for w, *_ in draws))
        if mean != Fraction(want, 38) or (mean > budget) != (tickets == old):
            raise ValueError(f"wrong spacing control {tickets, mean}")
    check(rows, (4, 5), counts, split)
    for invalid in ((), (0, 1), (1, 1), (2, 1), (True, 2)):
        try:
            cap(invalid)
        except ValueError:
            continue
        raise ValueError(f"invalid menu accepted {invalid}")
    try:
        # The last row's ceiling outranks the leader's. It cannot be
        # treated as just another middle rival in this game.
        check(tuple(product(range(2), range(2), range(2), range(3))), (4, 5), Counter())
    except ValueError as error:
        if str(error) != "wrong rival domain":
            raise
    else:
        raise ValueError("accepted a compulsory prefix")


def main():
    counts = Counter()
    binary = tuple(product((0, 1), repeat=3))
    controls(binary, counts)
    for q, menu in (
        (2, (1,)),
        (2, (4, 5, 7, 8)),
        (3, (4, 5, 6)),
        (4, (4, 5)),
        (4, (2, 3)),
        (5, (2, 3)),
    ):
        check(tuple(product((0, 1), repeat=q + 1)), menu, counts)
    # A tie with the earlier rival beats the leader's floor. A tie with
    # a later rival at its ceiling loses. Include all intermediate scores.
    check(
        tuple(product(range(-1, 2), range(3), range(-1, 3), range(3))), (4, 5), counts
    )
    for menu in ((4, 5), (1, 2, 5), (3, 4, 5, 6), ADJACENT, tuple(range(18, 37))):
        check(binary, menu, counts, greedy(menu))
    menus = support()
    if menus != 142 or counts != {
        "inputs": 65928,
        "policies": 13,
        "hit": 11,
        "miss": 3,
    }:
        raise ValueError(f"changed menu coverage {counts, menus}")
    print(
        f"Head price menus checked {counts['policies']} policies, "
        f"{counts['inputs']} score-price inputs, "
        f"{counts['hit'] + counts['miss']} adaptive tree minima "
        f"and {menus} two-rival ticket minima"
    )


if __name__ == "__main__":
    main()
