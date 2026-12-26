"""When can AND questions attain twice the mean number of exposed ones?

In the main enumeration each configuration has unit weight. Costs are totals
over that cube. The target is the vector of verdicts on the given family.
The first search asks only those questions. The second can ask any AND,
even one that distinguishes inputs with identical target verdicts.

Check both optima and every run of the proposed elimination rule on all
families through four sites, including redundant and empty masks.
The separate mixed-prior control changes the permitted questions.
"""

from functools import cache
from itertools import combinations, product

import accessible


def bound(n, masks):
    total = 0
    for x in range(1 << n):
        exposed = 0
        for m in masks:
            if x & m == m:
                exposed |= m
        total += 2 * exposed.bit_count()
    return total


@cache
def all_conjunctions(n, partition, extra_zeros=0):
    """Optimal cost and all optimal first moves given only the target fibers.

    Keep one bit per configuration. An extra AND may split a fiber, so
    every such split must be considered until one fiber contains the
    entire surviving set. Only constant questions can be pruned here.
    A mixed-prior control adds copies of the all-zero configuration.
    """
    columns = [
        sum(1 << x for x in range(1 << n) if m & x == m) for m in range(1, 1 << n)
    ]

    @cache
    def best(state):
        if any(state & cell == state for cell in partition):
            return 0
        mass = state.bit_count() + (state & 1) * extra_zeros
        return mass + min(
            best(yes) + best(state ^ yes)
            for column in columns
            if (yes := state & column) and yes != state
        )

    full = (1 << (1 << n)) - 1
    cost = best(full)
    roots = frozenset(
        m
        for m, column in enumerate(columns, 1)
        if (1 << n) + extra_zeros + best(column) + best(full ^ column) == cost
    )
    best.cache_clear()
    return cost, roots


def eligible(masks):
    """Singletons and offered pairs whose sites always occur together."""
    return frozenset(
        m
        for m in masks
        if 1 <= m.bit_count() <= 2 and all(t & m in (0, m) for t in masks)
    )


@cache
def greedy(n, masks):
    """All attainable totals. None records any choice that can get stuck."""
    if not masks:
        return frozenset({0})
    scores = set()
    for m in eligible(masks):
        k = m.bit_count()
        passed = frozenset(t & ~m for t in masks if t & ~m)
        failed = frozenset(t for t in masks if not t & m)
        # The passing branch has one assignment on m. All other assignments
        # on m take the same failing branch. Both leave n-k free bits.
        for p, f in product(greedy(n - k, passed), greedy(n - k, failed)):
            if p is None or f is None:
                scores.add(None)
            else:
                scores.add((1 << n) + p + ((1 << k) - 1) * f)
    return frozenset(scores or {None})


def check(n, masks):
    rows = accessible.fibers(masks, range(1 << n))
    offered = accessible.optimum(rows)
    # The set of all conjunctions is fixed. Only the target partition
    # matters to that search, regardless of how a family labels its fibers.
    partition = tuple(sum(1 << x for x in xs) for xs in rows.values())
    extra, roots = all_conjunctions(n, partition)
    lower = bound(n, masks)
    family = frozenset(masks) - {0}
    choices = greedy(n, family)
    if not lower <= extra <= offered:
        raise ValueError(("wrong cost order", masks, lower, extra, offered))
    if extra == lower:
        if offered != lower or choices != {lower} or roots != eligible(family):
            raise ValueError(("failed tight strategy", masks, choices, roots))
    elif choices != {None}:
        raise ValueError(("unexpected greedy success", masks, choices))
    return lower, extra, offered


def prefix_costs(weights):
    """Allow any binary question. Vary the mass of the first reply.

    One codeword per reply suffices. From any correct tree take a shortest
    path to each reply. These words are prefix-free and cost no more. With
    arbitrary questions we can ask for successive bits of that code.

    For each possible first-word length, minimize the total weighted length
    of the other words. Split the surviving replies between two nonempty
    children. One fixed reply goes left by symmetry.
    """

    @cache
    def solve(state):
        if state.bit_count() == 1:
            return {0: 0}
        mass = sum(w for i, w in enumerate(weights, 1) if state & (1 << i))
        best = {}
        right = choices = state & (state - 1)
        while right:
            for a, u in solve(state ^ right).items():
                for b, v in solve(right).items():
                    depth = a + b + (state & 1)
                    cost = mass + u + v
                    best[depth] = min(cost, best.get(depth, cost))
            right = (right - 1) & choices
        return best

    return solve((1 << (1 + len(weights))) - 1)


def mixed_prior():
    """Return (fixed coordinates, best AND cost, best arbitrary cost) at the tie."""
    masks = (1, 2, 4 | 8)
    rows = accessible.fibers(masks, range(16))
    partition = tuple(sum(1 << x for x in xs) for xs in rows.values())
    heavy = rows.pop((False, False, False))
    if len(heavy) != 3 or 0 not in heavy or accessible.private(masks):
        raise ValueError("expected two private sites and three all-fail inputs")
    costs = prefix_costs(tuple(map(len, rows.values())))
    if costs != dict(enumerate((47, 40, 37, 36, 35, 36, 40), 1)):
        raise ValueError(f"wrong prefix costs by depth: {costs}")
    # Add copies of the all-clamped layer. Check both sides of the point
    # where arbitrary questions attain the mean fixed-coordinate count.
    results = {}
    for mass in (3, 11, 13, 15):
        zeros = mass - 3
        weighted = accessible.fibers(masks, [*range(16), *([0] * zeros)])
        fixed = sum(
            len(xs) * sum(v.bit_count() for v in accessible.fixed(4, xs))
            for xs in weighted.values()
        )
        positive, _ = all_conjunctions(4, partition, zeros)
        arbitrary = min(d * mass + c for d, c in costs.items())
        results[mass] = fixed, positive, arbitrary
        if positive != accessible.optimum(weighted) or results[mass] != (
            34 + 2 * mass,
            39 + 3 * mass,
            min(40 + 2 * mass, 47 + mass),
        ):
            raise ValueError(f"wrong mixed prior at mass {mass}: {results[mass]}")
    return results[13]


def controls():
    a, b, c, d = 1, 2, 4, 8
    cases = [
        # Fail a and bc becomes a twin pair. Pass a and b becomes a singleton.
        (3, (a, a | b, b | c), (18, 18, 18)),
        # Either pair can go first. All three ways to fail still require
        # the other question.
        (4, (a | b, c | d), (32, 32, 32)),
        # A valid first move can leave an impossible branch. Fail a here.
        (4, (a, a | b, b | c, b | d), (46, 48, 48)),
        # Two overlapping pairs are not twins. Three identical incidence
        # columns also cannot be treated as an eligible pair.
        (3, (a | b, a | c), (14, 16, 16)),
        (3, (a | b | c,), (6, 8, 8)),
        # Extra questions can help without attaining the bound. Ask a
        # first in the triangle, and ab first for the two triples.
        (3, (a | b, a | c, b | c), (18, 20, 21)),
        (4, (a | b | c, a | b | d), (20, 24, 32)),
    ]
    for n, masks, expected in cases:
        if check(n, masks) != expected:
            raise ValueError(("wrong control", masks, expected))
    # With full support but a prior favoring one, even a singleton loses
    # the proposed lower bound. One question costs three, while 2 sum |U| is four.
    biased = accessible.fibers((a,), [0, a, a])
    if accessible.optimum(biased) != 3 or 2 * len(biased[(True,)]) != 4:
        raise ValueError("missed the biased-prior counterexample")


def exhaustive():
    families = equal = improved = 0
    for n in range(5):
        start = families
        for k in range((1 << n) + 1):
            for masks in combinations(range(1 << n), k):
                lower, extra, offered = check(n, masks)
                families += 1
                equal += extra == lower
                improved += extra < offered
        if families - start != 1 << (1 << n):
            raise ValueError("missing families")
        greedy.cache_clear()
        all_conjunctions.cache_clear()
    return families, equal, improved


if __name__ == "__main__":
    controls()
    fixed, positive, arbitrary = mixed_prior()
    print(
        f"Mixed prior mass=26 fixed={fixed} conjunctions={positive} "
        f"arbitrary={arbitrary} depths=7"
    )
    families, equal, improved = exhaustive()
    print(
        f"Positive masks sites=0..4 families={families} equal={equal} "
        f"strict={families - equal} improved={improved}"
    )
