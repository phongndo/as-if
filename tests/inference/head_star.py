"""Probe one minimum-weight vertex of a single reduced hyperedge.

Compare the two BestVC choices of Bampis et al. (arXiv:2107.00572, §4)
and two resumed surveys. Costs are means over exact piecewise uniform laws
on open intervals. Certificates must work over the entire Cartesian box.
This is a finite check of examples and counterexamples, without model data.
"""

from fractions import Fraction
from itertools import combinations, product
from math import prod

from head_queries import optimal_costs, score_search
from head_resume import resume_paths
from head_survey import survey


def certificates(lo, hi, x):
    """Try each probe subset and every corner of its remaining intervals.

    If any completion changes the winner, lowering the winner and raising
    its competitor as far as possible still changes it. The grid extremes
    sit just inside the open endpoints, beyond every sampled interior value.
    """
    w = x.index(max(x))
    valid = set()
    for size in range(len(x) + 1):
        for seen in combinations(range(len(x)), size):
            choices = [(v,) if i in seen else (lo[i], hi[i]) for i, v in enumerate(x)]
            if all(y.index(max(y)) == w for y in product(*choices)):
                valid.add(seen)
    return valid


def traces(lo, hi, x):
    """Negation turns the minimum into the first maximum for our simulators."""
    order = tuple(range(1, len(x)))
    a = score_search(lo, hi, x)
    # The other cover queries *all* rivals, then the leader only if needed.
    if max(x[1:]) > lo[0]:
        r = x.index(max(x)), order + (0,)
    else:
        r = 0, order
    left = survey(lo, hi, x, 0, (), order)
    right = survey(lo, hi, x, 0, (), order[::-1])
    if resume_paths(lo, hi, x) != (0, len(order), a, left, right):
        raise ValueError("endpoint formula disagrees with adaptive traces")
    return a, r, left, right


def cells(lower):
    """All endpoint cells, identified by their left endpoints in half units.

    The leader is in (0,2). Rivals are in (1,3) or (1.5,3). Only endpoint
    comparisons affect probe counts. For every possible winning label in
    the first occupied band check a distinct-valued representative. Exact
    endpoints and ties have probability zero under the laws tested.
    """
    n = len(lower)
    upper = (4,) + (6,) * (n - 1)
    cuts = sorted(set(lower + upper))
    bands = [[c for c in cuts if a <= c < b] for a, b in zip(lower, upper, strict=True)]
    scale = n + 4
    lo = tuple(1 - scale * b for b in upper)
    hi = tuple(-1 - scale * a for a in lower)
    costs = {}
    checks = 0
    for cell in product(*bands):
        for winner, band in enumerate(cell):
            if band != min(cell):
                continue
            x = tuple(
                -scale * c - (2 if i == winner else 3 + i) for i, c in enumerate(cell)
            )
            paths = traces(lo, hi, x)
            valid = certificates(lo, hi, x)
            if any(
                w != winner or tuple(sorted(path)) not in valid for w, path in paths
            ):
                raise ValueError(f"uncertified query path on {cell}, winner {winner}")
            value = (min(map(len, valid)), *(len(path) for _, path in paths))
            if costs.setdefault(cell, value) != value:
                raise ValueError(f"cost depends on the ordering within {cell}")
            checks += 1
        k, a, r, left, right = costs[cell]
        weak, high = min(cell[1:]) >= 4, cell[0] >= max(lower)
        if a != k + int(high and weak) or r != n - int(weak) or max(left, right) > r:
            raise ValueError(f"wrong cover comparison at {cell}")
        q = n - 1
        risk = max(2 * (q - 1), q + 1)
        if q * risk * a + left + right > (q * risk + 2 + risk) * k:
            raise ValueError(f"wrong three-tree pointwise bound at {cell}")
    return costs, checks


def independent(*marginals):
    law = {}
    for row in product(*(m.items() for m in marginals)):
        cell, probabilities = zip(*row, strict=True)
        law[cell] = prod(probabilities)
    return law


def mean(costs, law):
    if costs.keys() != law.keys() or min(law.values()) <= 0 or sum(law.values()) != 1:
        raise ValueError("law loses support or mass")
    return tuple(sum(law[x] * row[j] for x, row in costs.items()) for j in range(5))


def bound(q):
    return Fraction(q**2, q**2 - q + 1)


def check_product(costs, high, strong):
    """Independent probabilities of a leader above 1 and rivals below 2."""
    q = len(strong)
    law = independent({0: 1 - high, 2: high}, *({2: p, 4: 1 - p} for p in strong))
    k, a, r, left, right = mean(costs, law)
    f = prod(1 - p for p in strong)
    if (a, r, k) != (1 + q * high, q + 1 - f, 1 + q * high - high * f):
        raise ValueError("wrong homogeneous cover costs")
    for order, actual in ((strong, left), (strong[::-1], right)):
        # If the leader is below 1, the extra probes before resuming are
        # counted by the probabilities that every preceding rival was weak.
        prefix = sum(prod(1 - p for p in order[:j]) for j in range(q))
        if actual != a - f + (1 - high) * prefix:
            raise ValueError("wrong expected prefix cost")
    if min(a, r) > bound(q) * k or min(a, left, right) > min(a, r):
        raise ValueError(f"failed independent bound at {high, strong}")
    return k, a, r, left, right


def lower_family(costs, q):
    """Approach Theorem 4.3 while keeping full interval support."""
    # Condition on fixed weak rival replies. In quarter units use one
    # representative per band. Allow all alternative completions, including
    # zero-weight strong rivals. Minimize over every adaptive tree on this
    # restricted domain. The two weighted paths have conditional mean q.
    rows = tuple(product((-1, -7), *[(-5, -9)] * q))
    weights = {(-1,) + (-9,) * q: 1, (-7,) + (-9,) * q: q - 1}
    if optimal_costs(rows, weights)[1] != q**2:
        raise ValueError(f"lost the conditional decision-tree lower bound for {q}")
    previous = Fraction(1)
    for denominator in (4, 16, 256, 65536):
        eps = Fraction(1, denominator)
        high = Fraction(q - 1, q)
        k, a, r, left, right = check_product(costs, high, (eps,) * q)
        ratio = min(a, r, left, right) / k
        if not previous < ratio < bound(q) or ratio != q / (q - high * (1 - eps) ** q):
            raise ValueError(f"lost the lower family at {q, eps}")
        previous = ratio


def smooth(masses, noise):
    """Mix in a full-support product law so every rectangle remains possible."""
    return {cell: (4095 * masses.get(cell, 0) + p) / 4096 for cell, p in noise.items()}


def dependence(costs, q):
    """The old two covers can lose the product-law bound on correlated draws."""
    half = Fraction(1, 2)
    noise = independent({0: half, 2: half}, *[{2: half, 4: half}] * q)
    masses = {(2,) + (4,) * q: Fraction(q, q + 1), (0,) + (2,) * q: Fraction(1, q + 1)}
    k, a, r, left, right = mean(costs, smooth(masses, noise))
    if not bound(q) < min(a, r) / k < 1 + Fraction(q, q**2 + 1):
        raise ValueError(f"lost dependence counterexample for {q}")
    if q >= 3 and min(a, left, right) > bound(q) * k:
        raise ValueError("resumed surveys lost the joint-law guarantee")


def cutoff(costs, unequal, c):
    """q=3. Keep Pr(high | some strong)=c even after adding product noise."""
    half, third = Fraction(1, 2), Fraction(1, 3)
    if unequal:
        high = 3
        noise = independent(
            {0: (1 - c) / 2, 2: (1 - c) / 2, 3: c},
            {2: third, 3: third, 4: third},
            {3: half, 4: half},
            {3: half, 4: half},
        )
    else:
        high = 2
        noise = independent({0: 1 - c, 2: c}, *[{2: half, 4: half}] * 3)
    # Equalize the two cover costs before smoothing. A high leader with
    # a strong first rival needs 2 probes here, or 4 for equal lower ends.
    d = Fraction(1, 6)
    v = d * c
    t = (2 + d - (1 if unequal else 3) * v) / 3
    masses = {
        (high, 4, 4, 4): t,
        (0, 4, 4, 4): 1 - d - t,
        (high, 2, 4, 4): v,
        (0, 2, 4, 4): d - v,
    }
    law = smooth(masses, noise)
    strong = {x: p for x, p in law.items() if min(x[1:]) < 4}
    if sum(p for x, p in strong.items() if x[0] == high) != c * sum(strong.values()):
        raise ValueError("changed conditional probability")
    k, a, r, _, _ = mean(costs, law)
    threshold = third if unequal else third**2
    if (min(a, r) <= bound(3) * k) != (c >= threshold):
        raise ValueError(f"wrong conditional counterexample at {unequal, c}")


def controls(costs):
    # With q=2, the three-tree pointwise formula for q>=3 would charge
    # (4+2+3)/6 = 3/2 for a one-probe certificate, exceeding 4/3.
    if costs[0, 2, 4] != (1, 1, 3, 2, 3):
        raise ValueError("lost the two-rival obstruction")
    # A valid early exit can silently turn the all-rivals cover into the
    # forward survey. The expected cover costs must detect this substitution.
    bad = {
        cell: (k, a, left, left, right)
        for cell, (k, a, _, left, right) in costs.items()
    }
    half = Fraction(1, 2)
    try:
        check_product(bad, half, (half, half))
    except ValueError as exc:
        if "wrong homogeneous cover costs" not in str(exc):
            raise
    else:
        raise ValueError("accepted a resumed survey in place of the rival cover")

    # Three parts on a high leader with both rivals weak, one on each
    # low leader with just one strong rival. Other completions still
    # constrain which stopping decisions are sound.
    rows = tuple(product((-1, -7), (-5, -9), (-5, -9)))
    weights = {(-7, -9, -9): 3, (-1, -5, -9): 1, (-1, -9, -5): 1}
    if optimal_costs(rows, weights)[1] != 11:
        raise ValueError("lost the 11/8 dependent two-rival lower bound")


def conditional(costs, q, r):
    """Recover the exact two-cover ratio for a fixed conditional probability.

    r rivals share the least rival floor. Group the cells by a high leader
    and at least one strong rival. Within each group the lowest certificate
    price is worst for both cover ratios. Read the minima from the enumeration.
    The possible event masses form a triangle. Split it where the two cover
    costs coincide and optimize the linear fractions on the vertices.
    """
    groups = {}
    for cell, (k, a, b, _, _) in costs.items():
        key = cell[0] >= (2 if r == q else 3), min(cell[1:]) < 4
        groups[key] = min(groups.get(key, (k, a, b)), (k, a, b))
    if {key: x[0] for key, x in groups.items()} != {
        (False, False): 1,
        (False, True): 1,
        (True, False): q,
        (True, True): r + 1,
    }:
        raise ValueError("unexpected cheapest certificate on an event")

    def costs_at(t, d, c):
        masses = 1 - t - d, d * (1 - c), t, d * c
        triples = [groups[key] for key in sorted(groups)]
        return tuple(
            sum(m * v for m, v in zip(masses, column, strict=True))
            for column in zip(*triples, strict=True)
        )

    cuts = (Fraction(1, 2 * q * r), Fraction(1, q * r), Fraction(3, 4))
    for c in cuts:
        corners = [costs_at(1, 0, c), costs_at(0, 1, c), costs_at(0, 0, c)]
        vertices = corners.copy()
        for x, y in combinations(corners, 2):
            dx, dy = x[1] - x[2], y[1] - y[2]
            if dx * dy < 0:
                slope = Fraction(dx, dx - dy)
                vertices.append(
                    tuple(a + slope * (b - a) for a, b in zip(x, y, strict=True))
                )
        ratio = max(Fraction(min(a, b), k) for k, a, b in vertices)
        s = r * c
        predicted = 1 + (q - s) / (q**2 + 1 - (q - 1) * s)
        if ratio != max(bound(q), predicted) or (ratio > bound(q)) != (q * s < 1):
            raise ValueError(f"wrong conditional optimum for {q, r, c}")
    return len(cuts)


def main():
    grid = tuple(Fraction(i, 4) for i in range(1, 4))
    count = samples = laws = optima = 0
    for q in range(2, 6):
        costs, checks = cells((0,) + (2,) * q)
        count += len(costs)
        samples += checks
        for high, *strong in product(grid, repeat=q + 1):
            check_product(costs, high, strong)
            laws += 1
        lower_family(costs, q)
        dependence(costs, q)
        optima += conditional(costs, q, q)
        for r in range(1, q):
            mixed, n = cells((0,) + (2,) * r + (3,) * (q - r))
            count += len(mixed)
            samples += n
            optima += conditional(mixed, q, r)
            if (q, r) == (3, 1):
                cutoff(mixed, True, Fraction(1, 4))
                cutoff(mixed, True, Fraction(1, 3))
        if q == 2:
            controls(costs)
        if q == 3:
            _, a, r, left, right = check_product(
                costs, Fraction(47, 48), (Fraction(1, 2),) * 3
            )
            if (a, r, left, right) != (
                Fraction(63, 16),
                Fraction(31, 8),
                Fraction(739, 192),
                Fraction(739, 192),
            ):
                raise ValueError("lost the strict 5/192 saving")
            cutoff(costs, False, Fraction(1, 10))
            cutoff(costs, False, Fraction(1, 9))
            cutoff(costs, False, Fraction(1, 4))
    coverage = count, samples, laws, optima
    if coverage != (1740, 2952, 1080, 42):
        raise ValueError(f"changed star coverage {coverage}")
    print(
        "Head star checked 1740 cells, 2952 winner cases, 1080 product laws on the grid,"
        " q=2..5 lower families, 5/192 saving, 5 conditional tests and 42 optima"
    )


if __name__ == "__main__":
    main()
