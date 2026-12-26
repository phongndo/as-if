"""What do verdicts identify? Exact finite calculations for GuardTests.

A mask contains all sites that would fail on one input. A configuration
waives a set of sites. A probe passes when its complete mask is waived.
Masks and waiver sets are integers, with one bit per site. A batch reports
one verdict for each of several probes at the cost of one position.
"""

from functools import cache, reduce
from itertools import combinations
from math import prod
from operator import or_


def union(sets):
    return reduce(or_, sets, 0)


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def subset(s, t):
    return s & ~t == 0


def private(masks):
    """Every nonzero return supplies a site witnessing necessity."""
    family = set(masks)
    return {m: m & ~union(t for t in family if t != m and subset(t, m)) for m in family}


def essential(masks):
    return {m for m, sites in private(masks).items() if sites}


def components(masks):
    """Families on disjoint sites contribute multiplicatively."""
    remaining = set(masks)
    while remaining:
        part = {remaining.pop()}
        while remaining:
            touched = union(part)
            more = {m for m in remaining if m & touched}
            if not more:
                break
            part |= more
            remaining -= more
        yield part


def unions(masks):
    result = {0}
    for mask in masks:
        result |= {m | mask for m in result}
    return result


def messages(masks):
    return prod(len(unions(part)) for part in components(essential(masks)))


def support(masks, waived):
    return union(m for m in masks if subset(m, waived))


def minimal(family):
    return {m for m in family if not any(t != m and subset(t, m) for t in family)}


def demands(masks, target=None):
    """For each mask, what obligations can a probe with this mask meet?

    With a target, accepted tests have to cover the exposed sites. The
    other obligations are the minimal nonempty mask remainders after
    removing these sites. Without a target, hit every essential mask.
    """
    family = set(masks)
    if target is None:
        basis = essential(family)
        return {m: {m} if m in basis else set() for m in family}
    visible = support(family, target)
    rejected = minimal({m & ~visible for m in family} - {0})
    return {
        m: set(bits(m)) if subset(m, visible) else {m & ~visible} & rejected
        for m in family
    }


def choices(batches, target=None):
    """Return each batch's obligations. Repeating a mask in a batch counts once."""
    req = demands({m for row in batches.values() for m in row}, target)
    return {x: set().union(*(req[m] for m in row)) for x, row in batches.items()}


def minimum(requests):
    """Solve the finite set cover problem and return actual input positions.

    Retain one representative per set of hits, discard dominated choices
    and branch on the uncovered obligation with fewest remaining options.
    """
    obligations = sorted(set().union(*requests.values()))
    index = {r: 1 << i for i, r in enumerate(obligations)}
    owner = {}
    for x in sorted(requests):
        owner.setdefault(union(index[i] for i in requests[x]), x)
    candidates = sorted(
        m for m in owner if not any(m != t and subset(m, t) for t in owner)
    )
    options = [(bit, [m for m in candidates if m & bit]) for bit in index.values()]
    options.sort(key=lambda pair: len(pair[1]))

    @cache
    def choose(left):
        if not left:
            return ()
        row = next(row for bit, row in options if bit & left)
        return min(
            ((owner[m], *choose(left & ~m)) for m in row),
            key=lambda p: (len(p), p),
        )

    return choose((1 << len(index)) - 1)


def incompatible(requests, count):
    """Find a matching lower bound, if one exists.

    No position can discharge two of the returned obligations. A gap
    means that this simple packing argument did not certify the optimum.
    """
    universe = set().union(*requests.values())
    conflict = {i: set() for i in universe}
    for row in requests.values():
        for i in row:
            conflict[i].update(row)

    def find(left, n):
        if not n:
            return ()
        while len(left) >= n:
            i = min(left, key=lambda j: (len(conflict[j] & left), j))
            rest = find(left - conflict[i], n - 1)
            if rest is not None:
                return (i, *rest)
            left = left - {i}
        return None

    return find(universe, count)


def subsets(items):
    items = tuple(items)
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def literal(batches, target=None):
    """Independent small-instance check by comparing all answer strings."""
    words = sorted(batches)
    result = [
        tuple(tuple(not (m & ~s) for m in batches[w]) for w in words) for s in range(8)
    ]
    answers = set(result)
    pairs = (
        list(combinations(answers, 2))
        if target is None
        else [(result[target], b) for b in answers if b != result[target]]
    )
    tests = {
        sum(1 << i for i, (a, b) in enumerate(zip(u, v, strict=True)) if a != b)
        for u, v in pairs
    }
    return len(answers), tests


def controls():
    """Same inputs, different observers. The costs must separate."""
    a, b, c = 1, 2, 4
    chain = {0: (a,), 1: (a | b,)}
    together = {0: (a, a | b)}
    joined = {0: (a | b,)}
    if (
        messages([a, a | b]) != 3
        or len(minimum(choices(chain))) != 2
        or minimum(choices(chain, target=a | b)) != (1,)
        or minimum(choices(chain, target=0)) != (0,)
        or len(minimum(choices(chain, target=a))) != 2
        or minimum(choices(together)) != (0,)
        or messages(joined[0]) != 2
    ):
        raise ValueError("confused a fixed certificate, a batch and a conjunction")
    if essential([a, b, a | b]) != {a, b}:
        raise ValueError("required a redundant mask")
    if messages([a, a | b, c]) != 6:
        raise ValueError("overcounted indistinguishable configurations")
    # A feasible packing need not have the cover number. Each pair
    # clashes, yet two actual tests are needed to expose all sites.
    triangle = {0: (a, b), 1: (a, c), 2: (b, c)}
    req = choices(triangle)
    if len(minimum(req)) != 2 or incompatible(req, 2) is not None:
        raise ValueError("used an unattainable packing bound")
    # Restricting the possible waivers to 0 and a|b breaks necessity.
    # Either probe alone now distinguishes the two states.
    for (m,) in chain.values():
        if subset(m, 0) == subset(m, a | b):
            raise ValueError("missed the restricted-state counterexample")


def exhaustive():
    """Check all families over three sites, including the empty one."""
    families = suites = 0
    for masks in subsets(range(8)):
        families += 1
        individual = {m: (m,) for m in masks}
        # The same site can have several readings at one position.
        paired = {i: masks[i : i + 2] for i in range(0, len(masks), 2)}
        for batches in (individual, paired):
            words = sorted(batches)
            for target in (None, *range(8)):
                classes, tests = literal(batches, target)
                if classes != messages(masks):
                    raise ValueError("wrong number of verdict functions")
                requests = choices(batches, target)
                obligations = set().union(*requests.values())
                predicted = {
                    sum(1 << i for i, w in enumerate(words) if key in requests[w])
                    for key in obligations
                }
                if minimal(tests) != minimal(predicted):
                    raise ValueError("wrong distance requirements")
                best = minimum(requests)
                for sample in subsets(range(len(words))):
                    suites += 1
                    chosen = sum(1 << i for i in sample)
                    exact = all(chosen & different for different in tests)
                    hit = set().union(*(requests[words[i]] for i in sample))
                    if (
                        exact != (hit == obligations)
                        or exact
                        and len(sample) < len(best)
                    ):
                        raise ValueError("wrong coverage or suboptimal suite")
                if set().union(*(requests[x] for x in best)) != obligations:
                    raise ValueError("incomplete solution")
                lower = incompatible(requests, len(best))
                if lower is not None and (
                    len(set(lower)) != len(best)
                    or not set(lower) <= obligations
                    or any(len(set(lower) & row) > 1 for row in requests.values())
                ):
                    raise ValueError("invalid lower bound")
    return families, suites


if __name__ == "__main__":
    controls()
    n, k = exhaustive()
    print(
        f"Shift guards checked {n} mask families, {k} fixed suites against literal verdicts"
    )
