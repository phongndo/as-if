"""When does adaptive identification cost exactly the fixed coordinates?

Each site is independently waived with probability 1/2. A mask passes
when every site it mentions is waived. A correct leaf must determine all
these verdicts on every configuration, including the answers not queried.
Costs below are sums of path lengths over configurations, so divide by
2**n for a mean. K counts coordinates fixed to either value by the entire
answer vector.

Enumerate every family through four sites. Keep redundant questions and
the constant empty mask. The optimizer receives only literal answer rows
and their multiplicities. It has no access to masks or the proposed bound.
"""

from collections import defaultdict
from functools import cache
from itertools import combinations


def fibers(masks, configurations):
    rows = defaultdict(list)
    for x in configurations:
        rows[tuple(x & m == m for m in masks)].append(x)
    return rows


def optimum(rows):
    """One bit per distinct reply. Try every nonconstant split at each node."""
    weights = tuple(map(len, rows.values()))
    columns = [
        sum(1 << i for i, yes in enumerate(column) if yes)
        for column in zip(*rows, strict=True)
    ]

    @cache
    def best(state):
        if state.bit_count() == 1:
            return weights[state.bit_length() - 1], 0
        result = None
        for column in columns:
            yes = state & column
            if not yes or yes == state:
                continue
            a, left = best(state ^ yes)
            b, right = best(yes)
            cost = a + b + left + right
            if result is None or cost < result[1]:
                result = a + b, cost
        if result is None:
            raise ValueError("distinct replies with no separating question")
        return result

    mass, total = best((1 << len(rows)) - 1)
    best.cache_clear()
    if mass != sum(weights):
        raise ValueError("lost a configuration")
    return total


def fixed(n, xs):
    yes = no = (1 << n) - 1
    for x in xs:
        yes &= x
        no &= ~x
    return yes, no


def closure(masks):
    feasible = {0}
    for m in masks:
        feasible |= {s | m for s in feasible}
    return feasible


def private(masks):
    """Each mask minimal for some site must be minimal for just one."""
    for m in masks:
        sites = m
        for t in masks:
            if t != m and t & m == t:
                sites &= ~t
        if sites.bit_count() > 1:
            return False
    return True


def scan(masks, reply):
    """In subset order, omit known questions. Each fresh test reveals one site."""
    yes = no = 0
    for i, m in enumerate(masks):
        new = m & ~yes
        if m & no or not new:
            continue
        if new.bit_count() != 1:
            raise ValueError("query needs multiple unknown sites")
        if reply[i]:
            yes |= new
        else:
            no |= new
    return yes, no


def check(n, masks):
    # Integer order extends strict inclusion, as required by the scan.
    masks = tuple(sorted(masks))
    feasible = closure(masks)
    accessible = all(
        any(s & (1 << i) and (s ^ (1 << i)) in feasible for i in range(n))
        for s in feasible
        if s
    )
    rows = fibers(masks, range(1 << n))
    if len(rows) != len(feasible):
        raise ValueError("answer classes disagree with feasible unions")
    total = optimum(rows)
    lower = 0
    rectangular = True
    for reply, xs in rows.items():
        yes, no = fixed(n, xs)
        k = (yes | no).bit_count()
        lower += len(xs) * k
        # All members already lie in the subcube defined by the fixed bits.
        rectangular &= len(xs) == 1 << (n - k)
        if accessible and scan(masks, reply) != (yes, no):
            raise ValueError(("failed to recover the fixed sites", masks, xs))
    if total < lower or not (
        (total == lower) == rectangular == accessible == private(masks)
    ):
        raise ValueError((n, masks, total, lower, rectangular, accessible))
    return total, lower, frozenset(feasible)


def controls():
    a, b, c = 1, 2, 4
    # Even a power-of-two size for every fiber does not suffice. The four
    # configurations failing every pair are the empty set and three singletons.
    pairs = (a | b, a | c, b | c)
    sizes = sorted(map(len, fibers(pairs, range(8)).values()))
    if sizes != [1, 1, 1, 1, 4] or check(3, pairs)[:2] != (21, 12):
        raise ValueError("mistook a four-element fiber for a square")
    # Checking just globally minimal masks misses the two private sites of abc.
    if private((a, a | b | c)) or check(3, (a, a | b | c))[:2] != (12, 10):
        raise ValueError("missed a nonminimal obstruction")
    # Both ac and bc introduce c. Poset ideals would contain their intersection.
    cost, bound, feasible = check(3, (a | c, b | c, a, b))
    if cost != bound or cost != 22 or feasible != set(range(8)) - {c}:
        raise ValueError("incorrectly required a unique prerequisite set")
    # Keep full support but give the all-pass configuration triple mass.
    # Testing ab first can save a question on precisely that configuration.
    weighted = fibers((a, a | b), [0, a, b, a | b, a | b, a | b])
    bound = sum(
        len(xs) * sum(v.bit_count() for v in fixed(2, xs)) for xs in weighted.values()
    )
    if optimum(weighted) != 9 or bound != 10:
        raise ValueError("extended the uniform bound to a biased distribution")


def exhaustive():
    families = equal = closures = 0
    for n in range(5):
        seen = set()
        start = families
        for k in range((1 << n) + 1):
            for masks in combinations(range(1 << n), k):
                total, bound, feasible = check(n, masks)
                families += 1
                equal += total == bound
                seen.add(feasible)
        if families - start != 1 << (1 << n):
            raise ValueError("incomplete mask family enumeration")
        closures += len(seen)
    return families, closures, equal


if __name__ == "__main__":
    controls()
    families, closures, equal = exhaustive()
    print(
        f"Accessible masks sites=0..4 families={families} closures={closures} "
        f"equal={equal} strict={families - equal}"
    )
