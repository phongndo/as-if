"""Search for violations of the exponential query bound on three Boolean sites.

A partition of the eight configurations describes an arbitrary deterministic
observation, including ones with no guard representation. Optimize *against*
the bound over all identifying trees using positive conjunction queries.
Scale the mass by 2^7. Each useful split loses a configuration on both
children, so exact halving suffices.
"""

from collections.abc import Iterator

BITS = 3
SIZE = 1 << BITS
ALL = (1 << SIZE) - 1
SCALE = 1 << (SIZE - 1)


def partitions(word=0, classes=()) -> Iterator[tuple[int, ...]]:
    """Introduce classes by first occurrence. A class is a set of configurations."""
    if word == SIZE:
        yield classes
        return
    bit = 1 << word
    for j, group in enumerate(classes):
        yield from partitions(word + 1, (*classes[:j], group | bit, *classes[j + 1 :]))
    yield from partitions(word + 1, (*classes, bit))


def members(group):
    return [x for x in range(SIZE) if group & (1 << x)]


def build():
    predicates = [
        sum(1 << x for x in range(SIZE) if x & query == query)
        for query in range(1, SIZE)
    ]
    # Topological order by binary representation of the remaining set.
    splits = [[] for _ in range(ALL + 1)]
    for s in range(1, ALL + 1):
        splits[s] = [(s & q, s & ~q) for q in predicates if s & q and s & ~q]
    return splits


def powers(partition):
    """Count coordinates actually determined by each class, not its size."""
    result = [0] * SIZE
    for group in partition:
        points = members(group)
        k = sum(len({x >> i & 1 for x in points}) == 1 for i in range(BITS))
        for x in points:
            result[x] = 1 << k
    return result


def worst(partition, splits, free):
    possible = [0] * (ALL + 1)
    # Amount at depth zero for a correct leaf. Costs at the children
    # receive a factor 1/2, so splitting a valid leaf never increases it.
    fixed = powers(partition)
    for group in partition:
        s = group
        while s:
            possible[s] = sum(fixed[x] * SCALE for x in members(s) if not x & ~free)
            s = (s - 1) & group
    for s, choices in enumerate(splits):
        if choices:
            best = max(possible[a] + possible[b] for a, b in choices)
            if best % 2:
                raise ValueError("insufficient precision for this tree")
            possible[s] = max(possible[s], best // 2)
    return possible[ALL]


def minimum(weights, *, all_zero=False):
    """Price every useful first question for exact identification."""
    best = [0] * (ALL + 1)
    for s, choices in enumerate(build()):
        if s.bit_count() < 2:
            continue
        if all_zero and s & 1:
            choices.append((1, s & ~1))
        visits = sum(weights[x] for x in members(s))
        best[s] = visits + min(best[a] + best[b] for a, b in choices)
    return best[ALL]


def challenge():
    # Sensitivity can replace the determined count in a *linear* mean
    # lower bound for fair bits. Its exponential moment may exceed one.
    truth = [x == 3 for x in range(4)]
    changes = [sum(truth[x] != truth[x ^ i] for i in (1, 2)) for x in range(4)]
    if sum(changes) != 4 or sum(1 << k for k in changes) != 9:
        raise ValueError("a pair should refute the exponential sensitivity bound")

    # All policies must still be distinguished when only zero has mass.
    splits = build()
    exact = tuple(1 << x for x in range(SIZE))
    if worst(exact, splits, 0) != SCALE:
        raise ValueError("a forced bit escaped")
    # Give the tree one more question, 'are all bits false?'. This test
    # has the wrong polarity. It can identify the all-false word at once.
    unfair = [choices.copy() for choices in splits]
    unfair[ALL].append((1, ALL - 1))
    if worst(exact, unfair, 0) != 4 * SCALE:
        raise ValueError("negative conjunction failed to break the bound")

    # Full support in each case. Cross-check the optimum with explicit
    # strategies. A final bit is sometimes known from a failed conjunction.
    for weights, target, total in (
        # Independent p=1/4, with a negative rather than positive test.
        ([3 ** (3 - x.bit_count()) for x in range(8)], 0, 166),
        # Every marginal is fair. Three quarters of the time, copy one
        # fair coin to all sites. Otherwise take independent fair coins.
        ([13, 1, 1, 1, 1, 1, 1, 13], 7, 85),
    ):
        if target == 0:
            # All zero? Otherwise read two bits. If both are zero we are done.
            costs = [1 if x == 0 else 3 if x == 4 else 4 for x in range(SIZE)]
            if minimum(weights) != 192:
                raise ValueError("conjunction-only optimum changed")
        else:
            # Read the low bit. On zero read both others. On one, test
            # their conjunction, then read as many as are still unknown.
            costs = [3, 4, 3, 3, 3, 4, 3, 2]
        cost = sum(n * c for n, c in zip(weights, costs, strict=True))
        if (
            cost != total
            or cost >= 3 * sum(weights)
            or minimum(weights, all_zero=target == 0) != cost
        ):
            raise ValueError("counterexample disappeared")
        if target == 7 and any(
            sum(n for x, n in enumerate(weights) if x >> i & 1) != 16 for i in range(3)
        ):
            raise ValueError("biased marginal")


def main():
    challenge()
    splits = build()
    seen = set()
    tight = 0
    for partition in partitions():
        if (
            partition in seen
            or sum(partition) != ALL
            or sum(s.bit_count() for s in partition) != SIZE
        ):
            raise ValueError("missing or duplicate configuration")
        seen.add(partition)
        for free in range(SIZE):
            mass = worst(partition, splits, free)
            cap = SCALE << free.bit_count()
            if mass > cap:
                raise ValueError((partition, free, mass, cap))
            tight += int(mass == cap)
    if len(seen) != 4140:
        raise ValueError("incomplete partition enumeration")
    print(
        f"Conjunction bound observations={len(seen)} layers={SIZE} tight={tight} controls=4"
    )


if __name__ == "__main__":
    main()
