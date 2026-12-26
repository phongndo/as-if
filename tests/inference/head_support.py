"""Exact small checks for support and equal-weight winner searches.

Support counts distinct policies with positive mass. The allowance family
below can decrease with certificate length even though the total allowed
cost increases. The equal-ticket comparison separately minimizes the usual
relative factor when every policy weight must be a multiple of 1/N.
"""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product

from head_frontier import profiles
from head_queries import score_search
from head_survey import survey


def family(q):
    """Integer budget numerators and a distribution over q+1 policies.

    The box is [0,1]^(q+1) with lower leader 0. Labels q−1,q form a pair
    placed just before one earlier label or at the end in either orientation.
    None denotes the ordinary score search. Weights sum to the denominator.
    """
    d = 2 ** (q + 1)
    b = 2 * q * d
    f = [0] * (q + 2)
    f[q] = 2 * (q - 1) * d
    labels = tuple(range(1, q + 1))
    policies = {None: f[q]}
    for i in range(1, q - 1):
        f[i + 1] = 2 * (2**i - 1)
        order = (*labels[: i - 1], q - 1, q, *labels[i - 1 : -2])
        policies[order] = 2 ** (i - 1)
    policies[(*labels[:-2], q, q - 1)] = d
    policies[labels] = b - sum(policies.values())
    f[1] = (2 * q - 1) * d - sum(f[2:q]) // 2
    if len(policies) != q + 1 or min(policies.values()) <= 0:
        raise ValueError("wrong support")
    # Each allowance f(k)/b is below one. Longer certificates cannot
    # impose a smaller total budget than the shortest one.
    if not all(0 <= x < b for x in f):
        raise ValueError("padding changed the budget")
    return b, f, policies


def check_upper(q, b, f, policies):
    if sum(policies.values()) != b:
        raise ValueError("wrong total policy weight")
    lo, hi = (0,) * (q + 1), (1,) * (q + 1)
    count = tight = 0
    for scores in product(range(2), repeat=q + 1):
        w = scores.index(max(scores))
        # A 1 at w needs w and all earlier labels. At all-zero, probing
        # every rival suffices and each can otherwise become the winner.
        k = w + 1 if any(scores) else q
        cost = 0
        for order, weight in policies.items():
            if order is None:
                answer, trace = score_search(lo, hi, scores)
            else:
                answer, trace = survey(lo, hi, scores, 0, (), order)
            # Worst completion for the proposed index, including the
            # possibility that the winning row itself was never observed.
            worst = [x if i in trace else int(i != w) for i, x in enumerate(scores)]
            if answer != w or worst.index(max(worst)) != w:
                raise ValueError(f"uncertified winner on {scores}")
            cost += weight * len(trace)
        if cost > b * k + f[k]:
            raise ValueError(f"over budget on {scores}")
        count += 1
        tight += cost == b * k + f[k]
    return count, tight


def independent_solution(columns, target):
    """Can these independent columns combine to target with nonnegative mass?

    A dependent feasible support can be shrunk by moving along a null vector
    until a coefficient vanishes. The caller checks all smaller subsets.
    """
    matrix = [list(map(Fraction, row)) for row in zip(*columns, target, strict=True)]
    for j in range(len(columns)):
        pivot = next((i for i in range(j, len(matrix)) if matrix[i][j]), None)
        if pivot is None:
            return False
        matrix[j], matrix[pivot] = matrix[pivot], matrix[j]
        divisor = matrix[j][j]
        matrix[j] = [x / divisor for x in matrix[j]]
        for i, row in enumerate(matrix):
            if i != j and row[j]:
                matrix[i] = [
                    x - row[j] * y for x, y in zip(row, matrix[j], strict=True)
                ]
    if any(row[-1] for row in matrix[len(columns) :]):
        return False
    return all(row[-1] >= 0 for row in matrix[: len(columns)])


def check_lower(q, b, f):
    """Exclude smaller supports without assuming a particular policy class."""
    rows = tuple(product(range(2), repeat=q + 1))
    trees = profiles(rows)
    minima = tuple(map(min, zip(*trees, strict=True)))
    # The low input, each earlier label winning alone, and each tail label
    # raised together with the leader. Add their budget inequalities with
    # positive weights. Equality forces every one of these constraints tight.
    cases = [rows.index((0,) * (q + 1))]
    for i in range(1, q + 1):
        scores = (int(i >= q - 1),) + tuple(int(i == j) for j in range(1, q + 1))
        cases.append(rows.index(scores))

    def aggregate(values):
        return (2 * q - 1) * values[0] + sum(values[1:])

    target = tuple(f[minima[i]] for i in cases)
    observed = {tuple(b * (tree[i] - minima[i]) for i in cases) for tree in trees}
    bound = aggregate(target)
    if min(map(aggregate, observed)) != bound:
        raise ValueError("wrong aggregate lower bound")
    # First coordinate sets total mass to one. Identical columns can be
    # merged for this lower bound, even if their costs elsewhere differ.
    columns = [(1, *v) for v in observed if aggregate(v) == bound]
    tested = 0
    for size in range(1, q + 1):
        for subset in combinations(columns, size):
            if independent_solution(subset, (1, *target)):
                raise ValueError(f"lower constraints allow support {size} for q={q}")
            tested += 1
    if not any(
        independent_solution(subset, (1, *target))
        for subset in combinations(columns, q + 1)
    ):
        raise ValueError("failed to recover the attainable boundary")
    return tested


def high_excess(q, r):
    """For r tickets avoiding h on the low input, the high inputs impose
    all-weak, average and last-label bounds on the total excess.
    """
    return max(r * (q - 1), (r * (q + 1) + 1) // 2, q if r else 0)


def fair_excess(p, q, tickets):
    """Minimize the worse of the low and high relative excesses."""

    def bound(r):
        low = Fraction(tickets - r, tickets * (p + q))
        high = Fraction(high_excess(q, r), tickets * (p + 1))
        return max(low, high)

    return min(bound(r) for r in range(tickets + 1))


def fair_tickets():
    """Compare the exact predicted factor with every multiset of tree costs."""
    tested = 0
    for m in range(1, 5):
        for p in range(m):
            q = m - p
            rows = tuple(product(range(2), *[range(3)] * p, *[range(2)] * q))
            trees = profiles(rows)
            minima = tuple(map(min, zip(*trees, strict=True)))
            # Raise h alone or together with one middle rival. Check the
            # high bound separately, even when the low bound decides the ratio.
            highs = [
                i
                for i, row in enumerate(rows)
                if row[0] and not any(row[1 : p + 1]) and sum(row) <= 2
            ]
            for n in range(1, 5):
                ratio = 1 + fair_excess(p, q, n)
                attained = False
                best_high = n * (m + 1)
                for choice in combinations_with_replacement(trees, n):
                    tested += 1
                    # An optimal-length path on all zeroes omits h.
                    if all(tree[0] == m for tree in choice):
                        high = max(
                            sum(tree[i] - minima[i] for tree in choice) for i in highs
                        )
                        best_high = min(best_high, high)
                    equal = False
                    for k, work in zip(minima, zip(*choice, strict=True), strict=True):
                        slack = n * k * ratio.numerator - sum(work) * ratio.denominator
                        if slack < 0:
                            break
                        equal |= slack == 0
                    else:
                        if not equal:
                            raise ValueError(f"loose ticket bound for {p, q, n}")
                        attained = True
                if not attained:
                    raise ValueError(f"unattained ticket bound for {p, q, n}")
                if best_high != high_excess(q, n):
                    raise ValueError(f"wrong high bound for {p, q, n}")
    return tested


def controls():
    # Negative coefficients or inconsistent equations can both imitate
    # membership in the convex hull if elimination stops after the pivots.
    if independent_solution([(1, 0), (1, 1)], (1, 2)):
        raise ValueError("accepted a negative policy weight")
    if independent_solution([(1, 0, 1), (1, 1, 0)], (1, 0, 0)):
        raise ValueError("accepted inconsistent coordinates")
    # Keep the total mass but remove one of the two tail orientations.
    b, f, policies = family(3)
    policies[1, 2, 3] += policies.pop((1, 3, 2))
    try:
        check_upper(3, b, f, policies)
    except ValueError as exc:
        if "over budget" not in str(exc):
            raise
    else:
        raise ValueError("accepted an unbalanced pair")


def main():
    controls()
    inputs = tight = subsets = 0
    for q in range(2, 11):
        b, f, policies = family(q)
        count, hits = check_upper(q, b, f, policies)
        inputs += count
        tight += hits
        if q <= 4:
            subsets += check_lower(q, b, f)
    totals = inputs, tight, subsets, fair_tickets()
    if totals != (4088, 1040, 1161, 24566):
        raise ValueError(f"changed support coverage {totals}")
    print(
        "Head policy support checked 4088 inputs for q=2..10, "
        "1161 smaller supports for q=2..4 and 24566 equal-ticket multisets"
    )


if __name__ == "__main__":
    main()
