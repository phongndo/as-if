"""Check residual winner surveys and the reduction to single-rival witnesses.

A policy either searches for the score or probes the upper rivals followed by
a permutation of the middle rivals. After the first strong answer a survey
searches for the score using the collapsed intervals. This independent oracle
counts probes on synthetic integer boxes. It never uses a model transcript.
"""

from collections import Counter
from itertools import combinations_with_replacement, permutations, product

from head_frontier import profiles
from head_queries import (
    certificates,
    check_path,
    excess,
    instance_paths,
    partition,
    score_search,
)


def survey(lo, hi, scores, h, above, order):
    """Collapse every observed interval, including the first strong rival."""
    lower, upper = list(lo), list(hi)
    rows = above + order
    for stop, i in enumerate(rows, 1):
        lower[i] = upper[i] = scores[i]
        if (scores[i], -i) > (lo[h], -h):
            winner, tail = score_search(lower, upper, scores)
            return winner, rows[:stop] + tail
    return h, rows


def witnesses(lo, hi, h, above, middle, orders):
    """Yield a realization, its minimum K and predicted excess for each policy.

    The first column is the score search. Other columns follow orders. If
    t middle ceilings lie below the winning rank, they form the last t in
    descending upper order. A survey overspends only for these labels.
    """
    q = len(middle)
    m = len(above) + q
    yield lo, m, (1,) + (0,) * len(orders)
    ranked = sorted(middle, key=lambda i: (-hi[i], i))

    def threshold(j):
        # First integer score at which h beats the ceiling of j.
        return hi[j] + int(j < h)

    for r in range(q):
        needed, absent = ranked[:r], ranked[r:]
        t = q - r
        k = m + 1 - t
        base = list(lo)
        b = threshold(absent[0])
        leader = not needed or threshold(needed[-1]) > b
        if leader:
            base[h] = b
            yield tuple(base), k, (0,) + (t - 1,) * len(orders)
        for j in middle:
            if leader:
                # The smallest strong score loses to h at b.
                value = lo[h] + int(j > h)
            else:
                # No h score gives this cut. Can j itself win between the
                # two adjacent ceilings, including equality with the first?
                if j not in needed:
                    continue
                a, z = needed[-1], absent[0]
                value = min(hi[j], hi[a] - int(j < a))
                if (value, -j) <= (hi[z], -z):
                    continue
            row = base.copy()
            row[j] = value
            extra = tuple(
                sum(i in absent for i in order[: order.index(j) + 1])
                for order in orders
            )
            yield tuple(row), k, (0, *extra)


def check_upper(results, cases):
    """One witness dominates an input simultaneously for all mixture weights."""
    for scores, k, expected in cases:
        if results.get(scores) != (k, expected):
            raise ValueError(f"wrong witness at {scores}, expected {k, expected}")
    for scores, (k, costs) in results.items():
        if any(costs) and not any(
            k == size and all(a <= b for a, b in zip(costs, bound, strict=True))
            for _, size, bound in cases
        ):
            raise ValueError(f"no witness covers {scores} at K={k}")


def check_lower(rows, cases, totals):
    """One representative per tree must serve on *all* the witnesses.

    A convex combination of such replacements uses at most the same support.
    Coupled with check_upper this tests all common allowances by minimum
    certificate size, without sampling budgets or solving a floating-point LP.
    """
    ids = [rows.index(scores) for scores, _, _ in cases]
    costs = [tuple(k + x for x in extra) for _, k, extra in cases]
    policies = list(zip(*costs, strict=True))
    for tree in profiles(rows):
        actual = [tree[i] for i in ids]
        if not any(
            all(a <= b for a, b in zip(policy, actual, strict=True))
            for policy in policies
        ):
            raise ValueError(f"no replacement in box {rows[0], rows[-1]} for {tree}")
        totals["profiles"] += 1


def check_box(rows, exhaustive, totals):
    lo, hi = rows[0], rows[-1]
    h, above, middle = partition(lo, hi)
    orders = tuple(permutations(middle))
    reverse = [orders.index(order[::-1]) for order in orders]
    index, scores_and_index = certificates(rows)
    score_history, forward_history, reverse_history = {}, {}, {}
    histories = [{} for _ in orders]
    results = {}
    for scores in rows:
        valid = index[scores]
        k = min(map(len, valid))
        p, q, (winner, trace), old, back = instance_paths(lo, hi, scores)
        check_path(score_history, scores, (winner, trace), scores_and_index[scores])
        check_path(forward_history, scores, old, valid)
        check_path(reverse_history, scores, back, valid)
        strong = {i for i in above + middle if (scores[i], -i) > (lo[h], -h)}
        costs = []
        for history, order in zip(histories, orders, strict=True):
            path = survey(lo, hi, scores, h, above, order)
            check_path(history, scores, path, valid)
            probes = path[1]
            if strong.intersection(above):
                if probes != trace:
                    raise ValueError("strong upper rival changed the score path")
            elif strong:
                stop = next(i for i, j in enumerate(order, 1) if j in strong)
                if set(probes) != set(trace).union(order[:stop]) or k != len(trace):
                    raise ValueError("wrong residual probe set")
            elif probes != above + order or k != min(p + q, len(trace)):
                raise ValueError("wrong all-weak path")
            costs.append(len(probes) - k)
        for cost, original in ((costs[0], old), (costs[-1], back)):
            saved = len(original[1]) - k - cost
            if saved < 0:
                raise ValueError(f"residual survey regressed on {lo, hi, scores}")
            totals["improved"] += int(saved > 0)
        if q:
            # If the score search omitted t middle rows, reverse scans can
            # visit at most one of them twice through their first strong hit.
            absent = set(middle).difference(trace)
            t = len(absent)
            limit = t if winner in middle else excess(t)
            for i, j in enumerate(reverse):
                if costs[i] > t or costs[i] + costs[j] > limit:
                    raise ValueError(f"wrong conditional bound on {lo, hi, scores}")
            results[scores] = (k, (len(trace) - k, *costs))
        else:
            if costs != [0]:
                raise ValueError("survey missed an exact box")
            results[scores] = (k, (0,))
    if middle:
        cases = list(witnesses(lo, hi, h, above, middle, orders))
        check_upper(results, cases)
    else:
        cases = [(scores, k, extra) for scores, (k, extra) in results.items()]
    if exhaustive:
        check_lower(rows, cases, totals)
    totals["boxes"] += 1
    totals["inputs"] += len(rows)
    totals["paths"] += len(rows) * len(orders)


def controls():
    # A weak rival with a stale ceiling would have to be read twice.
    lo, hi = (0, 0, 0), (1, 1, 1)
    if survey(lo, hi, (0, 0, 1), 0, (), (1, 2)) != (2, (1, 2, 0)):
        raise ValueError("lost a collapsed weak rival")
    # The original survey reads a suffix whose upper rank now loses on a tie.
    x = (0, 1, 0)
    if instance_paths(lo, hi, x)[3] != (1, (1, 0, 2)) or survey(
        lo, hi, x, 0, (), (1, 2)
    ) != (1, (1, 0)):
        raise ValueError("lost the strict improvement")
    if survey((0, 1), (1, 2), (1, 1), 1, (), (0,)) != (0, (0, 1)):
        raise ValueError("lost first-index priority")
    # No integer h score leaves just the last middle rival absent. A test
    # restricted to h winners misses the reverse survey's excess at K=2.
    orders = ((1, 2), (2, 1))
    cases = list(witnesses(lo, hi, 0, (), (1, 2), orders))
    results = {row: (k, delta) for row, k, delta in cases}
    if results.get(x) != (2, (0, 0, 1)):
        raise ValueError("missing middle winner")
    try:
        check_upper(results, [case for case in cases if case[0] != x])
    except ValueError as exc:
        if "no witness covers" not in str(exc):
            raise
    else:
        raise ValueError("accepted an incomplete witness set")


def main():
    controls()
    totals = Counter()
    intervals = tuple(combinations_with_replacement((-1, 0, 1), 2))
    # Also enumerate every undominated cost vector on the boxes of at most
    # four rows and on one five-row box for each split of four rivals.
    splits = {((-1, 0),) + ((-1, 1),) * p + ((-1, 0),) * (4 - p) for p in range(5)}
    for n in range(1, 6):
        for box in product(intervals, repeat=n):
            rows = tuple(product(*(range(a, b + 1) for a, b in box)))
            check_box(rows, n < 5 or box in splits, totals)
    if totals != {
        "boxes": 9330,
        "inputs": 111110,
        "paths": 271190,
        "improved": 9944,
        "profiles": 2624,
    }:
        raise ValueError(f"changed survey coverage {totals}")
    print(
        "Head surveys checked 9330 boxes, 111110 inputs, 271190 paths, "
        "9944 strict improvements and 2624 undominated cost vectors"
    )


if __name__ == "__main__":
    main()
