"""Finite oracle for exact interval guards on ordered ranks.

Enumerate every Boolean function and both nondecreasing endpoints for
0 <= N,M <= 4. Independently search threshold subsets and all ordered
binary splits. The observer distinguishes False, True and refusal.
"""

from bisect import bisect_left, bisect_right
from collections.abc import Callable
from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement, pairwise, product


def scan(f, low, high):
    """Ground truth by inspecting every point, including the interior."""
    if not f or any(type(x) is not bool for x in f):
        raise ValueError("expected a nonempty Boolean function")
    if not low or len(low) != len(high):
        raise ValueError("expected two equally long nonempty endpoint arrays")
    for xs in (low, high):
        if any(type(x) is not int or not 0 <= x < len(f) for x in xs):
            raise ValueError("endpoint outside the point domain")
        if any(x > y for x, y in pairwise(xs)):
            raise ValueError("decreasing endpoint")
    answers = []
    for a, b in zip(low, high):
        if a > b:
            raise ValueError("empty interval")
        values = set(f[a : b + 1])
        answers.append(values.pop() if len(values) == 1 else None)
    return tuple(answers)


def prepare(f, low, high):
    """Pull point edges back to candidate cuts between consecutive centers."""
    edges = [e for e, (x, y) in enumerate(pairwise(f)) if x != y]
    last = len(low) - 1
    cuts, zones = set(), []
    for e in edges:
        # The interval straddles this edge for start <= center < stop.
        start, stop = bisect_right(high, e), bisect_right(low, e)
        for i in (start, stop):
            if 0 < i <= last:
                cuts.add(i - 1)
        if start < stop:
            if zones and start <= zones[-1][1]:
                start = zones.pop()[0]
            zones.append((start, stop))

    rows = []
    for c in [*sorted(cuts), last]:
        j = bisect_left(edges, low[c])
        answer = None if j < len(edges) and edges[j] < high[c] else f[low[c]]
        if rows and rows[-1][1] is answer:
            rows.pop()
        rows.append((c, answer))
    return cuts, zones, rows


@cache
def static_minimum(answers):
    """Allow any decoder of the bits returned by a fixed set of tests."""
    for size in range(len(answers)):
        for cuts in combinations(range(len(answers) - 1), size):
            decoder = {}
            for i, answer in enumerate(answers):
                bits = tuple(i <= c for c in cuts)
                if decoder.setdefault(bits, answer) is not answer:
                    break
            else:
                return size
    raise ValueError("no separating threshold set")


@cache
def tree_minima(answers):
    """Minimize internal nodes and worst-case depth independently."""
    if len(set(answers)) == 1:
        return 0, 0
    size = depth = len(answers)
    for split in range(1, len(answers)):
        left, dl = tree_minima(answers[:split])
        right, dr = tree_minima(answers[split:])
        size = min(size, 1 + left + right)
        depth = min(depth, 1 + max(dl, dr))
    return size, depth


def lookup(rows, i):
    """Binary search on inclusive upper bounds. The last row is implicit."""
    lo, hi, depth = 0, len(rows) - 1, 0
    while lo < hi:
        depth += 1
        mid = (lo + hi) // 2
        if i <= rows[mid][0]:
            hi = mid
        else:
            lo = mid + 1
    return rows[lo][1], depth


def verify_cost(answers, tests, depth):
    if static_minimum(answers) != tests:
        raise ValueError("nonminimal static tests")
    if tree_minima(answers) != (tests, depth) or depth != tests.bit_length():
        raise ValueError("nonoptimal comparison tree")


def verify(answers, cuts, zones, rows):
    last = len(answers) - 1
    if any(c < 0 or c >= last for c in cuts):
        raise ValueError("out-of-domain cut")
    ends, refusals = [], []
    start = 0
    for i, answer in enumerate(answers):
        if i == last or answer is not answers[i + 1]:
            ends.append(i)
            if answer is None:
                refusals.append((start, i + 1))
            start = i + 1
    if not cuts.issuperset(ends[:-1]):
        raise ValueError("missing endpoint preimage")
    if zones != refusals:
        raise ValueError("wrong refusal union")
    if [end for end, _ in rows] != ends:
        raise ValueError("wrong or redundant threshold")
    depth = 0
    for i, expected in enumerate(answers):
        actual, cost = lookup(rows, i)
        if actual is not expected:
            raise ValueError("incorrect center answer")
        depth = max(depth, cost)
    verify_cost(answers, len(rows) - 1, depth)


def verify_preimages(f, low, high, cuts):
    # Each moving endpoint must cross an actual edge. Checking the entire
    # span also catches a jump over an island with equal endpoint values.
    crossed = {
        i
        for xs in (low, high)
        for i, (a, b) in enumerate(pairwise(xs))
        if len(set(f[a : b + 1])) > 1
    }
    if crossed != cuts:
        raise ValueError("wrong endpoint preimages")


def check(f, low, high):
    answers = scan(f, low, high)
    table = prepare(f, low, high)
    try:
        verify_preimages(f, low, high, table[0])
        verify(answers, *table)
    except ValueError as e:
        raise ValueError(f"{e} on {f}, {low}, {high}, produced {table}") from e
    return answers


def exhaustive():
    cases = centers = 0
    for points, width in product(range(1, 6), repeat=2):
        ends = list(combinations_with_replacement(range(points), width))
        functions = list(product((False, True), repeat=points))
        for low, high in product(ends, repeat=2):
            if all(a <= b for a, b in zip(low, high)):
                for f in functions:
                    check(f, low, high)
                    cases += 1
                    centers += width
    # For p points and w centers, the endpoint-pair count is
    # binom(p+w-1,w) * binom(p+w,w) / (w+1). Each has 2^p functions.
    if (cases, centers) != (278974, 1275990):
        raise ValueError(
            f"incomplete finite domain with {cases} cases and {centers} centers"
        )
    return cases, centers


def jumps():
    # Skip an island, cover its interior, join touching refusal ranges,
    # merge overlapping ranges, then test uneven runs and unbalanced splits.
    examples = [
        ("010", [0, 2], [0, 2]),
        ("010", [0], [2]),
        ("010", [0, 0, 1, 1], [1, 1, 2, 2]),
        ("01010", [0, 0, 1, 2, 3, 4], [0, 2, 3, 4, 4, 4]),
        ("00101101", [1, 1, 1, 4, 4, 6, 6, 7], [1, 1, 3, 4, 5, 6, 7, 7]),
        ("010101010", range(9), range(9)),
    ]
    for bits, low, high in examples:
        check(tuple(c == "1" for c in bits), low, high)
    return len(examples)


def mean_boundary():
    """Positive binary64 sum divided by three, then narrowed to binary32."""
    k, threshold = 0x3FF00000BC000000, 0x3EAAAAB2
    # In these binades the input spacing is 2^-52. The quotient spacings
    # are 2^-54 and 2^-25. Both lower significands at the ties are even.
    sig = (1 << 23) + threshold - 0x3E800000
    midpoint = Fraction(2 * sig + 1, 1 << 26)
    limit = 3 * (midpoint + Fraction(1, 1 << 55))
    if (
        sig % 2
        or (midpoint * 2**54) % 2
        or (limit - 1) * 2**52 != (k - 0x3FF0000000000000) + Fraction(3, 8)
    ):
        raise ValueError("wrong mean cutoff")

    # Also round each stage independently near the cut. Monotonicity
    # extends the two constant answers to the clipped domain endpoints.
    def point(word):
        units = (1 << 52) + word - 0x3FF0000000000000
        wide = round(Fraction(4 * units, 3))
        return round(Fraction(wide, 1 << 29)) <= sig

    f = tuple(point(w) for w in range(k - 6, k + 7))
    actual = check(f, range(9), range(4, 13))
    for center, got in enumerate(actual, k - 4):
        expected = True if center <= k - 2 else None if center <= k + 2 else False
        if got is not expected:
            raise ValueError(f"wrong radius-two decision at {center:#x}, got {got}")


def controls():
    cases: list[tuple[str, Callable[..., object], tuple]] = [
        ("expected a nonempty Boolean function", scan, ((), [0], [0])),
        ("expected a nonempty Boolean function", scan, ((0,), [0], [0])),
        (
            "expected two equally long nonempty endpoint arrays",
            scan,
            ((True,), [0], []),
        ),
        ("endpoint outside the point domain", scan, ((True,), [-1], [0])),
        ("endpoint outside the point domain", scan, ((True,), [0], [1])),
        ("decreasing endpoint", scan, ((True, False), [1, 0], [1, 1])),
        ("decreasing endpoint", scan, ((True, False), [0, 0], [1, 0])),
        ("empty interval", scan, ((True, False), [1], [0])),
        ("wrong endpoint preimages", verify_preimages, ((True,), [0, 0], [0, 0], {0})),
        ("nonminimal static tests", verify_cost, ((True, True), 1, 1)),
        ("nonoptimal comparison tree", verify_cost, ((True, False, True, False), 3, 3)),
    ]
    # True, refusal, refusal, False. The two different point edges
    # explain the refusals but their shared zone needs no interior test.
    answers = scan((True, False, True, False), [0, 0, 2, 3], [0, 1, 3, 3])
    rows = [(0, True), (2, None), (3, False)]
    cuts, zones = {0, 2}, [(1, 3)]
    verify(answers, cuts, zones, rows)
    for error, c, z, r in [
        ("out-of-domain cut", {-1, 0, 2}, zones, rows),
        ("out-of-domain cut", {0, 2, 3}, zones, rows),
        ("missing endpoint preimage", {0}, zones, rows),
        ("wrong refusal union", cuts, [(1, 2), (2, 3)], rows),
        ("wrong or redundant threshold", cuts, zones, [rows[0], (1, None), *rows[1:]]),
        ("incorrect center answer", cuts, zones, [rows[0], (2, False), rows[2]]),
    ]:
        cases.append((error, verify, (answers, c, z, r)))
    for reason, fn, args in cases:
        try:
            fn(*args)
        except ValueError as e:
            if str(e) != reason:
                raise
        else:
            raise ValueError(f"missed control for {reason}")
    return len(cases)


if __name__ == "__main__":
    rejected = controls()
    targeted = jumps()
    mean_boundary()
    total, points = exhaustive()
    print(
        f"Guard thresholds passed {total} cases, {points} centers, {targeted} targeted maps, "
        f"the n=3 cutoff and {rejected} negative controls"
    )
