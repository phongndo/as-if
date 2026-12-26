"""Recover the point tables, boundaries and guard paths from exact arithmetic."""

from itertools import chain

from tests.cross import binary32
from tests.observations.trace import expect

INF64 = 0x7FF0000000000000


def mean(n, word):
    """Round the quotient in binary64, then convert the result to binary32."""
    if word == INF64:
        return binary32.INF
    e, f = divmod(word, 1 << 52)
    units = ((1 << 52) + f) << (e - 1) if e else f
    shift = max(0, (units // n).bit_length() - 53)
    divisor = n << shift
    q, r = divmod(units, divisor)
    q += int(2 * r > divisor or (2 * r == divisor and q % 2))
    return binary32.encode(q << shift, 1 << (1074 - 149))


def scale(x, a, b):
    return x if x == binary32.INF else binary32.encode(binary32.units(x) * a, b)


def transformed(n, program, word):
    value = mean(n, word)
    if program == 0:
        return value
    if program == 1:
        return binary32.root(value)
    return scale(binary32.root(scale(value, 3, 7)), 5, 2)


def transitions(n, program, cuts, observe):
    """Find changes by evaluating the forward program, without reverse cuts."""
    candidates = set()
    for cut in cuts:
        low, high = 0, INF64
        while low + 1 < high:
            mid = (low + high) // 2
            if transformed(n, program, mid) <= cut:
                low = mid
            else:
                high = mid
        candidates.add(low)

    def answer(word):
        return observe(transformed(n, program, word))

    return [
        (k, int(answer(k)))
        for k in [*sorted(candidates), INF64]
        if k == INF64 or answer(k) != answer(k + 1)
    ]


def sum_squares(xs):
    """Positive finite squares in the pair and triplet, in units of 2^-1074."""
    total = word = 0
    for x in xs:
        total += binary32.units(binary32.mul(x, x)) << (1074 - 149)
        shift = max(0, total.bit_length() - 53)
        q, r = divmod(total, 1 << shift)
        q += int(2 * r > 1 << shift or (2 * r == 1 << shift and q % 2))
        word = (shift << 52) + q
        total = q << shift
    return word


def examples(lines):
    pair = (0x3FB504F3, 0x3A000000)
    triplet = (0x3F800000, 0x3A5B6186, 0x323504F4)
    for xs, k in ((pair, 0x3F800000), (triplet, 0x3EAAAAB2), (triplet, 0x3EAAAAB3)):
        n = len(xs)
        ref = mean(n, sum_squares(xs))
        t = sum_squares(xs[1:] + xs[:1])
        answers = {mean(n, s) <= k for s in range(t - n + 1, t + n)}
        code = int(answers.pop()) if len(answers) == 1 else 2
        expect(lines, "mean", n, k, t, ref, mean(n, t), code, int(ref <= k))


def regions(n, rows):
    """Erode each constant region, fill gaps by refusal and merge neighbors."""
    runs = []

    def emit(end, label):
        if runs and runs[-1][1] == label:
            runs.pop()
        runs.append((end, label))

    start = 0
    for end, answer in rows:
        left = start + n - 1 if start else 0
        right = end - n + 1 if end != INF64 else end
        if left <= right:
            if left > (runs[-1][0] + 1 if runs else 0):
                emit(left - 1, 2)
            emit(right, answer)
        start = end + 1
    if not runs or runs[-1][0] != INF64:
        emit(INF64, 2)
    return runs


def boundaries(runs):
    """Check values and the realized comparison count in each constant region."""
    steps = []
    for region, (_, value) in enumerate(runs):
        lo, hi = 0, len(runs) - 1
        depth = 0
        while lo < hi:
            middle = (lo + hi) // 2
            if region <= middle:
                hi = middle
            else:
                lo = middle + 1
            depth += 1
        steps.append(depth)
        yield value
        yield depth
        if region + 1 < len(runs):
            yield value
            yield depth
    if max(steps) != (len(runs) - 1).bit_length():
        raise ValueError("no reachable path attains the height bound")


def means(lines):
    examples(lines)
    filters = (
        ([0], lambda x: x == 0),
        ([0x007FFFFF], lambda x: x >= 0x00800000),
        ([0x3F800000, 0x3F800001], lambda x: x == 0x3F800001),
        ([1, 0x7F7FFFFF], lambda x: x < 2 or x == binary32.INF),
        ([], lambda _: True),
        ([], lambda _: False),
    )
    for n in (1, 3, 1024, 2**29, 2**53 - 1, 2**53):
        for i in range(3):
            for j, (cuts, observe) in enumerate(filters):
                rows = transitions(n, i, cuts, observe)
                expect(lines, "table", n, i, j, *chain.from_iterable(rows))
                runs = regions(n, rows)
                expect(
                    lines,
                    "thresholds",
                    n,
                    i,
                    j,
                    (len(runs) - 1).bit_length(),
                    *(k for k, _ in runs[:-1]),
                    *boundaries(runs),
                )
                for k, _ in rows:
                    for t in (
                        max(0, k - n + 1),
                        k,
                        min(INF64, k + 1),
                        min(INF64, k + n),
                    ):
                        lo, hi = max(0, t - n + 1), min(INF64, t + n - 1)
                        changes = [a for a, _ in rows if lo <= a < hi]
                        actual = int(observe(transformed(n, i, t)))
                        if changes:
                            expect(lines, "resolve", t, actual, 2, 2, 0, min(changes))
                        else:
                            expect(
                                lines, "resolve", t, actual, actual, actual, 1, actual
                            )
