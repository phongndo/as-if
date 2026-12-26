"""Drive the digit and certificate tests by snapshots of a Python list."""

from itertools import accumulate, pairwise

from tests.observations.trace import expect


def packed(base, values):
    word = 0
    for v in reversed(values):
        word = word * base + v
    return word


def test(n, colors, digits, mask):
    stops = [j for j in range(1, n) if mask & (1 << (j - 1))]
    parts = tuple(pairwise([0, *stops, n])) if n else ()

    def execute(image):
        rows = [*image, None]
        for i, j in parts:
            rows[i + 1 : j + 1] = rows[i:j]
        return rows[1:]

    # Fresh rows alternate colors. Each overwritten row is assigned
    # the opposite of the color of the last fresh one.
    fresh = [int(i not in stops) for i in range(n)]
    count = list(accumulate(fresh))
    probe = [0, *(v % 2 for v in count[:-1])] if n else []
    trace = []
    for d in range(digits):
        send = [i // colors**d % colors for i in range(n)]
        trace.extend((packed(colors, send), packed(colors, execute(send))))
    return (
        n,
        colors,
        digits,
        mask,
        packed(2, probe),
        packed(2, execute(probe)),
        packed(2, fresh),
        digits,
        *trace,
    )


def rows(lines):
    for n, m in ((0, 1), (1, 1), (8, 3), (10, 10), (16, 2)):
        d = 0
        while m**d < n:
            d += 1
        for mask in range(1 << max(0, n - 1)):
            expect(lines, "partition", *test(n, m, d, mask))
