"""Drive the digit and certificate tests by snapshots of a Python list."""

from itertools import accumulate, pairwise

from tests.observations.trace import expect


def packed(base, values):
    word = 0
    for v in reversed(values):
        word = word * base + v
    return word


def snapshot(image, mask):
    n = len(image)
    stops = [j for j in range(1, n) if mask & (1 << (j - 1))]
    parts = tuple(pairwise([0, *stops, n])) if n else ()

    rows = [*image, None]
    for i, j in parts:
        rows[i + 1 : j + 1] = rows[i:j]
    return rows[1:]


def test(n, colors, digits, mask):
    # Fresh rows alternate colors. Each overwritten row is assigned
    # the opposite of the color of the last fresh one.
    fresh = [int(i == 0 or not (mask >> (i - 1)) & 1) for i in range(n)]
    count = list(accumulate(fresh))
    probe = [0, *(v % 2 for v in count[:-1])] if n else []
    trace = []
    for d in range(digits):
        send = [i // colors**d % colors for i in range(n)]
        trace.extend((packed(colors, send), packed(colors, snapshot(send, mask))))
    return (
        n,
        colors,
        digits,
        mask,
        packed(2, probe),
        packed(2, snapshot(probe, mask)),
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

    for menu in ((), (2, 7), (0, 1, 4, 9, 4, 6), tuple(range(1, 8))):
        for depth in range(4):
            mixed(lines, menu, depth)

    images = ((0, 1, 2, 0, 1, 2, 0), (0, 1, 2, 1, 2, 1, 2))
    for mask in range(64):
        bit = (0xC808B0C087C0B0C0 >> mask) & 1
        expect(lines, "advice", mask, bit, packed(3, snapshot(images[bit], mask)))


def mixed(lines, menu, d):
    """Find the unknown positions by comparing *all* indistinguishable masks."""
    period = 2**d
    fixed = set(menu).intersection(range(1, 8))
    rank = list(accumulate((j not in fixed for j in range(1, 8)), initial=0))
    block = [v // period for v in rank]
    planes = [[(r >> t) & 1 for r in rank] for t in range(d)]
    keys = []
    groups = {}
    for mask in range(128):
        seen = mask & sum(1 << (j - 1) for j in fixed)
        replies = tuple(packed(2, snapshot(x, mask)) for x in planes)
        keys.append((seen, replies))
        groups.setdefault(keys[-1], []).append(mask)

    transcripts = set()
    for mask, (seen, replies) in enumerate(keys):
        members = groups[seen, replies]
        unknown = [
            j
            for j in range(1, 8)
            if any((mask ^ other) & (1 << (j - 1)) for other in members)
        ]
        fresh = [1, *(1 - ((mask >> i) & 1) for i in range(7))]
        for k in range(block[-1] + 1):
            b = block[-1] - k
            ask = [j for j in unknown if block[j] <= k]
            checks = [
                sum(fresh[j] for j in range(8) if block[j] == t) % 2
                for t in range(k + 1, k + 1 + b)
            ]
            message = packed(2, checks)
            expect(lines, "mixed", d, mask, k, b, message, *replies, *ask)
            key = (k, seen, replies, tuple(fresh[j] for j in ask), message)
            if len(ask) > k or key in transcripts:
                raise ValueError(f"invalid recovery for {menu=} {mask=} {d=} {k=}")
            transcripts.add(key)
