"""Check normalization, prefix coding, final indices and online reductions."""

from itertools import chain, permutations, product

from tests.cross import binary32
from tests.observations import softmax as sm
from tests.observations.softmax_guard import predecessor
from tests.observations.trace import expect


def softmax_rows():
    for word in (0, binary32.SIGN, 0xFF7FFFFF):
        yield (word,), 0
    for pair in (
        (0, 0x80000000),
        (0x80000000, 0),
        (0x007FFFFF, 0x00800000),
        (0x80800000, 0x807FFFFF),
        (0x80000001, 1),
        (0x3E7FFFFF, 0x3E800000),
        (0x3E7FFFFE, 0x3E800000),
        (0x3E7FFFFD, 0x3E800000),
        (0xA7000000, 0x33000000),
        (0xA7000001, 0x33000000),
        (0xF2FFFFFF, 0x7F7FFFFF),
        (0xF3000000, 0x7F7FFFFF),
        (0x7F7FFFFF, 0xFF7FFFFF),
        (0xFF7FFFFF, 0x7F7FFFFF),
        (0, 0x42D20000),
        (0x33800000, 0),
    ):
        yield pair, 1
    g, h = sm.G0, sm.G1
    for gap in (g - 1, g, g + 1, sm.NEAR, h - 1, h, h + 1):
        for tail in sm.TAILS:
            xs = binary32.SIGN | gap, 0, binary32.SIGN | tail
            for triple in permutations(xs):
                yield triple, 2
    for m, tails in ((2, sm.SHORT_TAILS), (3, sm.TAILS)):
        for j in range(m + 1):
            for i in range(j + 1):
                if m == 2 and (i, j) == (2, 2):
                    continue
                a, b = (2, 2) if m == 2 and (i, j) == (0, 1) else (i, j)
                for t in tails:
                    yield sm.prefix(m, a, b) + (0, binary32.SIGN | t), m


def label_for(m, i, j):
    rank = j * (j + 1) // 2 + i
    if m <= 1:
        return 1, 0
    if m == 2:
        return 5, 1 if rank == 5 else rank
    return (m + 1) * (m + 2) // 2, rank


def online(lines):
    """Replay the running-scale transitions and the final output separately."""
    fp = binary32

    def weight(x, p):
        return sm.weight(fp.sub(x, p) & fp.MASK)

    def partial(chunk, p):
        v = [weight(x, p) for x in chunk]
        while len(v) > 1:
            h = len(v) // 2
            v = [fp.add(a, b) for a, b in zip(v[:h], v[h:], strict=True)]
        return v[0]

    def check_schedule(words, counts):
        chunks = [
            tuple(w if pos == active else 0xC3000000 for pos in range(16))
            for w, active in zip(words, (0, 8, 4), strict=True)
        ]
        offset = 0
        p = None
        d = 0
        for n in counts:
            tile = chunks[offset : offset + n]
            top = max(chain.from_iterable(tile), key=fp.units)
            q = top if p is None else max(p, top, key=fp.units)
            t = sm.total(tuple(partial(c, q) for c in tile))
            d = t if p is None else fp.add(fp.mul(d, weight(p, q)), t)
            offset += n
            p = q
        if p is None or offset != 3:
            raise ValueError("online tile coverage")
        xs = tuple(chain.from_iterable(chunks))
        row = sm.evaluate(xs)
        r = fp.divide(fp.ONE, d)
        direct = tuple(fp.divide(v, d) for v in row.weights)
        scaled = tuple(fp.mul(v, r) for v in row.weights)
        i, j = direct.index(max(direct)), scaled.index(max(scaled))
        expect(
            lines,
            "online",
            *words,
            counts[0] - 1,
            len(counts) - 1,
            p,
            d,
            i,
            j,
            row.weights.index(fp.ONE),
            *direct,
            *scaled,
        )
        if j != sm.first(row.gaps, sm.G0):
            raise ValueError("online index disagrees with the narrow cut")
        return d, i

    cases = varied = switched = 0
    for x in (0x80000000, 0xB3800000, 0xB3B17218, 0xB3C00001):
        for z in (0xB5000000, 0xB4800000, 0xB5900000):
            for words in permutations((x, 0, z)):
                values = [
                    check_schedule(words, schedule)
                    for schedule in ((3,), (2, 1), (1, 2), (1, 1, 1))
                ]
                cases += len(values)
                varied += len({d for d, _ in values}) > 1
                switched += len({i for _, i in values}) > 1
    if (cases, varied, switched) != (288, 14, 10):
        raise ValueError(f"missing online sensitivity {cases} {varied} {switched}")


def masks(lines):
    """Compute all probability words before finding their equality masks."""
    fp = binary32
    weights = (fp.ONE, fp.ONE - 1, fp.ONE - 2, fp.ONE - 7, fp.ONE - 8, 0)
    ordinary = (fp.ONE, 0x403FFFFE, 0x403FFFFF, 0x7E7FFFFF, 0x7E800000)
    cases = changes = switches = 0

    def reduce(row):
        high = max(row)
        return row.index(high), tuple(int(x == high) for x in row)

    for d in (*ordinary, *(0x7F7FFFFC - j for j in range(8))):
        r = fp.divide(fp.ONE, d)
        for row in product(weights, repeat=3):
            if fp.ONE not in row:
                continue
            i, direct = reduce([fp.divide(w, d) for w in row])
            j, scaled = reduce([fp.mul(w, r) for w in row])
            expect(lines, "mask", d, *row, i, j, *direct, *scaled)
            cases += 1
            changes += direct != scaled
            switches += i != j
    if (cases, changes, switches) != (1183, 144, 70):
        raise ValueError(f"missing mask sensitivity {cases} {changes} {switches}")


def softmax(lines):
    for bad in (
        (),
        (0x7F800000,),
        (0, 0xFF800000),
        (0x7FC00000, 1),
        (0x80000000, 0x7F800001, 0),
    ):
        expect(lines, "invalid", len(bad), 1, 1, *bad)
    cases = external = prefixes = 0
    for xs, m in softmax_rows():
        n = len(xs)
        p = max(xs, key=binary32.units)
        k = xs.index(p)
        row = sm.evaluate(xs)
        a, b = sm.first(row.gaps, sm.G1), sm.first(row.gaps, sm.G0)
        # For the peak-only optimization inspect the actual predecessor gap.
        cut = sm.G0 if n == 2 else sm.G1
        known = not k or binary32.sub(p, predecessor(p)) > cut
        size, label = label_for(m, min(a, m), min(b, m))
        scaled_known = not k or binary32.sub(p, predecessor(p)) > sm.G0
        reciprocal = binary32.divide(binary32.ONE, row.denominator)
        scaled = tuple(binary32.mul(w, reciprocal) for w in row.weights)
        winner = scaled.index(max(scaled))
        if winner != b:
            raise ValueError("wrong narrow cut after multiplication")
        expect(
            lines,
            "serial",
            n,
            m,
            k,
            row.denominator,
            int(sm.ties(binary32.ONE - 1, row.denominator)),
            a,
            b,
            row.winner,
            row.winner,
            k if known else n,
            row.winner,
            row.winner if n == 2 else n,
            size,
            label,
            p,
            k,
            n,
            row.winner,
            winner,
            winner,
            k if scaled_known else n,
            *xs,
            *row.weights,
            *row.probabilities,
            *scaled,
        )
        for length in range(n + 1):
            subtotal = sm.total(row.weights[:length])
            ti, tj = min(a, length), min(b, length)
            expect(
                lines,
                "prefix",
                length,
                subtotal,
                *label_for(length, ti, tj),
                ti,
                tj,
                row.winner,
                length + 1 if length > 1 else 1,
                tj if length > 1 else 0,
                tj,
                winner,
            )
            prefixes += 1
        cases += 1
    for i in range(8):
        d = 0x7F7FFFFC - i
        for j, cut in enumerate(sm.CUTS):
            for g in (cut, cut + 1):
                w = sm.weight(g)
                expect(
                    lines, "divide", i, j, g, d, i, w, binary32.divide(w, d), 0x00200001
                )
                external += 1
    for tier, d in enumerate(
        (binary32.ONE, 0x7E800000, 0x7F000000, 0x7F500000, 0x7F7FFFFF)
    ):
        r = binary32.divide(binary32.ONE, d)
        for j, cut in enumerate(sm.CUTS):
            for g in (cut, cut + 1):
                w = sm.weight(g)
                product = binary32.mul(w, r)
                if (product == r) != (g <= sm.CUTS[tier]):
                    raise ValueError("wrong reciprocal class")
                expect(lines, "scale", d, j, g, w, r, tier, product)
                external += 1
    masks(lines)
    online(lines)
    for m in (0, 1, 2, 3, 16, 255, 65536, 2**32 - 1, 2**64):
        for j in (0, m // 2, m):
            for i in (0, j // 2, j):
                expect(lines, "unrank", m, i, j, j * (j + 1) // 2 + i, i, j)
    if (cases, prefixes, external) != (133, 560, 208):
        raise ValueError("incomplete softmax panel")
