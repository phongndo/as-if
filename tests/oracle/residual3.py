"""Exact sign and rounded-norm controls for the 15 binary signed sum trees.

Use units of 2^-150 for binary32 values and 2^-300 for their squares.
Every nonzero intermediate is normal and finite in binary64. The leaves
are exact, both nonroot sums round to nearest even and the root compares.
"""

from itertools import permutations, product
from math import isqrt

SIGN = 1 << 31
INF = 0x7F800000
ONE = 0x3F800000


def value(code):
    """Include the virtual successor of the largest finite magnitude."""
    exponent, fraction = divmod(code, 1 << 23)
    return 2 * fraction if not exponent else ((1 << 23) + fraction) << exponent


def norm(s):
    """Round sqrt(s) directly, using the half-subnormal grid to detect ties."""
    root = isqrt(s)
    shift = max(0, root.bit_length() - 25)
    q, rem = divmod(root, 2 << shift)
    half = 1 << shift
    up = rem > half or (rem == half and (root * root < s or q % 2 == 1))
    return min(INF, (shift << 23) + q + up)


def rn(z):
    step = 1 << max(0, z.bit_length() - 53)
    q, rem = divmod(z, step)
    up = 2 * rem > step or (2 * rem == step and q % 2 == 1)
    return (q + up) * step


def trees():
    # A pair, then two singletons (12), or two pairs (3).
    for a, b, c, d in permutations("BXYZ"):
        if a < b:
            yield (((a, b), c), d)
            if a == "B" and c < d:
                yield ((a, b), (c, d))


def sign(tree, leaves):
    def arg(t):
        if isinstance(t, str):
            return leaves[t]
        return rn(arg(t[0]) + arg(t[1]))

    total = arg(tree[0]) + arg(tree[1])
    return (total > 0) - (total < 0)


def inputs(i, words, order="XYZ"):
    midpoint = (value(i) + value(i + 1)) // 2
    terms = {k: -(value(w) ** 2) for k, w in zip(order, words)}
    terms["B"] = midpoint**2
    return terms


def accepts(i, result):
    # i is the lower endpoint. Odd i loses an exact tie.
    return result > 0 or (result == 0 and i % 2 == 0)


# Each row gives descending positive words and the exact gap B-X-Y-Z as n/2^k.
# The shift ranges keep every component normal and the midpoint exact, including
# the boundary before infinity at the largest shift of the strict controls.
STRICT = (
    ((0x3F7FFF09, 0x3BB1A0CF, 0x360A3232), 7055, 82),
    ((0x3F7FFFB6, 0x3B41FD4E, 0x351A4945), 234343, 88),
    ((0x3F77BDEF, 0x3E46318C, 0x3E25294A), 0, 0),
    ((0x3F600000, 0x3F400000, 0x3F000000), (2**25 - 1) ** 2 - (101 << 44), 50),
)
INCLUSIVE = (
    ((0x3F7FFFFF, 0x3A000000, 0x2B800000), -1, 80),
    ((0x3F7FFFF9, 0x3A7FFFFE, 0x347FFFFE), -1, 90),
    ((0x3F7FFFF9, 0x3A775000, 0x39844000), 0, 0),
    ((0x3F000000, 0x3EC00000, 0x3E800000), (2**24 + 1) ** 2 - (29 << 42), 48),
)


def descending(order):
    a, b, c = order
    return ((("B", a), b), c)


def check_family(i, cases, shift, candidates):
    offset = shift << 23
    i += offset
    rows, exact, decisions = [], [], []
    for xyz, n, k in cases:
        words = tuple(w + offset for w in xyz)
        if not INF > words[0] > words[1] > words[2] >= 1 << 23:
            raise ValueError(f"invalid shifted witnesses {words}")
        terms = inputs(i, words)
        gap = sum(terms.values())
        if gap != n << (300 + 2 * shift - k):
            raise ValueError(f"gap mismatch at {i:08x} for {words}")
        rows.append(words)
        exact.append((gap > 0) - (gap < 0))
        decisions.append(norm(terms["B"] - gap) <= i)

    if set(exact) != {-1, 0, 1}:
        raise ValueError(f"incomplete comparison controls at {i:08x}")
    # All examples in one order have the same pairwise rank comparisons.
    for order in permutations("XYZ"):
        expected = descending(order)
        samples = [inputs(i, words, order) for words in rows]
        survivors = {"sign": set(), "threshold": set(), "lookup": set()}
        for tree in candidates:
            results = [sign(tree, terms) for terms in samples]
            if results == exact:
                survivors["sign"].add(tree)
            if [accepts(i, r) for r in results] == decisions:
                survivors["threshold"].add(tree)
            # A collision rules out every lookup from the root sign to a bit.
            lookup = dict(zip(results, decisions))
            if [lookup[r] for r in results] == decisions:
                survivors["lookup"].add(tree)
        if any(winners != {expected} for winners in survivors.values()):
            raise ValueError(f"survivors at {i:08x} for {order}: {survivors}")


def check_words():
    # Cross both zero signs, subnormals, the normal boundary, overflow,
    # infinity and NaN in every position. All nonfinite inputs reject both
    # ordered comparisons for finite lower endpoints, even at i = INF - 1.
    base = (0, 1, 2, 0x007FFFFF, 0x00800000, ONE, INF - 1, INF, INF + 1)
    tree = descending("XYZ")
    for xyz in product(base, repeat=3):
        upper = INF if max(xyz) >= INF else norm(sum(value(w) ** 2 for w in xyz))
        for i in (upper - 1, upper):
            if not 0 <= i < INF:
                continue
            for masks in product((0, SIGN), repeat=3):
                raw = [w | mask for w, mask in zip(xyz, masks)]
                mags = sorted((w & (SIGN - 1) for w in raw), reverse=True)
                got = mags[0] < INF and accepts(i, sign(tree, inputs(i, mags)))
                if got != (upper <= i):
                    raise ValueError(f"word mismatch at {i:08x} for {raw}")


def correction_controls():
    # Both raw residuals at equality need not agree. In this example
    # T crosses a power of two relative to Y. Summing the two estimates
    # or taking the first nonzero one reverses the exact comparison.
    a = inputs(ONE, (0x39B50D86, 0x3F7FFFFF, 0x39B4FC60))
    x, y, z = (-a[k] for k in "XYZ")
    b = a["B"]
    d, t = rn(b - z), rn(x + y)
    c = rn(rn(b - d) - z)
    f, g = rn(rn(t - x) - y), rn(rn(t - y) - x)
    gap = sum(a.values())
    if d != t or (c, f, g, gap) != tuple(
        n << 232 for n in (-18688, 32768, 18295, -393)
    ):
        raise ValueError("lost the binade crossing at the two-sum correction")
    if c + g != gap or not gap < 0 < min(c + f, c + f + g):
        raise ValueError("unsorted correction must reverse the sign")

    # A true tie, a tie at the overflow boundary, and the smallest
    # possible nonzero increase of a squared sum in these units.
    for i, xyz, delta in (
        (0x017FFFFD, (0x00AAAAA9, 0x012AAAA9, 0x012AAAA9), 0),
        (INF - 1, (0x7EB8807F, 0x7F0F47C8, 0x7F3F0A60), 0),
        (ONE + 4, (0x3F4CCCD4, 0x3F19999F, 0), 0),
        (ONE + 4, (0x3F4CCCD4, 0x3F19999F, 1), 4),
    ):
        for words in permutations(xyz):
            v = inputs(i, words)
            s = -sum(v[k] for k in "XYZ")
            # All left-associated widened orders report an exact tie.
            subtotal = rn(-v["X"] - v["Y"])
            if s - v["B"] != delta or rn(subtotal - v["Z"]) != v["B"]:
                raise ValueError(f"wrong tie geometry at {i:08x}")
            if norm(s) != i + int(delta > 0 or i % 2 == 1):
                raise ValueError(f"wrong midpoint parity at {i:08x}")
    print("Split norm correction rejected unsorted residual shortcuts and false ties")


def main():
    # The comparison witnesses alone need not distinguish nearby precisions.
    m = 1 << 53
    for direction in (-1, 1):
        for x, y in ((m - 1, m - 1), (m + 1, m), (m + 3, m + 4), (2 * m - 1, 2 * m)):
            if rn(direction * x) != direction * y:
                raise ValueError(f"nearest-even rounding failed at {direction * x}")
    candidates = set(trees())
    if len(candidates) != 15:
        raise ValueError(f"expected 15 trees, got {len(candidates)}")
    # At shift zero these are H < 1 and H <= 1 for the rounded norm H.
    for shift in range(-105, 129):
        check_family(ONE - 1, STRICT, shift, candidates)
    for shift in range(-86, 128):
        check_family(ONE, INCLUSIVE, shift, candidates)
    correction_controls()
    check_words()
    print(
        "Residual3: only the descending tree passes in each of six orders "
        "for both predicates, even with arbitrary sign lookup"
    )


if __name__ == "__main__":
    main()
