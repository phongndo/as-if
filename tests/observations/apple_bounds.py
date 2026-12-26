"""Sharp error counts on the selected three-logit placements only.

The objective is the first winner after ideal direct division. Rows have
equal weight. Each rule sees only its explicit arguments. No device model
or distribution of natural inputs is inferred.
"""

from collections import Counter, defaultdict
from fractions import Fraction

from tests.cross import binary32 as fp
from tests.observations.apple import require


def minimum(samples, observe, predict):
    """Every deterministic rule makes at least the minority errors per cell."""
    cells = defaultdict(Counter)
    wrong = 0
    for (i, j, k), t in samples:
        key = observe(i, j, k, t)
        cells[key][t[68]] += 1
        wrong += predict(*key) != t[68]
    bound = sum(c.total() - max(c.values()) for c in cells.values())
    require(wrong == bound, f"rule missed attainable minimum {wrong} vs {bound}")
    return bound


def direct_errors(samples):
    # i carries prevOne, j carries one and k has one of three lower weights.
    require(
        len(samples) == 10080
        and all(
            t[18 + i] == fp.ONE - 1
            and t[18 + j] == fp.ONE
            and t[18 + k] < fp.ONE - 1
            and t[68] in (i, j)
            and t[69] == j
            for (i, j, k), t in samples
        ),
        "unexpected selected panel",
    )

    # Every nonnegative cutoff is equivalent to an observed magnitude
    # because zero occurs in every row. Include the tails and filler.
    gaps = [tuple(x & fp.MASK for x in t[2:18]) for _, t in samples]
    cuts = sorted({g for row in gaps for g in row})
    require(len(cuts) == 6 and cuts[0] == 0, "gap policy coverage")
    losses = [
        sum(
            next(i for i, g in enumerate(row) if g <= cut) != t[68]
            for row, (_, t) in zip(gaps, samples, strict=True)
        )
        for cut in cuts
    ]
    require(losses[0] == min(losses), "peak-only cutoff suboptimal")

    def triplet(i, j, k):
        # The smallest subtree containing i,j fixes the low bits in mask.
        # Choose the earlier i if the tail lies outside that subtree.
        mask = ((i ^ j) & -(i ^ j)) - 1
        return i if i < j and (i ^ k) & mask else j

    pair = minimum(
        samples,
        lambda i, j, k, t: (i, j),
        lambda i, j: i if i < j and i % 2 == j % 2 else j,
    )
    triple = minimum(samples, lambda i, j, k, t: (i, j, k), triplet)
    # The bound still holds with the reciprocal and both scaled words.
    # The attaining rule only needs the reciprocal and the two positions.
    scores = minimum(
        samples,
        lambda i, j, k, t: (i, j, k, t[35], t[52 + i], t[52 + j]),
        lambda i, j, k, r, a, b: i if i < j and r == 0x3EAAAAAE else j,
    )
    tag = minimum(
        samples,
        lambda i, j, k, t: (i, j, fp.divide(fp.ONE - 1, t[34]) == t[35]),
        lambda i, j, wide: min(i, j) if wide else j,
    )
    require(
        (losses[0], pair, triple, scores, tag) == (2240, 1904, 1680, 1680, 0),
        "direct decision minima",
    )
    print(
        f"Selected RN direct minimum index errors rows={len(samples)} "
        f"cut={losses[0]} ij={pair} ijk={triple} ijk_peak_scaled={scores} ij_tag={tag}"
    )


def base_change(center, weights):
    """Exclude one base conversion followed by correctly rounded exp2."""
    # Bound ln(2) = 2 atanh(1/3) by twelve terms and a geometric tail.
    lo = sum(Fraction(2, (2 * i + 1) * 3 ** (2 * i + 1)) for i in range(12))
    hi = lo + Fraction(18, 8 * 25 * 3**25)

    def rounded(x):
        return fp.encode(fp.UNIT * x.numerator, x.denominator)

    for ln in (lo, hi):
        require(
            rounded(ln / 2**23) == center and rounded(1 / ln) == 0x3FB8AA3B,
            "base conversion constant",
        )
    for i, g in enumerate(range(center - 1, center + 2)):
        t = Fraction(fp.units(fp.mul(g, 0x3FB8AA3B)), fp.UNIT)
        # For x = t ln(2) in this interval, 1-x < exp(-x) < 1-x/2
        # puts exp2(-t) strictly inside prevOne's rounding interval.
        require(
            Fraction(1, 2**24) < t * lo < t * hi < Fraction(3, 2**25),
            "base conversion interval",
        )
        require(weights[g] == {fp.ONE - i}, "builtin boundary triplet")
    print(
        "Boundary weights in predecessor steps, RN exp2 after RN base change=1,1,1 builtin=0,1,2"
    )
