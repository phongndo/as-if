"""Challenge the binary32 softmax guard that sees only the logit peak.

For each ambiguous peak, realize every possible earlier winner and the
peak itself with a common rounded sum and a unique maximum logit. Compare
the lattice witnesses in SoftmaxSpacing.lean with a predecessor construction.
All exponents, sums and quotients use separate rounded operations.
"""

import sys
from collections import Counter
from functools import cache
from itertools import permutations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from tests.cross import binary32 as fp
from tests.observations.softmax import CUTS, G0, G1, evaluate, require, total, weight

# Logit values in units of 2^-149. One step below one has width 2^-24.
ONE = fp.UNIT
HALF = ONE // 2
U = ONE >> 24
PAD = 0xC3000000  # -128, contributing zero for every ambiguous peak
TWO = 0x40000000
TIE_SUM = 0x403FFFFE
SPLIT_SUM = 0x403FFFFF


def peaks() -> list[int]:
    """Sample both sides of every normal binade and the guard boundaries."""
    words = {0, fp.SIGN, 1, fp.SIGN | 1}
    for exponent in range(1, 255):
        for step in range(-2, 3):
            word = (exponent << 23) + step
            words.update((word, word | fp.SIGN))
    for center in (-ONE, -HALF, 0, HALF, ONE):
        words.update(fp.encode(center + step * (U // 2)) for step in range(-18, 19))
    require(len(words) == 2634, "incomplete peak sample")
    return sorted(words)


def predecessor(word: int) -> int:
    if word & fp.MASK == 0:
        return fp.SIGN | 1
    return word + 1 if word & fp.SIGN else word - 1


def exact(value: int) -> int:
    word = fp.encode(value)
    require(fp.units(word) == value, "unrepresentable logit in witness")
    return word


def check_spacing(sample: list[int]) -> None:
    wrong_left = wrong_right = wrong_size = 0
    for peak in sample:
        p = fp.units(peak)
        prev = predecessor(peak)
        gap = fp.sub(peak, prev)
        require(fp.units(gap) == p - fp.units(prev) > 0, "wrong numerical predecessor")
        for bound, cut in ((HALF, G0), (ONE, G1)):
            require((gap <= cut) == (-bound < p <= bound), "wrong peak guard")
            wrong_left += (gap <= cut) != (-bound <= p <= bound)
            wrong_right += (gap <= cut) != (-bound < p < bound)
        wrong_size += (gap <= G0) != (gap <= G1)
        require(evaluate((prev, peak)).winner == int(gap > G0), "two-class boundary")
        require(evaluate((peak, prev)).winner == 0, "peak already first")
    require((wrong_left, wrong_right, wrong_size) == (2, 2, 38), "guard controls")


def inner(peak: int, lattice: bool) -> tuple[int, int]:
    """A lower logit of weight 1 and another of weight 1-2^-24."""
    p = fp.units(peak)
    if lattice:
        early = (p - 1) // (U // 2)
        late = (p - (1 << 124) - (1 << 100) - 1) // U
        return exact(early * (U // 2)), exact(late * U)
    # Just above -1/2, rounding p-U could give exactly -1/2.
    later = exact(-HALF - U) if p == -HALF + U // 2 else fp.encode(p - U)
    return predecessor(peak), later


def active(
    peak: int, logits: tuple[int, ...], deficits: tuple[int, ...]
) -> tuple[int, ...]:
    """Check a representative before placing the same terms at every index."""
    row = evaluate((*logits, peak, PAD))
    require(
        all(fp.units(x) < fp.units(peak) for x in (*logits, PAD)), "lost unique peak"
    )
    require(
        row.weights == (*(fp.ONE - j for j in deficits), fp.ONE, 0),
        "wrong rounded witness weights",
    )
    return row.weights[:-2]


def witnesses(peak: int, lattice: bool) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """Terms forcing a tie with the earlier class or keeping the peak."""
    p = fp.units(peak)
    if -HALF < p <= HALF:
        early, late = inner(peak, lattice)
        if lattice:
            x, y = fp.units(early), fp.units(late)
            midpoint = (fp.units(G0) + fp.units(G0 + 1)) // 2
            require(
                x % (U // 2) == 0
                and 0 < p - x <= U // 2
                and y % U == 0
                and midpoint < p - y <= midpoint + U,
                "displaced inner lattice",
            )
        return active(peak, (early,), (0,)), active(peak, (late,), (1,))

    q, rem = divmod(p, U)
    require(rem == 0, "outer peak off lattice")
    # Odd offsets avoid unrepresentable logits when crossing below -1.
    # The independent construction needs this only for negative peaks.
    odd = q % 2 == 1 and (lattice or p < 0)
    tail = 7 if odd else (6 if lattice else 8)
    a, b = (3, 5) if odd else (2, 6)
    rival = exact((q - 1) * U) if lattice else predecessor(peak)
    early = active(peak, (rival, exact(p - tail * U)), (1, tail))
    late = active(peak, (exact(p - a * U), exact(p - b * U)), (a, b))
    return early, late


@cache
def normalized(weights: tuple[int, ...]) -> tuple[int, int]:
    d = total(weights)
    words = tuple(fp.divide(x, d) for x in weights)
    return d, words.index(max(words))


def check_winners(sample: list[int], lattice: bool) -> Counter[tuple[int, ...]]:
    # With the peak fixed, each weight is independent of its position.
    # Reuse arithmetic only for identical ordered tuples of rounded weights.
    counts = [0] * 7
    deficits = Counter()
    for peak in sample:
        p = fp.units(peak)
        if not -ONE < p <= ONE:
            continue
        early, late = witnesses(peak, lattice)
        deficits[tuple(fp.ONE - x for x in early + late)] += 1
        inside = -HALF < p <= HALF
        expected = TWO if inside else TIE_SUM
        for n in range(2 if inside else 3, 7):
            for k in range(1, n):
                for i in range(k + 1):
                    weights = [0] * n
                    weights[k] = fp.ONE
                    free = [j for j in range(n) if j != k and j != i]
                    if i < k:
                        weights[i] = early[0]
                        extra = early[1:]
                    else:
                        extra = late
                    for j, x in zip(free[: len(extra)], extra, strict=True):
                        weights[j] = x
                    require(
                        normalized(tuple(weights)) == (expected, i), "wrong witness"
                    )
                    counts[n] += 1
    require(
        counts[2:] == [2634, 6775, 12195, 18970, 27100], "missing index assignments"
    )
    return deficits


def associations() -> None:
    # For the first three sets of deficits the peak and predecessor tie.
    # Replacing the tail by 3 or 4 removes the tie. In the last two
    # triples neither lower class ties, even with the original denominator.
    cases = 0
    for a, b in ((1, 6), (1, 7), (1, 8), (1, 3), (1, 4), (2, 6), (3, 5)):
        expected = SPLIT_SUM if b in (3, 4) else TIE_SUM
        for order in permutations((0, a, b)):
            x, y, z = (fp.ONE - j for j in order)
            for d in (fp.add(fp.add(x, y), z), fp.add(x, fp.add(y, z))):
                require(d == expected, "three-class sum changed with grouping")
                probs = tuple(fp.divide(w, d) for w in (x, y, z))
                tied = {order[i] for i, p in enumerate(probs) if p == max(probs)}
                require(tied == ({0, 1} if a == 1 and b >= 6 else {0}), "tie set")
                cases += 1
    require(cases == 84, "missing ternary associations")


def external(sample: list[int]) -> None:
    """Allow a supplied denominator, independent of the actual class sum."""
    for k, cut in enumerate(CUTS):
        d = 0x7F7FFFFC - k
        radius = (HALF, ONE, 2 * ONE, 2 * ONE, 4 * ONE, 4 * ONE, 4 * ONE, 4 * ONE)[k]
        r = fp.divide(fp.ONE, d)
        require(
            fp.divide(weight(cut), d) == r > fp.divide(weight(cut + 1), d),
            "external cut",
        )
        for peak in sample:
            p = fp.units(peak)
            gap = fp.sub(peak, predecessor(peak))
            same = fp.divide(weight(gap), d) == r
            require(same == (-radius < p <= radius), "external peak guard")
    # A supplied subnormal denominator may overflow the reciprocal.
    require(
        fp.divide(weight(exact(8 * ONE)), 1)
        == fp.INF
        > fp.divide(weight(exact(16 * ONE)), 1),
        "reciprocal overflow",
    )


def controls() -> None:
    # Omitting the half-ulp above G0 admits its exact right midpoint.
    peak = 0xB2FFFFFF
    p = fp.units(peak)
    bad = exact(((p - U // 2 - 1) // U) * U)
    wrong = evaluate((bad, peak))
    right = evaluate((inner(peak, True)[1], peak))
    require(
        p - fp.units(bad) == (U // 2) + (1 << 100)
        and (wrong.gaps[0], wrong.winner) == (G0, 0)
        and (right.gaps[0], right.winner) == (G1, 1),
        "missed subtraction midpoint",
    )
    # One step above -1, using the even offset rounds a 6U gap to 5U.
    peak = 0xBF7FFFFF
    p = fp.units(peak)
    bad = fp.encode(p - 6 * U)
    wrong = evaluate((predecessor(peak), peak, bad))
    right = evaluate((predecessor(peak), peak, exact(p - 7 * U)))
    require(
        p - fp.units(bad) == 5 * U
        and (wrong.denominator, wrong.winner) == (SPLIT_SUM, 1)
        and (right.denominator, right.winner) == (TIE_SUM, 0),
        "missed parity counterexample",
    )


if __name__ == "__main__":
    sample = peaks()
    check_spacing(sample)
    require(
        check_winners(sample, False)
        == {(0, 1): 1317, (1, 7, 3, 5): 10, (1, 8, 2, 6): 28},
        "incomplete predecessor construction",
    )
    require(
        check_winners(sample, True)
        == {(0, 1): 1317, (1, 7, 3, 5): 20, (1, 6, 2, 6): 18},
        "incomplete lattice construction",
    )
    associations()
    external(sample)
    controls()
    print(
        "Softmax guard, 2634 peaks, 67674 index assignments per construction, lengths 2 to 6"
    )
    print(
        "Softmax guard, 84 ternary groupings, 8 external cuts, midpoint and parity controls"
    )
