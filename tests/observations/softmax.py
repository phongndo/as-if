"""Exact checks for least-index argmax after rounded binary32 softmax.

The prefix experiment reveals the global peak and its index before an
ordered pass. The decoder receives the rounded subtotal and the suffix,
but cannot reread the prefix. The giant sum trees are symbolic witnesses
for arbitrary denominators, separate from the left-to-right softmax cases.
"""

import sys
from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
from typing import NamedTuple

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from tests.cross import binary32 as fp

# Largest rounded gaps whose exponentials are at most k words below one.
# Independently derive each cut by searching with directed rational bounds.
CUTS = (
    0x33000000,
    0x33C00000,
    0x34200000,
    0x34600001,
    0x34900001,
    0x34B00001,
    0x34D00002,
    0x34F00003,
)
G0, G1 = CUTS[:2]
NEAR = 0x33800000  # 2^-24
HALF = 0x3F317218  # gap giving weight 1/2
THREE_QUARTERS = 0x3E934B11  # gap giving weight 3/4
EMPTY = 0x43000000  # gap 128, weight +0
TAILS = (0x35000000, 0x34800000)  # 2^-21 and 2^-22
SHORT_TAILS = (TAILS[1], 0x34000000)  # 2^-22 and 2^-23


def require(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


@cache
def weight(gap: int) -> int:
    """Round exp(-gap) once. No host floating-point or exponential calls."""
    require(0 <= gap <= fp.INF, "invalid gap magnitude")
    if gap == fp.INF:
        return 0
    x = Fraction(fp.units(gap), fp.UNIT)
    partial = term = Fraction(1)
    for k in range(1, 257):
        term *= x / k
        partial += term
        if partial > 1 << 150:
            return 0  # The reciprocal is strictly below half a subnormal.
        if k + 1 > x:
            # All subsequent ratios are at most x/(k+1). Invert both
            # bounds on exp(x) before rounding to binary32.
            upper = partial + term * x / (k + 1 - x)
            lo = fp.encode(fp.UNIT * upper.denominator, upper.numerator)
            hi = fp.encode(fp.UNIT * partial.denominator, partial.numerator)
            if lo == hi:
                return lo
    raise ValueError(f"unresolved exp(-gap) at {gap:08x}")


def check_cuts() -> None:
    for k, cut in enumerate(CUTS):
        lo, hi = 0, fp.ONE
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if weight(mid) >= fp.ONE - k:
                lo = mid
            else:
                hi = mid
        require(lo == cut, f"wrong gap endpoint {k}")
        for gap in (cut - 1, cut, cut + 1):
            require(weight(gap) == fp.ONE - k - (gap > cut), "gap neighborhood")
    require(
        tuple(weight(g) for g in (0, G0, NEAR, HALF, EMPTY, *TAILS))
        == (fp.ONE, fp.ONE, fp.ONE - 1, 0x3F000000, 0, fp.ONE - 8, fp.ONE - 4),
        "prefix or suffix weight",
    )
    require(
        weight(THREE_QUARTERS) == 0x3F400000 and weight(SHORT_TAILS[1]) == fp.ONE - 2,
        "short-prefix weight",
    )


def ties(a: int, d: int) -> bool:
    """Test the lower midpoint of RN(1/d) by integer cross multiplication."""
    r = fp.divide(fp.ONE, d)
    # At the overflow cut use the virtual successor of maxFinite.
    high = fp.UNIT << 128 if r == fp.INF else fp.units(r)
    diff = 2 * fp.units(a) * fp.UNIT - fp.units(d) * (high + fp.units(r - 1))
    return diff > 0 or (diff == 0 and r % 2 == 0)


def tree_sum(n: int, a: int, powers: list[int]) -> int:
    """A sum of a and n-1 ones. A subtree of 2^j ones gives powers[j]."""
    value = a
    for j in range(5):
        value = fp.add(value, powers[j])
    require(value == powers[5], "near-one deficit survived 32 leaves")
    for j in range((n - 32).bit_length()):
        if (n - 32) >> j & 1:
            value = fp.add(value, powers[j])
    return value


def check_denominators() -> None:
    # Both sides of all normal binade boundaries, reciprocal overflow,
    # the least positive denominator and the final eleven finite words.
    ds = {1, 0x001FFFFF, 0x00200000, 0x00200001, *range(0x7F7FFFF5, fp.INF)}
    for e in range(1, 255):
        ds.update((e << 23) + delta for delta in (-1, 0, 1))
    require(len(ds) == 777, "incomplete denominator set")
    for d in ds:
        r = fp.divide(fp.ONE, d)
        lo, hi = 0, fp.ONE
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if ties(mid, d):
                hi = mid
            else:
                lo = mid
        require(
            fp.divide(lo, d) < r == fp.divide(hi, d),
            f"wrong numerator threshold at {d:08x}",
        )
        if r != fp.INF:
            bound = 1 if r >= 1 << 23 else 7
            require(fp.ONE - hi <= bound, "too many tying predecessors")
    require(ties(fp.ONE - 1, 0x7E800000), "lost midpoint at minNormal")
    require(ties(fp.ONE - 8, 1), "ignored reciprocal overflow")

    # With subnormal peak probabilities, every k from 0 to 7 occurs.
    # Construct a legal (astronomical) addition tree without expanding it.
    powers = [fp.ONE]
    for j in range(1, 128):
        powers.append(fp.add(powers[-1], powers[-1]))
        require(fp.units(powers[-1]) == fp.UNIT << j, "power-of-two subtree")
    for k, cut in enumerate(CUTS):
        d = 0x7F7FFFFC - k
        n = fp.units(d) // fp.UNIT
        require(fp.divide(fp.ONE, d) == 0x00200001, "changed subnormal peak")
        for gap in (cut, cut + 1):
            a = weight(gap)
            require(tree_sum(n, a, powers) == d, "unreachable tree denominator")
            require(
                ties(a, d) == (gap == cut) == (fp.divide(a, d) == 0x00200001),
                "subnormal tie threshold",
            )


def first(gaps: tuple[int, ...], cut: int) -> int:
    return next((i for i, g in enumerate(gaps) if g <= cut), len(gaps))


def total(words: tuple[int, ...]) -> int:
    result = 0
    for w in words:
        result = fp.add(result, w)
    return result


class Row(NamedTuple):
    gaps: tuple[int, ...]
    weights: tuple[int, ...]
    denominator: int
    probabilities: tuple[int, ...]
    winner: int


def evaluate(logits: tuple[int, ...]) -> Row:
    peak = max(logits, key=fp.units)
    gaps = tuple(fp.sub(peak, x) & fp.MASK for x in logits)
    weights = tuple(map(weight, gaps))
    d = total(weights)
    require(fp.ONE <= d <= 0x4B800000, "serial normalizer outside [1, 2^24]")
    probabilities = tuple(fp.divide(a, d) for a in weights)
    peak_probability = max(probabilities)
    winner = probabilities.index(peak_probability)
    cut = G1 if ties(fp.ONE - 1, d) else G0
    require(winner == first(gaps, cut), "wrong earliest qualifying index")
    for g, p in zip(gaps, probabilities, strict=True):
        require((g <= cut) == (p == peak_probability), "wrong tie membership")
    return Row(gaps, weights, d, probabilities, winner)


def check_triples() -> None:
    # Keep every logit and the tie policy fixed. Moving one parenthesis
    # changes which of the first two classes wins.
    row = evaluate((0xB3800000, 0, 0xB5900000))
    a, b, c = row.weights
    right = fp.add(a, fp.add(b, c))
    require(
        (row.denominator, right, row.winner) == (0x403FFFFC, 0x403FFFFB, 0)
        and row.probabilities[:2] == (0x3EAAAAAE, 0x3EAAAAAE)
        and fp.divide(c, right) < fp.divide(a, right) == 0x3EAAAAAE
        and fp.divide(b, right) == 0x3EAAAAAF,
        "lost association counterexample",
    )
    # Same top two logits and same rounded maximum probability. Changing
    # the third logit by itself makes the earliest winner switch.
    rows = [evaluate((fp.SIGN | NEAR, 0, fp.SIGN | z)) for z in TAILS]
    require(
        [(r.denominator, r.probabilities, r.winner) for r in rows]
        == [
            (0x403FFFFE, (0x3EAAAAAC, 0x3EAAAAAC, 0x3EAAAAA7), 0),
            (0x403FFFFF, (0x3EAAAAAB, 0x3EAAAAAC, 0x3EAAAAA9), 1),
        ],
        "lost logit argmax counterexample",
    )
    cases = naive = exponential = late = strict = loose = 0
    for gap, z in product((G0 - 1, G0, G0 + 1, NEAR, G1 - 1, G1, G1 + 1), TAILS):
        x = (fp.SIGN | gap, 0, fp.SIGN | z)
        # The successor of G1 drops a second word. The final addition
        # then lands on a midpoint for either tail and chooses the even d.
        d = 0x403FFFFE if z == TAILS[0] or gap > G1 else 0x403FFFFF
        cut = G1 if d == 0x403FFFFE else G0
        for order in permutations(range(3)):
            row = evaluate(tuple(x[i] for i in order))
            peak, near = order.index(1), order.index(0)
            expected = min(peak, near) if gap <= cut else peak
            a, b, c = row.weights
            require(row.winner == expected, "wrong class after permutation")
            require(
                row.denominator == d == fp.add(a, fp.add(b, c)), "association drift"
            )
            # Count actual wrong decisions under five tempting alternatives.
            p = row.probabilities
            naive += peak != row.winner
            exponential += row.weights.index(max(row.weights)) != row.winner
            late += 2 - p[::-1].index(max(p)) != row.winner
            strict += first(row.gaps, cut - 1) != row.winner
            loose += first(row.gaps, cut + 1) != row.winner
            cases += 1
    require(cases == 84, "missing gap, suffix or permutation")
    require(
        (naive, exponential, late, strict, loose) == (24, 12, 48, 6, 9),
        "lost three-class negative control",
    )


def send(gaps: tuple[int, ...]) -> tuple[int, int]:
    """The left-fold subtotal is independently available to the decoder."""
    if len(gaps) <= 1:
        return (0, 0)  # one symbol
    pair = first(gaps, G1), first(gaps, G0)
    return (2, 2) if len(gaps) == 2 and pair == (0, 1) else pair


def recover(m: int, subtotal: int, code: tuple[int, int]) -> tuple[int, int]:
    if m == 1:
        return int(subtotal < fp.ONE - 1), int(subtotal < fp.ONE)
    if m == 2 and code == (2, 2):
        # (0,1) has weights predecessor and one. Two misses each have
        # weight at most ONE-2 and cannot produce their rounded subtotal.
        return (0, 1) if subtotal == 0x40000000 else (2, 2)
    return code


def check_encoding() -> None:
    # Include signed zero, both near-one weights, the next lower weight,
    # two fillers and an underflow. Try every string through length four.
    alphabet = (0, G0, NEAR, G1 + 1, THREE_QUARTERS, HALF, EMPTY)
    cases = switches = 0
    for m, size in enumerate((1, 1, 5, 10, 15)):
        codes = set()
        for gaps in product(alphabet, repeat=m):
            xs = tuple(fp.SIGN | g for g in gaps)
            code = send(gaps)
            codes.add(code)
            subtotal = total(tuple(map(weight, gaps)))
            i1, i0 = recover(m, subtotal, code)
            require((i1, i0) == (first(gaps, G1), first(gaps, G0)), "bad prefix code")
            answers = []
            for z in SHORT_TAILS if m == 2 else TAILS:
                # A miss selects the peak in the first suffix position.
                d = fp.add(fp.add(subtotal, fp.ONE), weight(z))
                guess = i1 if ties(fp.ONE - 1, d) else i0
                row = evaluate(xs + (0, fp.SIGN | z))
                require((guess, d) == (row.winner, row.denominator), "prefix decoder")
                answers.append(guess)
            switches += answers[0] != answers[1]
            cases += 1
        require(len(codes) == size, "prefix alphabet size")
    require((cases, switches) == (2801, 254), "seven-gap prefix sweep")


def prefix(m: int, i1: int, i0: int) -> tuple[int, ...]:
    """Realize the two indices with subtotal 3/2 for m=2 and 2 otherwise."""
    gaps = [EMPTY] * m
    if i1 < i0:
        gaps[i1] = NEAR
    if i0 < m:
        gaps[i0] = G0
    if i1 == m:
        fill = (THREE_QUARTERS, THREE_QUARTERS) + (() if m == 2 else (HALF,))
    elif i1 == i0 or i0 == m:
        fill = (HALF,) if m == 2 else (HALF, HALF)
    else:
        fill = ()
    spare = [i for i, g in enumerate(gaps) if g == EMPTY]
    for i, g in zip(spare[: len(fill)], fill, strict=True):
        gaps[i] = g
    return tuple(fp.SIGN | g for g in gaps)


def check_prefixes() -> None:
    cases = pairs = same_i1 = same_i0 = 0
    for m in range(2, 13):
        if m == 2:
            tails, denominators = SHORT_TAILS, (0x405FFFFF, 0x40600000)
            subtotal, peak = 0x3FC00000, 0x3E924925
        else:
            tails, denominators = TAILS, (0x407FFFFE, 0x407FFFFF)
            subtotal, peak = 0x40000000, 0x3E800001
        outputs = {}
        for message in combinations_with_replacement(range(m + 1), 2):
            if m == 2 and message == (0, 1):
                continue  # its subtotal is 2, so reuse the (2,2) symbol
            xs = prefix(m, *message)
            answers = []
            for z, expected in zip(tails, denominators, strict=True):
                row = evaluate(xs + (0, fp.SIGN | z))
                gaps = row.gaps[:m]
                require(send(gaps) == message, "prefix roles")
                require(
                    all(g > 0 for g in gaps)
                    and total(row.weights[:m]) == subtotal
                    and row.denominator == expected
                    and max(row.probabilities) == peak,
                    "leaked information through peak or subtotal",
                )
                answers.append(row.winner)
            require(tuple(answers) == message, "suffix failed to select its index")
            outputs[message] = tuple(answers)
            cases += 1
        size = 5 if m == 2 else (m + 1) * (m + 2) // 2
        require(len(outputs) == size, "incomplete prefix family")
        for a, b in combinations(outputs, 2):
            require(outputs[a] != outputs[b], "merged two distinguishable prefixes")
            # Retaining only one index loses the other suffix's answer.
            same_i1 += a[0] == b[0] and outputs[a][1] != outputs[b][1]
            same_i0 += a[1] == b[1] and outputs[a][0] != outputs[b][0]
            pairs += 1
    require((cases, pairs) == (450, 13096), "prefix coverage")
    require((same_i1, same_i0) == (1362, 1363), "lost one-index collision")


def controls() -> None:
    # Real subtraction is just above G0, rounded subtraction equals G0.
    x, y = fp.SIGN | G0, 0x27000000  # -2^-25, 2^-49
    row = evaluate((x, y))
    require(
        fp.units(y) - fp.units(x) > fp.units(G0)
        and row.gaps == (G0, 0)
        and row.winner == 0,
        "unrounded subtraction or strict cutoff",
    )
    row = evaluate((fp.SIGN | (fp.INF - 1), fp.INF - 1))
    require(row.gaps == (fp.INF, 0) and row.winner == 1, "subtraction overflow")
    require(fp.add(0x4B800000, fp.ONE) == 0x4B800000, "serial saturation tie")
    require(not ties(fp.ONE - 2, 0x403FFFFE), "overextended normal tie")
    require(ties(fp.ONE - 7, 0x7F7FFFF5), "normal cutoff used on a subnormal")


if __name__ == "__main__":
    check_cuts()
    check_denominators()
    check_triples()
    check_encoding()
    check_prefixes()
    controls()
    print(
        "Softmax, 8 gap cuts, 777 denominators, 16 symbolic trees, 84 three-class cases"
    )
    print(
        "Softmax prefixes with subtotal, 1/1/5 messages at lengths 0/1/2,"
        " all (m+1)(m+2)/2 index pairs at lengths 3 to 12"
    )
    print(
        "Softmax, 450 fixed-subtotal prefixes, 13096 pairs separated,"
        " 2801 prefixes over seven gaps, 254 suffix switches"
    )
