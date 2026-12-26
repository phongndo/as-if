"""Independent integer checks of widened binary hypot in nearest-even mode.

Use units in which the narrow midpoints in one binade are odd k between
P = 2^p and 2P. A hit (d, n, k, X) has legs X and n / 2^d. The small
search has unbounded exponents. The other checks specialize to binary32.
No archive, generator or native floating-point operations are needed.
"""

from bisect import bisect_right
from fractions import Fraction
from math import gcd, isqrt

P = 1 << 24


def _midpoint(p: int, d: int, square: int) -> int:
    """Round square / 4^d to 2p+5 bits, then round its root to that width.

    Both products are exact. Return the odd midpoint or zero for a miss.
    """
    width = 2 * p + 5
    drop = square.bit_length() - width
    if drop > 0:
        step = 1 << drop
        q, r = divmod(square, step)
        if 2 * r > step or (2 * r == step and q & 1):
            q += 1
        square = q << drop

    # All calls have d < p and root < 3P. In units of one wide ulp the
    # radicand is an integer, so sqrt cannot equal an integer plus 1/2.
    bits = width - 1 - (square.bit_length() - 1) // 2
    radicand = square << (2 * bits)
    floor = isqrt(radicand)
    rounded = floor + (radicand > floor * (floor + 1))
    k, tail = divmod(rounded, 1 << (bits + d))
    return k if tail == 0 and k & 1 and 1 << p < k < 2 << p else 0


def small(p: int) -> list[tuple[int, int, int, int]]:
    """All widened midpoint hits, including correct roundings and true ties.

    Order the inputs by magnitude during enumeration. Return integral hits
    with the odd leg first, fractional hits with the reduced numerator first.
    """
    if not 3 <= p <= 10:
        raise ValueError("expected precision 3 through 10")
    base = 1 << p
    # The larger leg x must be in [P/2, 2P) by monotonicity. It is integral.
    # For y² <= x the exactly representable (x+1/2)² bounds the wide sum,
    # so the wide root cannot reach the next integer. Thus y >= 1 suffices.
    # Generate every narrow y in [1, 2P) in units of 2^-(p-1).
    grid = p - 1
    squares = [
        (mantissa << exponent) ** 2
        for exponent in range(p + 1)
        for mantissa in range(base // 2, base)
    ]
    hits = []
    for x in (*range(base // 2, base), *range(base, 2 * base, 2)):
        xx = x * x << (2 * grid)
        start = bisect_right(squares, max(x, base**2 - x * x) << (2 * grid))
        stop = bisect_right(squares, xx)
        for yy in squares[start:stop]:
            k = _midpoint(p, grid, xx + yy)
            if not k:
                continue
            y = Fraction(isqrt(yy), 1 << grid)
            d = y.denominator.bit_length() - 1
            n = y.numerator
            if d == 0 and x * x + n * n != k * k:
                raise ValueError("integral hit without a true tie")
            hits.append((0, x, k, n) if d == 0 and x & 1 else (d, n, k, x))
    return sorted(hits)


def pythagorean() -> dict[str, int]:
    """Count binary32 true ties by primitive triples and odd scale factors.

    Only the odd leg has to lie below P. Every such tie has scales from
    e = -125 (unit = least subnormal) through 127, including overflow.
    """
    total = odd_larger = overflow = 0
    for a in range(1, isqrt(P) + 1):
        for b in range(a + 1, isqrt(2 * P - 1 - a * a) + 1, 2):
            odd, hyp = b * b - a * a, b * b + a * a
            lo = P // hyp
            hi = min((2 * P - 1) // hyp, (P - 1) // odd)
            if hi <= lo or gcd(a, b) != 1:
                continue
            count = (hi + 1) // 2 - (lo + 1) // 2
            total += count
            if odd > 2 * a * b:
                odd_larger += count
            overflow += hi * hyp == 2 * P - 1
    return {
        "normalized": total,
        "odd_larger": odd_larger,
        "pairs": 253 * total,
        "overflow": overflow,
    }


def d11() -> dict[str, int]:
    """Count all hits with the largest possible binary32 denominator.

    The square residual is below 1/2 by the two half-ulp bounds (1/16
    for addition and less than 1/8 on squaring the root interval). Thus
    k²-X² is the nearest integer to Y². It is at least 2P+1, but Y² is
    below 4P-7, forcing k-X = 1. Binary32 scales run from -114 to 127.
    """
    total = too_low = too_high = 0
    for n in range((isqrt(2 * P << 22) + 1) | 1, P, 2):
        yy = n * n
        diff = (yy + (1 << 21)) >> 22
        if diff % 4 != 1:
            continue
        k = (diff + 1) // 2
        if _midpoint(24, 11, ((k - 1) ** 2 << 22) + yy) != k:
            continue
        total += 1
        if yy > diff << 22:
            too_low += k % 4 == 1
        else:
            too_high += k % 4 == 3
    wrong = too_low + too_high
    return {
        "normalized": total,
        "too_low": too_low,
        "too_high": too_high,
        "wrong": wrong,
        "pairs": 242 * total,
        "wrong_pairs": 242 * wrong,
    }


def endpoints() -> dict[str, int]:
    """Challenge both sum spacings, real input witnesses and overflow."""
    # Synthetic exact sums also test the unreachable 3/32 equality.
    thresholds = 0
    for k, edge, inclusive in ((P + 1, 6, False), (23726567, 4, True)):
        for side in (-1, 1):
            for offset in (-1, 0, 1):
                square = (k * k << 6) + side * (edge + offset)
                expected = offset < 0 or (inclusive and offset == 0)
                if (_midpoint(24, 3, square) == k) != expected:
                    raise ValueError(f"sum endpoint {k} {side} {offset}")
                thresholds += 1

    # (d, n, k, X, residual numerator). Includes odd X, both midpoint
    # parities on the inclusive edge and the two exact overflow ties.
    top = 2 * P - 1
    cases = (
        (2, 1288769, P + 1, 16774123, 1),
        (2, 10721527, 23726573, 23574686, 1),
        (2, 1712969, 23726567, 23722702, 1),
        (6, 7363991, 23726567, 23726288, -239),
        (0, 1413631, top, 33524640, 0),
        (0, 12091519, top, 31300080, 0),
    )
    for d, n, k, x, delta in cases:
        square = (x * x << (2 * d)) + n * n
        if square - (k * k << (2 * d)) != delta or _midpoint(24, d, square) != k:
            raise ValueError(f"missed witness {d} {n} {k} {x}")

    # At overflow X is even. For d >= 2 the only possible odd n is
    # within one unit of sqrt(top²-X²)*2^d by the coarse residual bound.
    # d = 1 is excluded by the stronger 1/16 + 1/8 bound above.
    for d in range(2, 12):
        limit = isqrt(top * top - (P >> d) ** 2)
        for x in range(top - 1, limit, -2):
            n = isqrt((top * top - x * x) << (2 * d)) | 1
            if n < P and _midpoint(24, d, (x * x << (2 * d)) + n * n) == top:
                raise ValueError(f"fractional overflow hit {d} {n} {x}")
    return {"thresholds": thresholds, "witnesses": len(cases), "overflow_inexact": 0}


def visits() -> int:
    """Count all X candidates independently, with no binade splitting."""
    # d >= 2 puts the fractional leg below P/4. For the range of cuts
    # in this binade, the other end is automatic at X=k-1, since even
    # that difference of squares exceeds 2P.
    total = 0
    for k in range(P + 1, 2 * P, 2):
        first = isqrt(k * k - P * P // 16) + 1
        total += max(P - first, 0)
        total += (k - 1) // 2 - (max(P, first) - 1) // 2
    return total
