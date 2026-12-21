"""Integer reference for ordered FP32 squares, binary64 sum and division.

The returned mean and all operations after the division are binary32.
Round each step to nearest, ties to even. Compare NaNs by class only.
"""

from math import isqrt

from ordered_sq import INF, QNAN, SIGN, N, nearest, units

DINF = 0x7FF0000000000000
DNAN = DINF + (1 << 51)
EPS = 0x358637BD  # nearest binary32 to 1/1_000_000


def rounded(num, den, bits=23, limit=INF):
    """Nonnegative num/den in the target format's subnormal units."""
    shift = max(0, (num // den).bit_length() - bits - 1)
    step = den << shift
    q, r = divmod(num, step)
    if 2 * r > step or (2 * r == step and q & 1):
        q += 1
    return min(limit, q + (shift << bits))


def wide_units(w):
    e, m = divmod(w, 1 << 52)
    return (m + ((1 << 52) if e else 0)) << max(0, e - 1)


def mean(total, n):
    if total >= DINF:
        return INF if total == DINF else QNAN
    q = rounded(wide_units(total), n, 52, DINF)
    return rounded(wide_units(q), 1 << 925)


def square_total(row):
    """The sum stays a multiple of 2^-149. Round to 53 bits after each add."""
    s = 0
    infinite = False
    for w in row:
        x = w & (SIGN - 1)
        if x > INF:
            return DNAN
        y = INF if x == INF else nearest(units(x) ** 2)
        if y == INF:
            infinite = True
        if infinite:
            continue
        s += units(y)
        k = s.bit_length() - 53
        if k > 0:
            high, low = divmod(s, 1 << k)
            half = 1 << (k - 1)
            if low > half or (low == half and high & 1):
                high += 1
            s = high << k
    return DINF if infinite else rounded(s << 925, 1, 52, DINF)


def root(w):
    """sqrt in subnormal units, using an exact squared midpoint test."""
    rad = units(w) << 149
    low = isqrt(rad)
    k = max(0, low.bit_length() - 24)
    q = low >> k
    half_squared = ((2 * q + 1) << k) ** 2
    if 4 * rad > half_squared or (4 * rad == half_squared and q & 1):
        q += 1
    return q + k * N


def scale(m, eps=EPS):
    if m > INF:
        return QNAN
    if m == INF:
        return 0
    add = rounded(units(m) + units(eps), 1)
    if add == INF:
        return 0
    if add == 0:
        return INF
    return rounded(1 << 298, units(root(add)))


def product(a, b):
    x, y = a & (SIGN - 1), b & (SIGN - 1)
    sign = (a ^ b) & SIGN
    if x > INF or y > INF or (max(x, y) == INF and min(x, y) == 0):
        return QNAN
    if x == INF or y == INF:
        return sign | INF
    return sign | nearest(units(x) * units(y))


def reference(row, eps=EPS):
    m = mean(square_total(row), len(row))
    a = scale(m, eps)
    return m, a, tuple(product(x, a) for x in row)
