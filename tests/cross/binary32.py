"""Word oracle for cross-CPU and JAX tests, using only exact integers.

Round once to nearest, ties to even, with gradual underflow. Discard flags
and compare NaNs by class. This file has no kernel imports or coefficients.
"""

from math import isqrt

SIGN = 1 << 31
ONE = 0x3F800000
INF = 0x7F800000
QNAN = 0x7FC00000
MASK = SIGN - 1
UNIT = 1 << 149


def matches(got: int, expected: int) -> bool:
    return got == expected or (expected & MASK) > INF and (got & MASK) > INF


def units(word: int) -> int:
    """Value of a finite binary32 word in units of 2^-149."""
    exp, frac = divmod(word & MASK, 1 << 23)
    if exp == 255:
        raise ValueError("nonfinite")
    mag = ((frac | (1 << 23)) << (exp - 1)) if exp else frac
    return -mag if word & SIGN else mag


def encode(n: int, d: int = 1, minus_zero: bool = False) -> int:
    """Encode n/d subnormal units. A carry across a binade increments the code."""
    sign = SIGN if n < 0 or (n == 0 and minus_zero) else 0
    n = abs(n)
    shift = max(0, (n // d).bit_length() - 24)
    q, r = divmod(n, d << shift)
    mid = (r << 1) - (d << shift)
    mag = (shift << 23) + q + (mid > 0 or (mid == 0 and q & 1))
    return sign | min(INF, mag)


def fma(a: int, b: int, c: int) -> int:
    x, y, z = a & MASK, b & MASK, c & MASK
    if max(x, y, z) > INF:
        return QNAN
    sign = (a ^ b) & SIGN
    if INF in (x, y):
        if not x or not y or (z == INF and (c & SIGN) != sign):
            return QNAN
        return sign | INF
    if z == INF:
        return c
    return encode(units(a) * units(b) + UNIT * units(c), UNIT, sign == c == SIGN)


def mul(a: int, b: int) -> int:
    # A zero addend with product sign preserves the sign of a zero product.
    return fma(a, b, (a ^ b) & SIGN)


def add(a: int, b: int) -> int:
    return fma(a, ONE, b)


def sub(a: int, b: int) -> int:
    return add(a, b ^ SIGN)


def divide(a: int, b: int) -> int:
    x, y = a & MASK, b & MASK
    sign = (a ^ b) & SIGN
    if max(x, y) > INF or x == y == INF or x == y == 0:
        return QNAN
    if not y or x == INF:
        return sign | INF
    if not x or y == INF:
        return sign
    return sign | encode(UNIT * units(x), units(y))


def root(word: int, *, reciprocal: bool = False) -> int:
    """Compare sqrt(n/d) to the cell midpoint by squaring. No host sqrt."""
    if not word & MASK:
        return (word | INF) if reciprocal else word
    if word == INF:
        return 0 if reciprocal else INF
    if word > INF:
        return QNAN
    x = units(word)
    n, d = (UNIT**3, x) if reciprocal else (x * UNIT, 1)
    lower = isqrt(n // d)
    shift = max(0, lower.bit_length() - 24)
    q = lower >> shift
    side = 4 * n - d * (((2 * q + 1) << shift) ** 2)
    return (shift << 23) + q + (side > 0 or (side == 0 and q & 1))


def rsqrt(word: int) -> int:
    return root(word, reciprocal=True)
