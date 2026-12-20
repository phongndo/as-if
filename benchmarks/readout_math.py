"""Independent integer replay for the finite activation and RMSNorm captures.

Use Python integers in units of 2^-149 for singles and 2^-1074 for doubles.
Do not use a host floating-point exponential, square root, division or FMA.
"""

from functools import lru_cache
from math import isqrt
from struct import pack

from greedy import require, words

Q = 1 << 149
GAP = 1074 - 149
SIGN = 1 << 31
ONE = 0x3F800000


def rounded(z, d=1, bits=24, negative_zero=False):
    """Nearest-even encoding of a rational number of subnormal units."""
    n = abs(z)
    shift = max(0, (n // d).bit_length() - bits)
    divisor = d << shift
    a, b = divmod(n, divisor)
    code = (shift << (bits - 1)) + a + (2 * b > divisor or (2 * b == divisor and a & 1))
    if bits == 53:
        require(
            z >= 0 and code < 0x7FF0000000000000, "unexpected binary64 sum or quotient"
        )
        return code
    require(bits == 24 and code < 0x7F800000, "nonfinite binary32 result")
    return code | (SIGN if z < 0 or (not z and negative_zero) else 0)


def units(x, bits=24):
    exp, mant = divmod(x & (SIGN - 1) if bits == 24 else x, 1 << (bits - 1))
    require(exp < (255 if bits == 24 else 2047), "nonfinite input")
    if exp:
        mant = (mant + (1 << (bits - 1))) << (exp - 1)
    return -mant if bits == 24 and x & SIGN else mant


def mul(x, y):
    return rounded(units(x) * units(y), Q, negative_zero=bool((x ^ y) & SIGN))


def add(x, y):
    return rounded(units(x) + units(y), negative_zero=x == y == SIGN)


def fma(x, y, z):
    return rounded(
        units(x) * units(y) + Q * units(z),
        Q,
        negative_zero=z == SIGN and bool((x ^ y) & SIGN),
    )


def bf16(data):
    raw = memoryview(data).cast("I")

    def narrow(x):
        require(x % SIGN < 0x7F800000, "nonfinite conversion")
        hi, lo = divmod(x, 65536)
        return hi + (lo > 32768 or (lo == 32768 and hi & 1))

    return pack(f"<{len(raw)}H", *map(narrow, raw))


@lru_cache(maxsize=65536)
def swiglu(up, gate):
    x = add(0, gate ^ SIGN)
    t = fma(x, 0x3FB8AA3B, 0x4B400000)
    n = add(t, 0xCB400000)
    e, rem = divmod(units(n), Q)
    require(rem == 0 and abs(e) <= 192, "SwiGLU alternate path")
    b = fma(n, 0xB5BFBE8E, fma(n, 0xBF317200, x))
    u = mul(b, b)
    p = fma(b, 0x3C072010, 0x3D2B9F17)
    q = fma(b, 0x3E2AAF33, 0x3EFFFEDB)
    r = fma(b, 0x3F7FFFF6, ONE)
    poly = fma(u, fma(u, p, q), r)
    require(poly < SIGN, "negative polynomial")
    approx = rounded(units(poly) << max(e, 0), 1 << max(-e, 0))
    denom = add(approx, ONE)
    return mul(rounded(units(gate) * Q, units(denom), negative_zero=gate == SIGN), up)


def activation(up, gate):
    xs, ys = (memoryview(t).cast("I") for t in (up, gate))
    return words(tuple(swiglu(a, b) for a, b in zip(xs, ys, strict=True)))


def root(x):
    """Compare the exact square with the squared rounding midpoint."""
    z = Q * units(x)
    s = isqrt(z)
    code = rounded(s)
    if units(code) > s:
        code -= 1
    mid = units(code) + units(code + 1)
    return code + (mid * mid < 4 * z or (mid * mid == 4 * z and code & 1))


@lru_cache(maxsize=64)
def norm(src, weight, eps):
    xs, ws = (memoryview(t).cast("I") for t in (src, weight))
    total = 0
    for x in xs:
        term = units(mul(x, x)) << GAP
        total = rounded(units(total, 53) + term, bits=53)
    wide = rounded(units(total, 53), len(xs), bits=53)
    mean = rounded(units(wide, 53), 1 << GAP)
    denom = root(add(eps, mean))
    scale = rounded(Q * Q, units(denom))
    out = words(tuple(mul(mul(x, scale), w) for x, w in zip(xs, ws, strict=True)))
    return out, (total, wide, mean, denom, scale)
