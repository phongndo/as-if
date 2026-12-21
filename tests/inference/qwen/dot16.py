"""Exact finite dots on FP16 or BF16 words, independent of tensor kernels.

One round, nearest ties even. Treat an exact zero sum as +0. Return both
the direct 16-bit value and the result via a single binary32 rounding.
Neither models the intermediate roundings of a tensor or vector unit.
"""


def decode(word, frac, bias):
    exp, mantissa = divmod(word & ((bias + 1) * (2 << frac) - 1), 1 << frac)
    if exp > 2 * bias:
        raise ValueError("nonfinite input")
    if exp:
        mantissa = (mantissa + (1 << frac)) << (exp - 1)
    return -mantissa if word >> (frac + bias.bit_length() + 1) else mantissa


def rounded(n, exponent, frac, bias):
    """Return RN(n * 2^exponent). Include gradual underflow and overflow."""
    if not n:
        return 0
    shift = frac + 1 + bias.bit_length()
    sign = (1 << shift) if n < 0 else 0
    n = abs(n)
    low = 1 - bias - frac
    grid = max(low, n.bit_length() - 1 + exponent - frac)
    if grid > exponent:
        scale = 1 << (grid - exponent)
        q, rem = divmod(n, scale)
        q += 2 * rem > scale or 2 * rem == scale and q & 1
    else:
        q = n << (exponent - grid)
    return sign | min(((grid - low) << frac) + q, (2 * bias + 1) << frac)


def dot(x, y, bf):
    f, b = (7, 127) if bf else (10, 15)
    low = 1 - b - f
    total = sum(
        decode(int(a), f, b) * decode(int(c), f, b) for a, c in zip(x, y, strict=True)
    )
    result = rounded(total, 2 * low, f, b)
    wide = rounded(total, 2 * low, 23, 127)
    if wide & 0x7FFFFFFF == 0x7F800000:
        via = (wide >> 16 & 0x8000) | ((2 * b + 1) << f)
    else:
        via = rounded(decode(wide, 23, 127), -149, f, b)
        if wide == 0x80000000:
            via = 0x8000
    return result, via
