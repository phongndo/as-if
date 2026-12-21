"""Single 16-slot tile in the project's power-of-two attention algorithm.

Integer binary32 with one rounding per stated operation. The exponent and
polynomial design are part of the target order. This does not evaluate ideal
softmax or test where the observed Q/K/V came from.
"""

from fractions import Fraction
from struct import pack

from binary32 import ONE, SIGN, UNIT, add, divide, encode, fma, mul, sub, units


def rotations(x, y, c, s):
    """Even lane with separate products, fused first and fused second."""
    a, b = mul(x, c), mul(y, s)
    return sub(a, b), fma(x, c, b ^ SIGN), fma(y ^ SIGN, s, a)


def tree(words):
    size = len(words)
    if size == 1:
        return words[0]
    if size == 0 or size % 2:
        raise ValueError("need power-of-two leaves")
    # Split by parity at the root. Deepest pairs are half a tile apart.
    return add(tree(words[::2]), tree(words[1::2]))


def coefficient(t):
    n = units(add(t, 0x3F000000)) // UNIT
    if not -(1 << 20) < n < (1 << 20):
        raise ValueError("outside small exponent fixture")
    f = sub(t, encode(n * UNIT))
    square = mul(f, f)
    # Estrin evaluation of the specified rounded degree-seven polynomial.
    block = fma(0x377FEBC9, f, 0x39218499)
    for odd, even in [(0x3AAEC3FF, 0x3C1D955B), (0x3D635847, 0x3E75FDF0)]:
        block = fma(block, square, fma(odd, f, even))
    return n, fma(fma(block, f, 0x3F317218), f, ONE)


def attend(q, keys, values):
    """One head of width 64 with nonempty, unpadded rows in time order."""
    n = len(keys) // 64
    if not (1 <= n <= 16 and len(q) == 64 and len(keys) == len(values) == 64 * n):
        raise ValueError("wrong attention dimensions")
    dots = [
        tree([mul(x, y) for x, y in zip(q, keys[i : i + 64], strict=True)])
        for i in range(0, len(keys), 64)
    ]
    ts = [mul(mul(d, 0x3E000000), 0x3FB8AA3B) for d in dots]
    terms = [coefficient(t) for t in ts]
    peak = max(e for e, _ in terms)
    w = [encode(units(p), 1 << (peak - e)) for e, p in terms]
    padding = [0] * (16 - n)
    den = tree(w + padding)
    inv = divide(ONE, den)
    out = []
    for i in range(64):
        column = [mul(a, v) for a, v in zip(w, values[i::64], strict=True)]
        out.append(mul(tree(column + padding), inv))
    return out, (dots, ts, w, den, inv)


def q8(words):
    """Exact ratios to nearest integer, using independent rational rounding."""
    if not words or len(words) % 32:
        raise ValueError("wrong Q8 dimensions")
    blocks = []
    for i in range(0, len(words), 32):
        column = [units(x) for x in words[i : i + 32]]
        top = max(map(abs, column)).bit_length() - 1
        if top < 23:
            blocks.append(bytes(36))
            continue
        # top counts from the 2^-149 unit. Scale exponents are in [-126,114].
        e = min(114, max(-126, top - 149 - 6))
        scale = 1 << (e + 149)
        codes = [min(127, max(-127, round(Fraction(x, scale)))) for x in column]
        blocks.append(pack("<I32b", encode(scale), *codes))
    return b"".join(blocks)
