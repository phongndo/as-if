"""Replay the arithmetic table in docs/review.md using the standard library.

Only finite inputs in the ranges of the examples. Rounding defaults to
nearest, ties to even. No floating-point instructions or code from the
implementations under test are needed.
"""

from fractions import Fraction as F
from math import ceil, isqrt
from pathlib import Path

REVIEW = Path(__file__).resolve().parents[2] / "docs/review.md"
# Significand precision maps to (word width, exponent bias).
FORMATS = {8: (16, 127), 24: (32, 127), 53: (64, 1023)}


def power(exponent):
    return F(2) ** exponent


def exponent(x):
    if x <= 0:
        raise ValueError("a binade needs a positive magnitude")
    e = x.numerator.bit_length() - x.denominator.bit_length()
    return e - (x < power(e))


def read(word, precision=24):
    """Decode a finite magnitude field."""
    _, bias = FORMATS[precision]
    leading = 1 << (precision - 1)
    e, fraction = divmod(word, leading)
    if not 0 <= e <= 2 * bias:
        raise ValueError("expected a nonnegative finite word")
    return (fraction + (leading if e else 0)) * power(max(e, 1) - bias) / leading


def rn(x, precision=24, *, upward=False):
    x = F(x)
    if not x:
        return x
    _, bias = FORMATS[precision]
    unit = power(max(1 - bias, exponent(abs(x))) + 1 - precision)
    return (ceil if upward else round)(x / unit) * unit


def root(x, precision=24):
    """Round a normal positive square root by squaring the midpoint."""
    unit = power(exponent(x) // 2 + 1 - precision)
    square = x / (unit * unit)
    below = isqrt(square.numerator // square.denominator)
    side = 4 * square - (2 * below + 1) ** 2
    return (below + (side > 0 or (side == 0 and below % 2))) * unit


def show(x, precision=24):
    """Encode a rounded result. All zero results in this table are +0."""
    bits, bias = FORMATS[precision]
    e = max(1 - bias, exponent(abs(x))) if x else 1 - bias
    leading = 1 << (precision - 1)
    word = (e + bias - 1) * leading + int(abs(x) * leading / power(e))
    if read(word, precision) != abs(x):
        raise ValueError(f"not representable: {x}")
    if x < 0:
        word |= 1 << (bits - 1)
    return f"`{word:0{bits // 4}x}`"


def mean(words):
    total = F(0)
    for word in words:
        total = rn(total + rn(read(word) ** 2), 53)
    return rn(rn(total / len(words), 53))


def examples():
    """Study, input, competing evaluation, reference evaluation."""
    z = read(0x3FC0, 8) * read(0x3F83, 8) + read(0x1780, 8)
    yield "odd", "`3fc0 × 3f83 + 1780`", show(rn(rn(z), 8), 8), show(rn(z, 8), 8)

    x = read(0x3F80049F)
    split = rn(x * x) * x
    midpoint = (read(0x3F800DDD) + read(0x3F800DDE)) / 2
    if not split < midpoint < x**3:
        raise ValueError("missed cube midpoint")
    yield "math64-lean", "`x = 3f80049f`", show(rn(split)), show(rn(x**3))

    u = power(-52)
    product = (1 + u) * (1 - u)
    if product - 1 != -power(-104) or rn(product, 53) != 1:
        raise ValueError("missed cancellation after rounding the product")
    yield (
        "math64-lean",
        "(1 + 2⁻⁵²) × (1 − 2⁻⁵²) − 1",
        show(rn(rn(product, 53) - 1, 53), 53),
        show(rn(product - 1, 53), 53),
    )

    x, y = read(0x40100001), read(0x3FC00001)
    yield (
        "root",
        "`x = 40100001`, `y = 3fc00001`",
        str(x < rn(y * y)).lower(),
        str(root(x) < y).lower(),
    )

    x = read(0x3F800001)
    yield "rsqrt-cr", "`x = 3f800001`", show(rn(1 / root(x))), show(root(1 / x))

    x, y = read(0x4B100BFD), read(0x454007FE)
    wide = rn(rn(x * x, 53) + rn(y * y, 53), 53)
    yield (
        "hypot-audit",
        "`4b100bfd`, `454007fe`",
        show(rn(root(wide, 53))),
        show(root(x * x + y * y)),
    )

    # The sum and root coincide in binary64, yet both neighbors are required.
    legs = [
        (0x3F80010F, 0x39B505B3),
        (0x3EF0F2F0, 0x3F61E3C1),
        (0x3F7FD774, 0x3D13C842),
    ]
    squares = [read(a) ** 2 + read(b) ** 2 for a, b in legs]
    sums = {rn(z, 53) for z in squares}
    wide = read(0x3FF00043E047FC10, 53)
    mid = read(0x3FF00021F0000000, 53)
    if sums != {wide} or root(wide, 53) != mid or squares[1] != mid**2:
        raise ValueError("the three inputs must share a rounded sum and midpoint")
    lower, tie, higher = map(root, squares)
    if not lower < tie == higher == rn(mid) or not squares[0] < squares[1] < squares[2]:
        raise ValueError("the common view must require two different outputs")
    pairs = " and ".join(f"(`{a:08x}`, `{b:08x}`)" for a, b in (legs[0], legs[2]))
    yield (
        "norm-cells",
        pairs,
        f"Both cast to {show(rn(mid))}",
        f"{show(lower)} and {show(higher)}",
    )

    # Both requested precisions represent the same sticky surrogate exactly.
    a = read(0x8021)
    real = a / (1 + a)
    unit = power(-220)
    part, tail = divmod(real, unit)
    sticky = (part + F(bool(tail), 2)) * unit
    if sticky != a - unit / 2 or rn(sticky) != rn(real):
        raise ValueError("sticky example must preserve the final word")

    def at_precision(bits):
        step = power(exponent(sticky) + 1 - bits)
        return round(sticky / step) * step

    def difference(left, right):
        return "zero" if left == right else "nonzero"

    yield (
        "algebraic-midpoints",
        "`softsignf 80008021`",
        difference(at_precision(104), at_precision(1024)),
        difference(at_precision(104), real),
    )

    y, r, u = read(0x3FFFFFFF), read(0x3F000801), power(-24)
    if y * r - 1 != 4097 * u - 4098 * u**2:
        raise ValueError("missed exact seed boundary")
    g = rn(r + r * rn(1 - y * r), upward=True)
    yield (
        "staged-root",
        "denominator `3fffffff`, seed `3f000801`",
        show(rn(g + g * rn(1 - y * g))),
        show(rn(1 / y)),
    )

    z = read(1) * read(0x3F000000)
    if z != power(-150):
        raise ValueError("missed underflow midpoint")
    yield (
        "product-errors",
        "`00000001 × 3f000000`",
        f"product {rn(z)}, error {rn(z - rn(z))}",
        "2⁻¹⁵⁰",
    )

    product = F(2047, 1024) * 8197
    yield (
        "q4-columns",
        "prefix −2, scale 2047/1024, dot 8197",
        show(rn(product - 2)),
        show(rn(rn(product) - 2)),
    )

    scale, a, b = map(read, (0x3F400000, 0x3F800000, 0x3F800001))
    yield (
        "online-softmax",
        "`3f400000 × (3f800000 + 3f800001)`",
        show(rn(rn(scale * a) + rn(scale * b))),
        show(rn(scale * rn(a + b))),
    )

    row = (0x3F800000, 0x3A5B6186, 0x323504F4)
    yield (
        "ordered-mean",
        "`3f800000`, `3a5b6186`, `323504f4`, first term moved last",
        show(mean(row[1:] + row[:1])),
        show(mean(row)),
    )

    x, y = F(4096), F(4097)
    squares = rn(rn(rn(x * x) + rn(y * y)) / 2)
    average = rn(rn(x + y) / 2)
    yield (
        "layernorm",
        "4096 and 4097",
        str(rn(squares - rn(average**2))),
        str((y - x) ** 2 / 4),
    )

    a, b, c = F(341376), power(-10), F(-341376)
    yield (
        "inkling-dot",
        "products 341376, 2⁻¹⁰ and −341376 in lanes 0, 16 and 32",
        "Arm order " + show(rn(rn(a + b) + c)),
        "x86 order " + show(rn(rn(a + c) + b)),
    )

    # For the last position the exact reflected window is five copies of
    # the largest finite float. Keep both rounding steps of every update.
    a, b, m = map(read, (0x65300000, 0x65D80000, 0x7F7FFFFF))
    line = (b, a, a, b, m, m, m, m, m)
    total = F(0)
    for x in line[:5]:
        total = rn(total + x, 53)
    for old, new in zip(line[:4], line[5:], strict=True):
        total = rn(total + rn(new - old, 53), 53)
    last = rn(total / 5, 53)
    if last <= m:
        raise ValueError("expected the rolling sum to exceed binary32 range")
    yield (
        "ndimage-lines",
        "size 5, reflect, 11q, 27q, M, M, M",
        show(last, 53),
        show(m, 53),
    )


def check(page):
    table = page.split("## Arithmetic\n", 1)[1].split("\n|---|---|---|---|\n", 1)[1]
    rows = table.split("\n\n", 1)[0].splitlines()
    for (study, data, left, right), line in zip(examples(), rows, strict=True):
        label, *cells = line.strip("|").strip().split(" | ")
        if not label.endswith(f"([study]({study}.md))") or cells != [data, left, right]:
            raise ValueError(f"{study}: expected {data} | {left} | {right}")
        if left == right:
            raise ValueError(f"{study}: counterexample disappeared")
    return rows


if __name__ == "__main__":
    checked = check(REVIEW.read_text())
    for line in checked:
        print(line)
    print(f"Replayed {len(checked)} arithmetic counterexamples with exact rationals")
