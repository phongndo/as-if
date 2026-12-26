"""Predict the special and all-NaN routes without running the candidate or MPFR.

Two infinities go to special. NaN inputs and whole aligned 32-word intervals
outside the domain use the all-NaN route. A partial edge is decided one word
at a time. Integer poles below 2^23 need a separate count.
"""

from functools import cache

BESSEL = {"j0f", "j1f", "y0f", "y1f"}
SAMPLES = 20000

SIGN = 1 << 31
HALF = 0x3F000000
ONE = 0x3F800000
TWO = 0x40000000
INTEGRAL = 0x4B000000
INF = 0x7F800000
NANS = 2 * ((1 << 23) - 1)

# Both signed zeros use the ordinary finite formula in these functions.
FORMULA_ZERO = {
    "softplusf",
    "logsigmoidf",
    "logndtrf",
    "sigmoidf",
    "normcdff",
    "invcloglogf",
    "cauchy_cdff",
    "laplace_cdff",
    "gumbel_cdff",
    "sigmoid_derivf",
    "tanh_derivf",
    "exp_neg_sqf",
    "sechf",
    "norm_pdf_f",
    "cauchy_pdff",
    "log_norm_pdf_f",
    "log_cauchy_pdff",
    "erfcxf",
}
POSITIVE = {
    "y0f",
    "y1f",
    "log1mexpf",
    "invsoftplusf",
    "k0f",
    "k1f",
    "k0ef",
    "k1ef",
    "e1f",
    "e1ef",
}
ABOVE_MINUS_ONE = {"sqrt1pm1f", "rsqrt1pf", "log1p_div_xf"}
INVERSE = {"normcdfinvf", "logitf", "cloglogf", "erfcinvf"}
ABS_UNIT = {"erfinvf", "lorentz_gammaf"}


def tails(name):
    """First invalid finite magnitude by sign, or INF for an empty tail."""
    if name in POSITIVE:
        return INF, 1
    if name in ABOVE_MINUS_ONE:
        return INF, ONE + 1
    if name in INVERSE:
        return (TWO if name == "erfcinvf" else ONE) + 1, 1
    if name in ABS_UNIT:
        return ONE + 1, ONE + 1
    if name == "lambert_w0f":
        return INF, 0x3EBC5AB2  # first magnitude exceeding 1/e
    if name == "digammaf":
        return INF, INTEGRAL
    return INF, INF


def points(name):
    """Isolated finite special cases, excluding nonzero integer families."""
    result = set() if name in FORMULA_ZERO else {0, SIGN}
    if name in ABS_UNIT:
        result.update([ONE, SIGN + ONE])
    if name in {"rsqrt1pf", "log1p_div_xf"}:
        result.add(SIGN + ONE)
    if name in INVERSE:
        result.add(ONE)
        if name != "cloglogf":
            result.add(TWO if name == "erfcinvf" else HALF)
    return result


def predict(name):
    special, block = 2 + len(points(name)), NANS
    for first in tails(name):
        head = -first % 32
        special += head
        block += INF - first - head
    # 1, ..., 2^23-1 each have one binary32 word. From 2^23 on every
    # finite word is integral. Digamma's dense tail is already in block.
    sparse = (1 << 23) - 1
    if name == "digammaf":
        special += sparse
    elif name == "trigammaf":
        special += sparse + INF - INTEGRAL
    elif name == "sincf":
        special += 2 * (sparse + INF - INTEGRAL)
    return special, block


def forced_formula(name):
    """Count regular words sharing a terminal block with a special endpoint.

    Isolated special values start aligned blocks. A partially filled block
    at a domain limit ends in a run of invalid words. Both force subdivision.
    In each binade with integer poles, the spacing is a power of two. The
    first pole in a block is therefore always at the left endpoint.
    """
    limits, isolated = tails(name), points(name)
    blocks = {word & ~31 for word in isolated}
    for sign, first in enumerate(limits):
        if first % 32:
            blocks.add(sign * SIGN + (first & ~31))
    forced = sum(
        w not in isolated and w % SIGN < limits[w // SIGN]
        for base in blocks
        for w in range(base, base + 32)
    )
    sides = {"sincf": 2, "digammaf": 1, "trigammaf": 1}.get(name, 0)
    return forced + sides * sum(
        (1 << k) * min(31, (1 << (23 - k)) - 1) for k in range(23)
    )


def sample(index):
    """Low 32 bits of SplitMix64 with initial state zero."""
    mask = (1 << 64) - 1
    z = ((index + 1) * 0x9E3779B97F4A7C15) & mask
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & mask
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & mask
    return (z ^ (z >> 31)) & 0xFFFFFFFF


def integral(a):
    if a < ONE:
        return False
    if a >= INTEGRAL:
        return True
    return a % (1 << (150 - (a >> 23))) == 0


SEQUENCE = tuple(map(sample, range(SAMPLES)))
WORDS = frozenset(SEQUENCE)
TOTAL = sum(SEQUENCE)
ORDERED = sum(i * w for i, w in enumerate(SEQUENCE, 1))


@cache
def opportunities(name):
    limits = tails(name)
    isolated = points(name)
    special, wave = set(), set()
    for word in WORDS:
        sign, a = divmod(word, SIGN)
        integer_rule = name == "sincf" or (sign and name in {"digammaf", "trigammaf"})
        if word in isolated or a >= limits[sign] or (integer_rule and integral(a)):
            special.add(word)
        elif name in BESSEL and a >= INTEGRAL:
            wave.add(word)
    return frozenset(special), frozenset(wave)
