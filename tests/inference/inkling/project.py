"""Independent Q8_0 block and row replay for the Apple CPU projection.

The tested convention is a 32-lane absmax, two separate binary32 divisions,
a rounded binary32 product, then nearest-even integer codes. The stored
half scale does not participate in encoding the codes. Decode accumulates
one whole signed integer dot per block with an ordered binary32 FMA.
Only finite values are supported. Zero signs in partial sums are collapsed.
"""

import hashlib
import math
from fractions import Fraction
from struct import Struct

from state import require

BLOCK = Struct("<e32b")
VECTOR = Struct("<3072f")
OUTPUT = Struct("<2304f")
WO10 = "618ed68b1b107f4227bed4e4df7912df5e79a44fd1e49eaf15f03521f1ab7246"
HALF = 1 << 24


def nearest(p, q):
    """Round p/q to an integer, with an even answer at a tie."""
    n, r = divmod(p, q)
    return n + (2 * r > q or (2 * r == q and n & 1))


def binary(value, precision=24, emax=127):
    x = Fraction(value)
    if x == 0:
        return x
    p, q = x.as_integer_ratio()
    e = abs(p).bit_length() - q.bit_length()
    e -= (abs(p) << max(-e, 0)) < (q << max(e, 0))
    shift = precision - 1 - max(e, 1 - emax)
    scale = Fraction(2) ** shift
    result = nearest(*((x * scale).as_integer_ratio())) / scale
    require(abs(result) < 1 << (emax + 1), "rounding overflow")
    return result


def quantize(x):
    require(len(x) == 32 and all(map(math.isfinite, x)), "activation block")
    d = binary(Fraction(max(map(abs, x))) / 127)
    inv = binary(1 / d) if d else Fraction(0)
    codes = tuple(round(binary(Fraction(v) * inv)) for v in x)
    require(all(-127 <= q <= 127 for q in codes), "code")
    return int(binary(d, 11, 15) * HALF), codes


def unscale(x):
    require(math.isfinite(x), "weight scale")
    return int(x * HALF)


def rn24(value):
    # Integer units of 2^-48. All nonzero sums and products in this
    # domain are normal. The pre-rounded result is computed exactly.
    shift = max(0, abs(value).bit_length() - 24)
    return nearest(value, 1 << shift) << shift


def project(data, acts):
    """Use no floating-point arithmetic for the dot or FMA."""
    require(len(acts) == 96 and len(data) == 2304 * 96 * 34, "Q8_0 dimensions")
    result = []
    blocks = BLOCK.iter_unpack(data)
    for _ in range(2304):
        z = 0
        for scale, codes in acts:
            weight = next(blocks)
            product = scale * unscale(weight[0])
            # Each scale has <=11 significand bits, so the product
            # fits exactly in binary32. The dot needs <=20 bits.
            dot = math.sumprod(codes, weight[1:])
            z = rn24(z + product * dot)
        result.append(math.ldexp(z, -48))
    return OUTPUT.pack(*result)


def replay(d, data):
    require(hashlib.sha256(data).hexdigest() == WO10, "unexpected projection")
    changes = {}
    for step in ("d0", "d1"):
        for pair in (("left", "right"), ("donor", "edit")):
            records = []
            for label in pair:
                path = f"{label}-{step}"
                x = VECTOR.unpack((d / (path + "-gate.f32")).read_bytes())
                acts = [quantize(x[j : j + 32]) for j in range(0, len(x), 32)]
                observed = (d / (path + "-project.f32")).read_bytes()
                require(observed == project(data, acts), ("projection mismatch", path))
                records.append((x, acts, OUTPUT.unpack(observed)))
            (a, qa, ao), (b, qb, bo) = records
            require([q[0] for q in qa] == [q[0] for q in qb], "different half scales")
            diff = [
                (32 * j + k, v, w)
                for j, (x, y) in enumerate(zip(qa, qb))
                for k, (v, w) in enumerate(zip(x[1], y[1]))
                if v != w
            ]
            changes[pair[0] + "-" + step] = {
                "inputs": sum(x != y for x, y in zip(a, b)),
                "codes": diff,
                "outputs": sum(x != y for x, y in zip(ao, bo)),
            }
    return changes
