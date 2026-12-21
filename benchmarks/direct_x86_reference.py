"""Integer replay of the CPU workloads in direct-x86-plan.md.

The double-width library paths serve as the timed comparisons. This
module computes expected words without any floating point square roots,
widened division, vector estimates or candidate code. It starts from
the recorded input format. No nonzero arithmetic result to be rounded
here leaves the normal range.
"""

import math
import struct

from force_reference import rounded


def inverse(d, bits, scale):
    """d represents d * 2^-bits. Return RN32(1/sqrt(d * 2^-bits)) * 2^scale."""
    if d <= 0:
        raise ValueError("expected positive input")
    power = 1 << (bits + 2 * scale)
    y = math.isqrt(power // d)
    shift = y.bit_length() - 24
    if shift < 0:
        raise ValueError("too few fractional bits for a full significand")
    q = y >> shift
    mid = d * ((2 * q + 1) << shift) ** 2
    return (q + (mid < 4 * power or (mid == 4 * power and q & 1))) << shift


def force(v, n):
    """All input coordinates and masses lie on the 2^-25 grid.

    Squared distances are at least 2^-12 and at most 193. Thus
    1/16 < r <= 64 and 27 fractional bits suffice for each rounded r.
    With |dx| < 8 and mass < 4 the 1024-term sums have magnitude < 2^35
    even with rounding. A nonzero exact acceleration term dx*s has
    magnitude at least 2^-39, with at most 48 significand bits from
    multiplying two binary32 values. Thus each such term is on the
    2^-86 grid. Addition and rounding preserve this grid. Even after
    cancellation a nonzero acceleration remains normal.
    """
    x, y, z, mass = (v[i : i + n] for i in range(0, 4 * n, n))
    points = list(zip(x, y, z, mass, strict=True))
    out = [0] * (3 * n)
    for i, (a, b, c, _) in enumerate(points):
        sx = sy = sz = 0
        for xx, yy, zz, m in points:
            dx, dy, dz = rounded(xx - a), rounded(yy - b), rounded(zz - c)
            d = rounded(dz * dz + (1 << 38))
            d = rounded(dy * dy + d)
            d = rounded(dx * dx + d)
            r = inverse(d, 50, 27)
            s = rounded(m * rounded(r * rounded(r * r)))
            sx = rounded(sx + dx * s)
            sy = rounded(sy + dy * s)
            sz = rounded(sz + dz * s)
        out[i], out[n + i], out[2 * n + i] = sx, sy, sz
    return out, 131


def reference(values, n, op):
    if op == "map":
        # Every positive binary32 input and result is on the 2^-149 grid.
        return [inverse(int(x * 2.0**149), 149, 149) for x in values], 149
    if not all(0.25 <= abs(x) < 4 for x in values):
        raise ValueError("unexpected coordinate")
    v = [int(x * 2**25) for x in values]
    if op == "force" and len(v) == 4 * n and min(v[3 * n :]) > 0:
        return force(v, n)
    if op == "depend" and len(v) == n and min(v) > 0:
        state = [1 << 25] * 16
        for i, a in enumerate(v):
            state[i % 16] = inverse(rounded(a + state[i % 16]), 25, 25)
        return state, 25
    if op == "normalize" and len(v) == 3 * n:
        out = [0] * len(v)
        for i in range(n):
            x, y, z = v[i], v[i + n], v[i + 2 * n]
            h = rounded(rounded(x * x) + rounded(y * y))
            r = inverse(rounded(h + rounded(z * z)), 50, 26)
            for j in (i, i + n, i + 2 * n):
                out[j] = rounded(v[j] * r)
        return out, 51
    raise ValueError("unexpected workload")


def words(values, n, op):
    outputs, bits = reference(values, n, op)
    # The only floating conversions are exact after integer rounding.
    return struct.pack(f"<{len(outputs)}f", *(x * 2.0**-bits for x in outputs))
