"""Independent integer reference for the softened particle calculation.

Coordinates and masses use units of 2^-23. All nonzero values fit in
the normal binary32 range. Even unrounded acceleration terms use only
121 fractional bits. At most 40960 terms of size at most 2^20 enter
a sum. Integer rounding models nearest, ties to even at each operation.
Only the exact conversion of integer units to their final words uses
floating point. See force-cuda-plan.md for the order and assumptions.
"""

import math
import struct


def rounded(n):
    shift = abs(n).bit_length() - 24
    if shift <= 0:
        return n
    q = n >> shift
    half = 1 << (shift - 1)
    rem = n - (q << shift)
    return (q + (rem > half or (rem == half and q & 1))) << shift


def root(d):
    # d in units 2^-46. The root belongs to (1/4,64] so 2^-25
    # suffices even for the smallest spacing. Locate its lower neighbor
    # with integer sqrt, then compare directly with the exact midpoint.
    a = math.isqrt((1 << 96) // d)
    shift = a.bit_length() - 24
    j = a >> shift
    mid = d * (2 * j + 1) ** 2 << (2 * shift)
    return (j + (mid < 1 << 98 or (mid == 1 << 98 and j & 1))) << shift


def mix(i):
    # lowbias32 by Chris Wellons. Reduce explicitly after both products.
    x = i % (1 << 32)
    for c, bits in ((0x7FEB352D, 16), (0x846CA68B, 15)):
        x = ((x ^ (x >> bits)) * c) % (1 << 32)
    return x ^ (x >> 16)


def particles(seed, n):
    values = (mix(seed * 0x9E3779B9 + i) for i in range(n * 4))
    points = []
    for i in range(n):
        xyz = tuple((next(values) >> 8) - 2**23 for _ in range(3))
        if i and i % 128 == 0:
            xyz = points[-1][:3]
        points.append((*xyz, (next(values) >> 9) + 2**23))
    return points


def frame(points):
    return b"".join(struct.pack("<4f", *(v * 2.0**-23 for v in row)) for row in points)


def acceleration(points, i):
    x, y, z, _ = points[i]
    ax = ay = az = 0
    for a, b, c, mass in points:
        dx, dy, dz = rounded(a - x), rounded(b - y), rounded(c - z)
        d = rounded(dx * dx + rounded(dy * dy + rounded(dz * dz + (1 << 34))))
        r = root(d)
        scale = rounded(mass * rounded(r * rounded(r * r)))  # 2^(-23 - 3*25)
        ax = rounded(ax + dx * scale)
        ay = rounded(ay + dy * scale)
        az = rounded(az + dz * scale)
    return struct.pack("<3f", *(v * 2.0**-121 for v in (ax, ay, az)))


def indices(n):
    return (
        0,
        1,
        2,
        31,
        32,
        63,
        127,
        128,
        129,
        255,
        256,
        257,
        n // 2 - 1,
        n // 2,
        n - 2,
        n - 1,
    )
