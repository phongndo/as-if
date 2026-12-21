"""Two CPU reductions from the same NVFP4 weight bytes and Q8_0 vector.

Compute each fused result using just integers in units of 2^-34. The
smallest possible nonzero exact term is 2^-34. Even a 4096-product sum
cannot approach binary32 overflow. Collapse the sign of zero.
"""

import math
import struct
from fractions import Fraction

from project import binary, nearest
from state import require


def encode(data, direct):
    """Reconstruct the pinned x86 (direct) or AArch64 Q8_0 encoder.

    Restricted to finite inputs for which the nonzero-block divisions
    do not underflow or overflow and the stored scale stays finite.
    """
    require(data and len(data) % 128 == 0, "Q8_0 vector")
    result = bytearray()
    for block in struct.iter_unpack("<32f", data):
        require(all(map(math.isfinite, block)), "nonfinite input")
        maximum = Fraction(max(map(abs, block)))
        d = binary(maximum / 127)
        require(d or not maximum, "underflow")
        if direct:
            inv = binary(127 / maximum) if maximum else 0
        else:
            inv = binary(1 / d) if d else 0
        codes = [round(binary(Fraction(x) * inv)) for x in block]
        require(max(map(abs, codes)) <= 127, "Q8_0 code")
        result.extend(struct.pack("<e32b", binary(d, 11, 15), *codes))
    return bytes(result)


def rn(v):
    # Round signed grid counts by a power of two and restore their units.
    shift = max(0, abs(v).bit_length() - 24)
    return nearest(v, 1 << shift) << shift


def scale(bits, mantissa):
    e, f = divmod(bits, 1 << mantissa)
    return f if not e else ((1 << mantissa) + f) << (e - 1)


def signed(n):
    magnitude = scale(n & 7, 1)
    return -magnitude if n & 8 else magnitude


def read_acts(raw):
    groups = []
    require(raw and len(raw) % 68 == 0 and len(raw) <= 64 * 68, "activation length")
    for half, *codes in struct.iter_unpack("<H32b", raw):
        require(half < 0x7C00 and -128 not in codes, "activation")
        d = scale(half, 10)
        for j in (0, 16):
            groups.append((d, codes[j : j + 16]))
    return groups


def reference(w, x):
    groups = read_acts(x)
    rows, r = divmod(len(w), len(groups) * 9)
    require(rows > 0 and r == 0, "weight length")
    arm, x86 = [], []
    record = struct.iter_unpack("<4B8s8s8s8s", w)
    for _ in range(rows):
        a, b = [0] * 4, [0] * 8
        for j, (d, xs) in enumerate(groups):
            k = j % 4
            if k == 0:
                block = next(record)
            require(block[k] < 127, "NVFP4 scale")
            m = scale(block[k], 3) * d
            codes = block[k + 4]
            q = [signed(c & 15) for c in codes] + [signed(c >> 4) for c in codes]
            products = [u * v for u, v in zip(q, xs, strict=True)]
            a[k] = rn(a[k] + m * sum(products))
            for lane in range(4):
                p = (j % 2) * 4 + lane
                b[p] = rn(b[p] + m * sum(products[4 * lane : 4 * lane + 4]))
        arm.append(rn(rn(a[0] + a[1]) + rn(a[2] + a[3])))
        for gap in (4, 2, 1):
            b = [rn(b[i] + b[i + gap]) for i in range(gap)]
        x86.append(b[0])
    return struct.pack(f"<{rows * 2}f", *(math.ldexp(v, -34) for v in arm + x86))
