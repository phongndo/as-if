"""Exact two- and three-dimensional norm words, independent of floating point."""

import argparse
import hashlib
import itertools
import math
import struct
import sys

SIGN = 1 << 31
INF = 0x7F800000


def units(word, fraction):
    """A finite magnitude as an integer multiple of the least subnormal."""
    digit = 1 << fraction
    exp, low = divmod(word, digit)
    return low if not exp else (digit + low) << (exp - 1)


def norm(*words, fraction=23):
    """Round sqrt(sum of squares) once. Infinity dominates all NaNs."""
    sign = 1 << (31 if fraction == 23 else 63)
    inf = sign - (1 << fraction)
    mags = [w % sign for w in words]
    if inf in mags:
        return inf
    if max(mags) > inf:
        return inf + (1 << (fraction - 1))
    s = sum(units(w, fraction) ** 2 for w in mags)
    lo = math.isqrt(s)
    shift = max(0, lo.bit_length() - fraction - 1)
    q = lo >> shift
    d = 4 * s - ((2 * q + 1) << shift) ** 2
    q += d > 0 or (d == 0 and q % 2 == 1)
    return min(inf, (shift << fraction) + q)


def scaled(n, e, fraction=23):
    """Encode n*2^e, rejecting values that are not exact and normal."""
    shift = fraction + 1 - n.bit_length()
    exponent = e - shift + (127 if fraction == 23 else 1023) + fraction
    if not (0 < exponent < (255 if fraction == 23 else 2047)):
        raise ValueError("exponent out of range")
    mantissa = (n << shift) if shift >= 0 else (n >> -shift)
    if shift < 0 and mantissa << -shift != n:
        raise ValueError("not representable")
    return ((exponent - 1) << fraction) + mantissa


def hard_pairs():
    for e in range(-137, 105):
        for b in range(-15, 16):
            a = scaled(9440256 + 3 * b, e)
            c = scaled(12584960 + 2 * b, e - 12)
            for x, y in [(a, c), (c, a)]:
                for sx, sy in itertools.product([0, SIGN], repeat=2):
                    yield x | sx, y | sy
    for e in range(-149, 104):
        for k in (3355447, 3355449):
            x = scaled(3 * k, e)
            y = scaled(4 * k, e)
            for delta in (-1, 0, 1):
                yield x, y + delta
                yield y, x + delta


def pairs(samples):
    base = [
        0,
        1,
        2,
        3,
        0x007FFFFF,
        0x00800000,
        0x00800001,
        0x3F000000,
        0x3F800000,
        0x3F800001,
        0x7F7FFFFE,
        0x7F7FFFFF,
        INF,
        INF + 1,
        0x7FBFFFFF,
        0x7FC00000,
        0x7FFFFFFF,
    ]
    yield from itertools.product([w | s for w in base for s in (0, SIGN)], repeat=2)
    yield from hard_pairs()
    for e in range(255):
        for gap in (0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 23, 24, 25, 26, 27, 52, 126, 254):
            for delta in (0, 1, 2, 3, 0x400000, 0x7FFFFF):
                yield (e << 23) + delta, (max(e - gap, 0) << 23) + 0x7FFFFF - delta
    # Hash counters to obtain endian-stable unstratified samples.
    for i in range(0, samples, 4):
        block = hashlib.sha256(f"as-if/hypot-v1/{i}".encode()).digest()
        yield from itertools.islice(struct.iter_unpack("<II", block), samples - i)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--samples", type=int, default=1 << 20)
    args = p.parse_args()
    out = sys.stdout.buffer
    digest = hashlib.sha256()
    count = 0
    for x, y in pairs(args.samples):
        data = struct.pack("<III", x, y, norm(x, y))
        digest.update(data)
        out.write(data)
        count += 1
    out.write(struct.pack("<III", 0x41534946, count, 0xFFFFFFFF))
    print(f"pairs={count} record_sha256={digest.hexdigest()}", file=sys.stderr)


if __name__ == "__main__":
    main()
