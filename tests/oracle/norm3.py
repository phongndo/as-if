"""Emit little-endian binary32 words x, y, z, RN32(sqrt(x²+y²+z²)).

Infinity takes priority over NaN, which otherwise yields 0x7fc00000.
Each record is 16 bytes. Only stderr carries the count and SHA-256.
All arithmetic on the input words and their norms is integer arithmetic.
"""

import argparse
import hashlib
import struct
import sys
from itertools import chain, count, islice, permutations, product
from math import isqrt

from norms import hard_pairs, norm
from residual3 import INCLUSIVE, INF, ONE, SIGN, STRICT, value

MIN_NORMAL = 1 << 23
NAN = 0x7FC00000


def cutoff(i):
    """Squared midpoint in units of 2^-300, with value(INF) denoting 2^128."""
    return ((value(i) + value(i + 1)) // 2) ** 2


def checked_norm(x, y, z):
    h = norm(x, y, z)
    # Independently check membership in the reported rounding cell using
    # adjacent encodings. This check needs neither sqrt nor exponent selection.
    mags = (x & (SIGN - 1), y & (SIGN - 1), z & (SIGN - 1))
    if INF in mags:
        valid = h == INF
    elif max(mags) > INF:
        valid = h == NAN
    else:
        s = sum(value(w) ** 2 for w in mags)
        # Odd endpoints exclude exact ties on both sides.
        valid = (
            0 <= h <= INF
            and (h == 0 or s >= cutoff(h - 1) + (h & 1))
            and (h == INF or s <= cutoff(h) - (h & 1))
        )
    if not valid:
        raise ValueError(f"bad norm {x:08x} {y:08x} {z:08x} -> {h:08x}")
    return h


def floor_root(s):
    """Largest binary32 word with value(word)^2 <= s, for 0 <= s < value(INF)^2."""
    n = isqrt(s) >> 1  # whole least subnormals
    shift = max(0, n.bit_length() - 24)
    return (shift << 23) + (n >> shift)


def bracket(i, x):
    # Greedily fill the remaining squared radius. Adjacent z words put
    # the exact norm at or below the midpoint and strictly above it.
    rest = cutoff(i) - value(x) ** 2
    y = floor_root(rest)
    z = floor_root(rest - value(y) ** 2)
    yield x, y, z
    yield x, y, z + 1


def witnesses():
    # Double rounding, a Pythagorean tie and its least perturbation,
    # ThreeSquares.sharp and ThreeSquares.overflow_tie.
    for x, y, z in (
        (0x3F7FFFFF, 0x397FFFFF, 0x338F1BBC),
        (0x39B50D86, 0x3F7FFFFF, 0x39B4FC60),
        (0x3F7FFFEF, 0x3ABFFFFD, 0),
        (0x3F4CCCD4, 0x3F19999F, 0),
        (0x3F4CCCD4, 0x3F19999F, 1),
        (0x00AAAAA9, 0x012AAAA9, 0x012AAAA9),
        (0x7EB8807F, 0x7F0F47C8, 0x7F3F0A60),
    ):
        for a, b, c in product((0, SIGN), repeat=3):
            yield x | a, y | b, z | c
        for delta in (-1, 1):
            yield x + delta, y, z
            yield x, y + delta, z
            if z:
                yield x, y, z + delta

    for cases, shifts in ((STRICT, range(-105, 129)), (INCLUSIVE, range(-86, 128))):
        for (x, y, z), _, _ in cases:
            for shift in shifts:
                d = shift << 23
                yield x + d, y + d, z + d

    # Lift the two-component controls, including both 3-4-5 tie parities.
    pairs = {(min(x, y), max(x, y)) for x, y in hard_pairs() if max(x, y) < SIGN}
    for x, y in sorted(pairs):
        yield x, y, 0

    # (k, 2k, 2k) has norm 3k. Odd k with 2^24 < 3k < 2^25 gives
    # both lower-endpoint parities, including ties with a subnormal input.
    for k in (5592407, 5592409):
        yield k, 2 * k, 2 * k
    for shift in range(253):
        for k in (11184807, 11184809):
            a = k + (shift << 23)
            b = a + MIN_NORMAL
            for delta in (-1, 0, 1):
                yield a + delta, b, b

    for i in (MIN_NORMAL - 1, MIN_NORMAL, ONE - 1, ONE, INF - 1):
        for delta in range(128):
            yield from bracket(i, i - delta)


def fixed():
    base = (
        0,
        1,
        2,
        MIN_NORMAL - 1,
        MIN_NORMAL,
        ONE - 1,
        ONE,
        ONE + 1,
        INF - 1,
        INF,
        INF + 1,
        NAN,
        SIGN - 1,
    )
    yield from product([w | s for w in base for s in (0, SIGN)], repeat=3)
    for xyz in witnesses():
        yield from dict.fromkeys(permutations(xyz))


def samples():
    # Each block supplies a raw triple, three matching exponent fields,
    # and a signed pair bracketing a midpoint near one or at a random code.
    for j in count():
        block = hashlib.sha256(f"as-if/norm3-v1/{j}".encode()).digest()
        x, y, z, a, b, c, u, v = struct.unpack("<8I", block)
        yield x, y, z
        exp = (u % 255) << 23
        yield tuple(exp | (w & (SIGN | (MIN_NORMAL - 1))) for w in (a, b, c))
        i = (ONE - 1, ONE, v % INF, v % INF)[j % 4]
        for row in bracket(i, i - u % min(i + 1, MIN_NORMAL)):
            signed = tuple(w | (s & SIGN) for w, s in zip(row, (a, b, c), strict=True))
            r = j % 3
            yield signed[r:] + signed[:r]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--samples", type=int, default=4096, help="extra records after fixed cases"
    )
    args = p.parse_args()
    if args.samples < 0:
        p.error("--samples must be nonnegative")
    digest = hashlib.sha256()
    out = sys.stdout.buffer
    total = 0
    for x, y, z in chain(fixed(), islice(samples(), args.samples)):
        data = struct.pack("<IIII", x, y, z, checked_norm(x, y, z))
        digest.update(data)
        out.write(data)
        total += 1
    print(f"triples={total} record_sha256={digest.hexdigest()}", file=sys.stderr)


if __name__ == "__main__":
    main()
