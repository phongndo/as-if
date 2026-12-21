"""Independent exhaustive choice sets for the grouped FMA guard.

Bit i of the polynomial encodes reachability of an integer sum, shifted
to a nonnegative index. No assumption about the optimizer's extremizers.
"""

import argparse
import ctypes as ct
import hashlib
import itertools
import math
import random
import struct
from pathlib import Path

from state import require

CODES = (0, 1, 2, 3, 4, 6, 8, 12, 0, -1, -2, -3, -4, -6, -8, -12)
CHOICES = sorted(set(CODES))
MOVES = [[(c + 12) * x for c in CHOICES] for x in range(128)]
# All sums are bounded by 16*12*127 < 2**15. Each mask selects
# integers with a specified number of trailing zero bits.
MASKS = [((1 << 32768) - 1) // ((1 << (2 << k)) - 1) << (1 << k) for k in range(15)]
F32 = struct.Struct("<f")
HALF = [
    v
    for (v,) in struct.iter_unpack(
        "<e", b"".join(struct.pack("<H", i) for i in range(0x7C00))
    )
]


def extend(bits, x):
    nxt = 0
    for i in MOVES[abs(x)]:
        nxt |= bits << i
    return nxt


def peak(bits, shift):
    nonnegative = bits >> shift
    high = nonnegative.bit_length() - 1
    best = 0
    for k, mask in enumerate(MASKS):
        if best << k >= high:
            break
        idx = (nonnegative & mask).bit_length() - 1
        best = max(best, idx >> k)
    return best


def reference(q):
    b = 1
    for x in q:
        b = extend(b, x)
    return peak(b, sum(map(abs, q)) * 12)


def representable(x):
    return F32.unpack(F32.pack(x))[0] == x


def predicted(m, h):
    # Among legal weight scales, code 15 has the largest odd
    # significand. Include the factor 1/2 for E2M1 integer codes.
    return representable(m * HALF[h] * (15 / 1024))


def literal(q, h):
    # Direct independent enumeration including both encodings of zero.
    sums = {
        sum(w * v for w, v in zip(weights, q, strict=True))
        for weights in itertools.product(CODES, repeat=len(q))
    }
    best = max((abs(z) // (z & -z) for z in sums if z), default=0)
    ok = True
    for i in range(127):
        e, t = divmod(i, 8)
        scale = math.ldexp(t + (8 if e else 0), max(1, e) - 11)
        for z in sums:
            exact = z * HALF[h] * scale
            if not representable(exact):
                ok = False
    require((best, ok) == (reference(q), predicted(best, h)), ("oracle", q, h))


def portable():
    yield (), 0
    for a, b in itertools.combinations_with_replacement(range(128), 2):
        yield (a, -b), (a * 357 + b * 911) % 0x7C00
    # A test of odd sums alone fails on these codes.
    require(reference((127, 2)) == 765 and not predicted(765, 2047), "twice odd")
    for h in range(0x7C00):
        yield (127, 2, 0, 0), h
    rng = random.Random(273)
    for n in range(1, 17):
        for _ in range(96):
            yield tuple(rng.randint(-127, 127) for _ in range(n)), rng.randrange(0x7C00)
        yield (127,) * n, 0x7BFF
        yield (-64,) * n, 1
        yield (0,) * n, 0x7BFF


def all_four():
    # Exhaust modulo sign and permutation. Retain every zero and repeat.
    for a, b, c in itertools.combinations_with_replacement(range(128), 3):
        bits = extend(extend(extend(1, a), b), c)
        for d in range(c, 128):
            q = bytes((a, b, c, d))
            h = (a * 57 + b * 149 + c * 617 + d * 931) % 0x7C00
            yield q, h, peak(extend(bits, d), 12 * (a + b + c + d))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("library", type=Path)
    p.add_argument("--all-four", action="store_true")
    a = p.parse_args()
    probe = ct.CDLL(str(a.library.resolve())).check_peak
    probe.argtypes = (ct.c_char_p, ct.c_uint, ct.c_uint)
    probe.restype = ct.c_uint
    require(probe(b"\x80", 1, 0) == 0xFFFFFFFF, "illegal code")
    require(probe(bytes(17), 17, 0) == 0xFFFFFFFF, "width")
    require(probe(b"", 0, 0x7C00) == 0xFFFFFFFF, "half")
    for q, h in (
        ((127, 2), 2047),
        ((-127, 126), 0x7BFF),
        ((101, 127), 1475),
        ((0, -2, 10, 121), 0x31FE),
        ((-1, 0, -1), 1),
    ):
        literal(q, h)
    stream = (
        all_four()
        if a.all_four
        else ((bytes(v & 255 for v in q), h, reference(q)) for q, h in portable())
    )
    log = hashlib.sha256()
    total = 0
    for data, h, m in stream:
        expect = 2 * m + predicted(m, h)
        got = probe(data, len(data), h)
        if got != expect:
            raise ValueError(("peak", data.hex(), h, got, expect))
        log.update(struct.pack("<BHH", len(data), h, got) + data)
        total += 1
    pin = (
        (11716640, "6670c26d596d546e7827e1eddbb5cb180521e97c7621aaf2bf84e2681103ac0a")
        if a.all_four
        else (41585, "38fb180ae8fec44c402cdc365e90db5bcba6aa886b3d6d57696bd0e91c45602f")
    )
    require((total, log.hexdigest()) == pin, ("coverage", total, log.hexdigest()))
    print("NV Q8 peak", total, log.hexdigest())


if __name__ == "__main__":
    main()
