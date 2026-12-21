"""Compare both accumulation orders, each guard, and in-place and separate RMSNorm."""

import argparse
import hashlib
import random
import struct
import subprocess
from pathlib import Path

from ordered_sq import INF, QNAN, SIGN, N, nearest, units
from square_mean_ref import (
    DINF,
    DNAN,
    EPS,
    mean,
    reference,
    rounded,
    square_total,
    wide_units,
)

ONE = 127 * N
POISON = SIGN | ONE
# Inputs [1, y, 0,..., z,...] place the tree exactly on a midpoint
# of two narrow means. The serial sum is one binary64 word higher.
Z = 0x323504F4
PANEL = {
    64: 0x3A0F1BBD,
    65: 0x3A86F777,
    96: 0x3A75CBF2,
    127: 0x3A654B69,
    128: 0x3A0F1BBD,
    129: 0x3A0759F5,
    160: 0x3ABC4C32,
    192: 0x3B04AA3D,
    256: 0x3A0F1BBD,
    512: 0x3A0F1BBD,
    768: 0x3A5B6186,
    1024: 0x3C574B8F,
    1152: 0x3A00FF02,
    1536: 0x3AB720DD,
    2048: 0x3A0F1BBD,
    2304: 0x3A00FF02,
    2305: 0x3A39DFA5,
    2309: 0x3ACEA48F,
    2560: 0x3A2AD550,
    3072: 0x3A5B6186,
    3584: 0x3AD78E1B,
    4096: 0x3A0F1BBD,
    8192: 0x3A0F1BBD,
    12288: 0x3A5B6186,
    16384: 0x3A0F1BBD,
    65536: 0x3A0F1BBD,
}


def boundary(n):
    row = [0] * n
    row[0], row[1], row[33] = ONE, PANEL[n], Z
    return row


def guards():
    for n in (0, 1, 2, 3, 17, 32, 128, 2304, 65536, 2**32 - 1):
        for s in (0, 1, n, (1 << 52) - 1, DINF - 1, DINF, DINF + 1, DNAN, 1 << 63):
            yield s, n
        if not n:
            continue
        # Midpoints before division at zero, the normal threshold, one,
        # the next binade, and the overflow threshold.
        for m in (0, N - 1, ONE - 1, ONE, ONE + 1, ONE + N - 1, INF - 1):
            mid = (units(m) + units(m + 1)) * n << 924
            center = rounded(mid, 1, 52, DINF)
            for offset in (0, -1, 1, -(n - 1), n - 1, -n, n):
                yield center + offset, n


def guard(t, n):
    if not n or t > DINF:
        return 0, POISON
    a = mean(max(t - (n - 1), 0), n)
    b = mean(min(t + n - 1, DINF), n)
    return (1, a) if a == b else (0, POISON)


def tree(row):
    """Round additions of exact integer multiples of 2^-1074 at every node."""
    if any(w & (SIGN - 1) > INF for w in row):
        return DNAN
    squares = [nearest(units(w) ** 2) for w in row]
    if INF in squares:
        return DINF
    terms = [units(w) << 925 for w in squares]

    def merge(x, y):
        return wide_units(rounded(x + y, 1, 52, DINF))

    def reduce(initial, xs):
        for x in xs:
            initial = merge(initial, x)
        return initial

    full = len(row) // 32 * 32
    lanes = [reduce(0, terms[i:full:32]) for i in range(32)]
    while len(lanes) > 1:
        k = len(lanes) // 2
        lanes = [merge(a, b) for a, b in zip(lanes[:k], lanes[k:], strict=True)]
    return rounded(reduce(lanes[0], terms[full:]), 1, 52, DINF)


def cases():
    for n in PANEL:
        yield boundary(n), EPS
    yield [ONE, 0x3A5B6186, Z], EPS
    yield [0x3A5B6186, Z, ONE], EPS
    yield [ONE] * 7 + [0] * 9, 0
    rng = random.Random(0x76A3F9)
    special = [
        0,
        SIGN,
        1,
        SIGN + N - 1,
        N,
        52 * N,
        52 * N + 1,
        64 * N,
        ONE,
        SIGN + ONE,
        191 * N - 1,
        191 * N,
        INF - 1,
        INF,
        SIGN + INF,
        QNAN,
        SIGN + INF + 1,
    ]
    for n in (*range(132), 255, 256, 257, 1024, 2304, 2309, 4096, 65536):
        yield (
            [
                rng.randrange(110 * N, 128 * N) | rng.getrandbits(1) * SIGN
                for _ in range(n)
            ],
            EPS,
        )
    for w in special:
        for eps in (0, EPS):
            yield [w], eps
            yield [w] * 96, eps
        for i in range(65):
            row = [0] * 65
            row[i] = w
            yield row, 1
    for k in range(240):
        n = rng.choice((32, 63, 64, 91, 128, 191, 256, 511))
        row = [rng.randrange(48 * N, 190 * N) for _ in range(n)]
        if k % 3 == 0:
            row[rng.randrange(n)] = rng.choice(special)
        yield row, rng.choice((0, 1, ONE, EPS, INF - 1))


def packet(isa):
    rows = list(cases())
    probes = list(guards())
    stream = bytearray(struct.pack("=I", len(probes)))
    want = bytearray((isa + "\n").encode())
    nan32, nan64 = [], []
    for t, n in probes:
        stream.extend(struct.pack("=QI", t, n))
        want.extend(struct.pack("=II", *guard(t, n)))
    stream.extend(struct.pack("=I", len(rows)))
    count = hits = fallbacks = wrong = 0
    for i, (row, eps) in enumerate(rows):
        n = len(row)
        count += n
        s, t = square_total(row), tree(row)
        hit, result = guard(t, n) if n >= 32 else (0, POISON)
        m, _, y = reference(row, eps) if n else (0, 0, ())
        if s <= DINF and n and abs(s - t) >= n:
            raise ValueError(("distance", i, s, t))
        if hit and m != result:
            raise ValueError(("guard", i, m, result))
        if n >= 32:
            hits += hit
            fallbacks += 1 - hit
            wrong += int(mean(t, n) != m)
        if i < len(PANEL) and (s != t + 1 or mean(t, n) + 1 != m or hit):
            raise ValueError(("lost midpoint", i, s, t, m))
        stream.extend(struct.pack("=II", n, eps))
        stream.extend(struct.pack(f"={n}I", *row))
        poison = [0 if w == QNAN else w ^ SIGN for w in y]
        stream.extend(struct.pack(f"={n}I", *poison))
        if s == DNAN:
            nan64.extend((len(want), len(want) + 8))
        if m == QNAN:
            nan32.extend((len(want) + 24, len(want) + 28))
        want.extend(struct.pack("=QQIIII", s, t, hit, result, m, m))
        want.extend(struct.pack(f"={n}I", *row))
        for _ in range(2):
            nan32.extend(len(want) + 4 * j for j, w in enumerate(y) if w == QNAN)
            want.extend(struct.pack(f"={n}I", *y))
    want.extend(struct.pack("=I", len(rows)))
    digest = hashlib.sha256(stream)
    digest.update(want[len(isa) + 1 :])
    report = (
        f"Ordered mean {isa} rows={len(rows)} lanes={count} guards={len(probes)} "
        f"hits={hits} fallback={fallbacks} unguarded-errors={wrong} sha256={digest.hexdigest()}"
    )
    return stream, want, nan32, nan64, report


def verify(output, want, nan32, nan64):
    if len(output) != len(want):
        raise ValueError(("length", len(output), len(want)))
    data = bytearray(output)
    for positions, code, qnan in ((nan32, "=I", QNAN), (nan64, "=Q", DNAN)):
        for pos in positions:
            if struct.unpack_from(code, data, pos)[0] & qnan != qnan:
                raise ValueError(("expected quiet NaN", code, pos))
            struct.pack_into(code, data, pos, qnan)
    if data != want:
        i = next(i for i, (a, b) in enumerate(zip(data, want, strict=True)) if a != b)
        raise ValueError(
            ("wrong byte", i, data[i : i + 8].hex(), want[i : i + 8].hex())
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("isa", choices=("portable", "avx2", "avx512"))
    parser.add_argument("exe", type=Path)
    parser.add_argument("--mutations", action="store_true")
    args = parser.parse_args()
    stream, want, nan32, nan64, report = packet(args.isa)
    output = subprocess.check_output([args.exe.resolve()], input=stream, timeout=45)
    verify(output, want, nan32, nan64)
    print(report)
    if args.mutations:
        # Put the unguarded tree mean into the first boundary row. Corrupt
        # a stand-alone endpoint decision, NaNs, the final row and framing.
        p = len(args.isa) + 1
        q = p + 8 * len(list(guards()))
        for offset, mask in (
            (p, 1),
            (q + 28, 1),
            (nan32[0] + 2, 64),
            (nan64[0] + 6, 8),
            (len(want) - 5, 128),
        ):
            mutant = bytearray(output)
            mutant[offset] ^= mask
            try:
                verify(mutant, want, nan32, nan64)
            except ValueError:
                continue
            raise ValueError(("accepted mutant", offset))
        for mutant in (output[:-4], output + b"\0"):
            try:
                verify(mutant, want, nan32, nan64)
            except ValueError:
                continue
            raise ValueError("accepted incomplete or extended response")
        print("Ordered mean rejected endpoint, tree, NaN, output and length mutations")


if __name__ == "__main__":
    main()
