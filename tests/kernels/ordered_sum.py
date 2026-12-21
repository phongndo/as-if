"""Compare signed reductions with the integer oracle, including every fast-path decision."""

import argparse
import hashlib
import random
import struct
import subprocess
from pathlib import Path

from ordered_sum_ref import (
    DINF,
    DNAN,
    DSIGN,
    FLOAT,
    INF,
    QNAN,
    SIGN,
    SUM,
    WIDE,
    N,
    dword,
    guard,
    narrow,
    reductions,
    units,
    wide_units,
    widen,
)
from square_mean import verify

ONE = 127 * N


def probes():
    # A deliberately unrealizable pair. A generic split-radius proof
    # based only on the exact product fails at narrowing overflow.
    yield WIDE, 32, 0x4B37400000000018, 0x4E28000000000018
    # On opposite sides of a tie in the binary64 *product*. Rounding
    # before adding changes both lower and upper endpoint decisions.
    for op in (SUM, FLOAT):
        for n, u, a, b in (
            (28000236, 0x3FF319C1A0000000, 0x3FF0000015514881, 0x3FF000002AAEB77F),
            (28000078, 0x3FFC74E340000000, 0x3FF0000037EC0E94, 0x3FF000000813F16C),
        ):
            yield op, n, a, u
            yield op, n, b, u
    for op in (SUM, FLOAT, WIDE):
        for n in (0, 1, 31, 32, 33, 4096, 1 << 26, (1 << 26) + 1, 0xFFFFFFFF):
            for w in (0, 1, N - 1, N, ONE, INF - 1, INF, QNAN):
                u = widen(w)
                yield op, n, widen(ONE), u
            if op == WIDE:
                for u in ((1 << 52) - 1, 1 << 52, DINF - n, DINF - n + 1):
                    yield op, n, min(DINF - 1, u), u
        for n in (32, 129, 2304, 65536, 1 << 26):
            d = n - 1
            # Place an endpoint within a binary64 step of a narrowing tie.
            for w in (0, 1, N - 1, N, ONE - 1, ONE, ONE + 1, INF - 1):
                mid = (units(w) + units(w + 1)) << 924
                u = widen(min(INF - 1, max(w + 1, N)))
                num, k = (d, 52) if op == WIDE else (d * (2**24 + d), 76)
                for side in (-1, 1):
                    center = (mid << k) + side * num * wide_units(u)
                    a = dword(center, 1 << k)
                    for delta in (-1, 0, 1):
                        yield op, n, a + delta, u
                        yield op, n, (a + delta) ^ DSIGN, u


def cases():
    rng = random.Random(0x97DB354)
    # All 32 products and all partial sums are exact. A split multiply
    # and add flips the decision even then. The first two rows should hit
    # and the last two should replay (both endpoint polarities).
    for terms in (
        [ONE, 0x3D252952, 0x30A5296C, 0xBD252942, 0xB0A52928],
        [ONE, 0x3D252962, 0x30A52928, 0xBD252932, 0xB0A5296C],
        [0x3F880000, 0x3C2529A8, 0x3114A53B, 0xBD800000, 0xBC2528E8, 0xB114A518],
        [0x3F880000, 0x3C252968, 0x3114A518, 0xBD800000, 0xBC252928, 0xB114A53B],
    ):
        yield WIDE, terms + [0] * (32 - len(terms)), [ONE] * 32
    # Forced order disagreements. Both directions of loss of a residual
    # and both parities around 1 + half a binary32 ulp.
    for op in (SUM, FLOAT, WIDE):
        for sign in (0, SIGN):
            for n in (32, 33, 63, 64, 65, 95, 96, 97, 2304):
                for positions in (
                    {0: 0x61000000, 1: 0xE1000000, 2: ONE},
                    {0: 0x61000000, 1: ONE, 2: 0xE1000000},
                    {0: ONE, 1: 0x33800000, 3: 0x25000000, 5: 0x24800000},
                    {0: ONE + 1, 1: 0x33800000, 3: 0xA5000000, 5: 0xA4800000},
                    {0: INF - 1, 1: 0x73000000, 3: 0xD5800000},
                ):
                    x = [positions.get(i, 0) ^ sign for i in range(n)]
                    yield op, x, [ONE] * n
        # Include a scalar tail after the final complete stripe.
        for w in (
            0,
            SIGN,
            1,
            SIGN + 1,
            N - 1,
            N,
            INF - 1,
            INF,
            SIGN + INF,
            INF + 1,
            QNAN + 13,
            SIGN + INF + 37,
        ):
            yield op, [w] * 35, [ONE] * 35
            for pos in (0, 1, 31, 32, 63, 64):
                x = [ONE] * 65
                x[pos] = w
                y = [ONE] * len(x)
                yield op, x, y
                if op != SUM:
                    yield op, y, x
                    y[pos] = 0
                    yield op, x, y
        for n in (*range(67), 95, 96, 97, 255, 256, 511, 2047, 4097, 65536):
            x = [
                rng.randrange(108 * N, 132 * N) | (rng.getrandbits(1) << 31)
                for _ in range(n)
            ]
            y = [
                rng.randrange(108 * N, 132 * N) | (rng.getrandbits(1) << 31)
                for _ in range(n)
            ]
            yield op, x, y
            if n <= 2047 and op != SUM:
                yield op, x, x
        for _ in range(96):
            n = rng.randrange(32, 257)
            yield (
                op,
                [rng.getrandbits(32) for _ in range(n)],
                [rng.getrandbits(32) for _ in range(n)],
            )
    for op in (FLOAT, WIDE):
        for a, b in (
            (1, ONE - N),
            (1, ONE - N + 1),
            (1, SIGN | 1),
            (N, ONE - 24 * N),
            (INF - 1, ONE + 1),
            (ONE + 1, ONE - 1),
            (0, INF),
            (INF, ONE),
        ):
            for sign in (0, SIGN):
                yield op, [a ^ sign] * 64, [b] * 64
                yield op, [a, SIGN | a] + [ONE] * 31, [b] * 2 + [ONE] * 31


def packet(isa, contract):
    tests, rows = list(probes()), list(cases())
    stream = bytearray(struct.pack("=I", len(tests)))
    want = bytearray(isa.encode() + b"\n")
    want.extend(struct.pack("=I", contract))
    corrupt = [(len(want), 1)]
    for op, n, a, u in tests:
        stream.extend(struct.pack("=IIQQ", op, n, a, u))
        want.extend(struct.pack("=II", *guard(op, n, a, u, contract)))
    stream.extend(struct.pack("=I", len(rows)))
    nan32, nan64, bad = [], [], {}
    hits = [0] * 3
    wrong = [0] * 3
    count = 0
    for op, x, y in rows:
        n = len(x)
        count += n
        alias = op != SUM and x is y
        stream.extend(struct.pack("=III", op, n, alias))
        stream.extend(struct.pack(f"={n}I", *x))
        if op != SUM and not alias:
            stream.extend(struct.pack(f"={n}I", *y))
        s, t, u = reductions(op, x, y)
        hit, result = guard(op, n, t, u, contract)
        truth = narrow(s)
        if hit and result != truth:
            raise ValueError(("unsafe oracle", op, n, x, y, s, t, u, truth, result))
        if hit:
            hits[op] += 1
            bad["dropped hit"] = (len(want) + 24, 1)
        if truth != narrow(t):
            wrong[op] += 1
            bad[op] = (len(want) + 32, truth ^ narrow(t))
        for j, w in enumerate((s, t, u)):
            if w == DNAN:
                nan64.append(len(want) + 8 * j)
        if truth == QNAN:
            nan32.append(len(want) + 32)
        want.extend(struct.pack("=QQQIII", s, t, u, hit, result, truth))
    if not all(hits) or not all(wrong):
        raise ValueError(("missing accepted or unsafe forced result", hits, wrong))
    corrupt.extend(bad.values())
    p = len(isa) + 5 + len(tests) * 8
    corrupt.extend(
        ((p, 1), (p + 8, 1), (p + 16, 1), (nan32[0], 1 << 22), (nan64[0] + 4, 1 << 19))
    )
    want.extend(struct.pack("=I", len(rows)))
    digest = hashlib.sha256(stream)
    digest.update(want[len(isa) + 1 :])
    report = (
        f"Ordered sums {isa} fma={contract} rows={len(rows)} terms={count} probes={len(tests)} "
        f"hits={','.join(map(str, hits))} forced-errors={','.join(map(str, wrong))} "
        f"sha256={digest.hexdigest()}"
    )
    return stream, want, nan32, nan64, report, corrupt


def run(exe, packet, mutate=False):
    stream, want, nan32, nan64, report, changes = packet
    output = subprocess.check_output([Path(exe).resolve()], input=stream, timeout=45)
    verify(output, want, nan32, nan64)
    print(report)
    if mutate:
        for i, mask in changes:
            data = bytearray(output)
            (word,) = struct.unpack_from("=I", data, i)
            struct.pack_into("=I", data, i, word ^ mask)
            try:
                verify(data, want, nan32, nan64)
            except ValueError:
                continue
            raise ValueError(("mutation survived", i, mask))
        for data in (output[:-4], output + b"\0", b"wrong" + output[5:]):
            try:
                verify(data, want, nan32, nan64)
            except ValueError:
                continue
            raise ValueError("invalid response frame survived")
        print(
            "Ordered sums rejected trace, forced result, decision, NaN and framing mutations"
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("isa", choices=("portable", "avx2", "avx512"))
    parser.add_argument("exe", type=Path)
    parser.add_argument("--mutations", action="store_true")
    parser.add_argument("--fma", type=int, choices=range(4), required=True)
    args = parser.parse_args()
    run(args.exe, packet(args.isa, args.fma), args.mutations)


if __name__ == "__main__":
    main()
