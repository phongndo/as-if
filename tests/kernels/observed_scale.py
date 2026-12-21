"""Evaluate both endpoints with exact integers, including a rounded reciprocal."""

import argparse
import hashlib
import struct
import subprocess
from pathlib import Path

import square_mean as sq
from square_mean_ref import (
    DINF,
    EPS,
    INF,
    SIGN,
    mean,
    reference,
    rounded,
    scale,
    wide_units,
)


def guard(t, n, eps):
    if not 1 <= n <= 2**27 or t >= DINF - (n - 1):
        return 0, sq.POISON, False
    unit = 1 << 1074
    inv = rounded(unit, n, 52, DINF)
    p = rounded(wide_units(t) * wide_units(inv), unit, 52, DINF)
    r = 2 * n - 1
    a, b = mean(max(0, p - r), 1), mean(min(DINF, p + r), 1)
    if not a <= b <= a + 1:
        raise ValueError(("CastWindow violated", t, n, a, b))
    x, y = scale(a, eps), scale(b, eps)
    return (1, x, a != b) if x == y else (0, sq.POISON, False)


def standalone():
    for t, n in sq.guards():
        for eps in (0, 1, EPS, INF - 1):
            yield t, n, eps
    # Exercise count and binary64 rank cuts without allocating long rows.
    for n in (2**27 - 1, 2**27, 2**27 + 1, 0xFFFFFFFF):
        for t in (0, 1, 0x3FF0000000000000, DINF - n, DINF - n + 1, DINF):
            yield t, n, EPS
    for t, n in ((0x3FFBFFFFFFFFFFF1, 7), (0x3FF00003FFFF0000, 262145)):
        yield t, n, EPS


def groups():
    yield 2**32 - 1, [], EPS
    for row, eps in sq.cases():
        yield len(row), [row], eps
    for n in (64, 128, 2304, 2305):
        base = sq.boundary(n)
        rows = [[v - (i << 23) if v else 0 for v in base] for i in range(8)]
        for eps in (EPS, 0):
            yield n, rows, eps


def packet(isa):
    tests = list(standalone())
    jobs = list(groups())
    nans = []
    replay = merged = 0
    result = bytearray()
    body = bytearray()
    for n, rows, eps in jobs:
        result.extend(struct.pack("=III", n, len(rows), eps))
        words = bytearray()
        for row in rows:
            raw = struct.pack(f"={n}I", *row)
            result.extend(raw)
            body.extend(raw)
            if not n:
                continue
            t = sq.tree(row)
            tests.append((t, n, eps))
            ok, y, different = guard(t, n, eps)
            m, a, out = reference(row, eps)
            if ok and a != y:
                raise ValueError(("false acceptance", n, t, m, a, y))
            if n >= 32:
                merged += different
                replay += 1 - ok
            words.extend(struct.pack(f"={n}I", *out))
        result.extend(words.translate(bytes(reversed(range(256)))))
        for _ in range(2):
            nans.extend(
                len(body) + i * 4
                for i, (w,) in enumerate(struct.iter_unpack("=I", words))
                if w & (SIGN - 1) > INF
            )
            body.extend(words)
    stream = bytearray(struct.pack("=I", len(tests)))
    want = bytearray((isa + "\n").encode())
    for t, n, eps in tests:
        stream.extend(struct.pack("=IQI", n, t, eps))
        ok, x, _ = guard(t, n, eps)
        want.extend(struct.pack("=II", ok, x))
    stream.extend(struct.pack("=I", len(jobs)))
    stream.extend(result)
    nans = [len(want) + i for i in nans]
    want.extend(body)
    want.extend(struct.pack("=I", len(jobs)))
    if not merged or not replay or not nans:
        raise ValueError("incomplete endpoint exercise")
    h = hashlib.sha256(stream)
    h.update(want[len(isa) + 1 :])
    summary = f"probes={len(tests)} cases={len(jobs)} merged={merged} rejected={replay} sha256={h.hexdigest()}"
    return stream, want, nans, summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("isa", choices=("portable", "avx2", "avx512"))
    parser.add_argument("exe", type=Path)
    args = parser.parse_args()
    data, want, nans, summary = packet(args.isa)
    out = subprocess.check_output([args.exe.resolve()], input=data, timeout=60)
    sq.verify(out, want, nans, [])
    for pos in (len(args.isa) + 1, nans[0] + 2, len(want) - 5):
        mutant = bytearray(out)
        mutant[pos] ^= 64
        try:
            sq.verify(mutant, want, nans, [])
        except ValueError:
            continue
        raise ValueError("accepted changed scale response")

    print("Observed RMS", args.isa, summary)


if __name__ == "__main__":
    main()
