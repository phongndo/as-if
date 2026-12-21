"""Check last-false cut keys using integer coordinates in units of 2^-149.

The reference compares the exact difference to the adjacent *input*
words. It does not round an approximate product or evaluate an FMA.
"""

import argparse
import hashlib
import random
import struct
import subprocess
from pathlib import Path

SIGN = 1 << 31
INF = 0x7F800000
CUTS = (0xBF317217, 0x3EBC5AB2)


def units(w):
    e, t = divmod(w & (SIGN - 1), 1 << 23)
    if e == 255:
        raise ValueError("expected finite word")
    n = ((1 << 23) + t) << (e - 1) if e else t
    return -n if w & SIGN else n


def decode(k):
    return SIGN - k + SIGN if k < SIGN else k - SIGN


def accept(x, y, c):
    if max(x % SIGN, y % SIGN) > INF:
        return False
    if x % SIGN == INF or y % SIGN == INF:
        return x != y and (x == INF or y == SIGN + INF)
    s = 2 * (units(x) - units(y))
    edge = units(c) + units(c - 1 if c & SIGN else c + 1)
    return s > edge or (s == edge and c % 2 == 1)


def verify(y, c, k):
    if (
        not SIGN - INF <= k <= SIGN + INF
        or accept(decode(k), y, c)
        or (k != SIGN + INF and not accept(decode(k + 1), y, c))
    ):
        raise ValueError(f"invalid shifted comparison y={y:08x} c={c:08x} key={k:08x}")


def inputs():
    for e in range(256):
        for low in (0, 1, 2, 3, 0x400000, 0x7FFFFE, 0x7FFFFF):
            for sign in (0, SIGN):
                yield sign + (e << 23) + low
    # Cancellation, binade transitions and ties of the two-add approximation.
    for w in (*CUTS, 0x3E45C85A, 0xBDF16ACA, 0x33000000, 0x32800000):
        for delta in range(-2048, 2049):
            yield w + delta
            yield (w + delta) ^ SIGN
    rng = random.Random(2897331)
    for _ in range(65536):
        yield rng.getrandbits(32)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("driver", type=Path)
    args = p.parse_args()
    words = list(dict.fromkeys(inputs()))
    data = struct.pack(f"={len(words)}I", *words)
    out = subprocess.check_output([args.driver, "--pairs"], input=data)
    if len(out) != 8 * len(words):
        raise ValueError("incomplete key stream")
    for y, pair in zip(words, struct.iter_unpack("=II", out), strict=True):
        for c, k in zip(CUTS, pair, strict=True):
            verify(y, c, k)
    for sample in (b"", data[:5]):
        rejected = subprocess.run(
            [args.driver, "--pairs"], input=sample, capture_output=True, check=False
        )
        if rejected.returncode != 1 or b"shifted counts:" not in rejected.stderr:
            raise ValueError("accepted partial inputs")
    # Check the reader with one-step corruption at finite keys.
    for c, k in zip(CUTS, struct.unpack_from("=II", out), strict=True):
        for bad in (k - 1, k + 1):
            try:
                verify(words[0], c, bad)
            except ValueError:
                continue
            raise ValueError("reader accepted wrong boundary")
    print(f"integer cuts centers={len(words)} stream={hashlib.sha256(out).hexdigest()}")


if __name__ == "__main__":
    main()
