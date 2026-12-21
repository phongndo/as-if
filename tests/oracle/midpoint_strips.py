"""Exact binary32 inverse-root midpoint strips. Standard Python only.

A little-endian uint32 encodes a strip as (q << 22) | (p << 12) | (n - 1).
A zero word means a singleton to check explicitly. The running j starts at
M//2 and advances by n, including n=1 for each zero. The slope search is
heuristic. verify() ignores how the words were found and checks all bounds.
"""

import argparse
import hashlib
import math
import struct
from pathlib import Path

M = 1 << 24
S = 4 * M**3
SPLIT = (math.isqrt(2 * M**2) + 1) // 2


def slopes(a, d):
    """Farey neighbors and mediants near the magnitude of the derivative."""
    seen = set()
    for n in (256, 128, 64):
        num, den = 4 * S // d, (2 * a + n) ** 3
        p, q, r, s = 0, 1, 1, 0
        while q + s <= n:
            k, rem = divmod(num, den)
            if q + k * s > n:
                k = (n - q) // s
                p, q = p + k * r, q + k * s
                break
            p, q, r, s = r, s, p + k * r, q + k * s
            if rem == 0:
                p, q = r, s
                break
            num, den = den, rem
        for pair in ((p, q), (r, s), (p + r, q + s)):
            if pair not in seen:
                seen.add(pair)
                yield pair
    yield 1, 1  # suffices on any singleton with no integer solution


def valid(b, p, K, low, high, left, global_ok):
    B = 2 * b - 1
    if (K + 2 - p * B) * B * B < high:
        return False
    if left or global_ok:
        return True
    return 3 * p * B <= 2 * K and (K - p * B) * B * B <= low


def generate(cutoff=300):
    """Greedy longest strip among the candidate slopes."""
    if not 0 < 2 * cutoff < M:
        raise ValueError("expected 0 < 2*cutoff < M")
    lo, hi = S - cutoff * M, S + cutoff * M
    a = M // 2
    for limit, d in ((SPLIT, 4), (M, 2)):
        while a < limit:
            A = 2 * a + 1
            stop = min(limit, a + 4096)
            best, word = a, 0
            for p, q in slopes(a, d):
                if not (0 < p < 1024 and 0 < q < 1024):
                    continue
                low, high = 2 * q * lo // d, 2 * q * hi // d
                K = 2 * (p * a + low // (2 * A * A)) + p
                if (K + 2 - p * A) * A * A < high:
                    continue
                left = 3 * p * A >= 2 * K
                global_ok = 4 * K**3 <= 27 * p * p * low

                if not valid(best + 1, p, K, low, high, left, global_ok):
                    continue
                b, end = best + 1, stop + 1
                while b + 1 < end:
                    mid = (b + end) // 2
                    if valid(mid, p, K, low, high, left, global_ok):
                        b = mid
                    else:
                        end = mid
                best, word = b, (q << 22) | (p << 12) | (b - a - 1)
                if best == stop:
                    break
            yield word
            a = max(a + 1, best)


def verify(words, cutoff=300):
    """Validate contiguous coverage, integer inequalities, and all hits.

    Write y = 2j+1 and t = dv. When y² <= 2M², t < 2M is impossible
    since (2M-1)*2M² <= lo. All t are even. For K=2k+p and R(X,y)
    = (X-py)y², the proof checks d*R(K,y) <= 2q*lo and
    d*R(K+2,y) >= 2q*hi over the entire real interval [A,B].
    R increases up to 2X/(3p) and decreases from there, with maximum
    4X³/(27p²). A hit would give k < pj+qv < k+1, a contradiction.
    """
    if not 0 < 2 * cutoff < M:
        raise ValueError("expected 0 < 2*cutoff < M")
    lo, hi = S - cutoff * M, S + cutoff * M
    a = M // 2
    hits = []
    for i, word in enumerate(words):
        n, p, q = 1 + word % 4096, word // 4096 % 1024, word // 4194304
        b = a + n
        A, B = 2 * a + 1, 2 * b - 1
        if not (0 <= word < 2**32 and b <= M):
            raise ValueError(f"bad range at row {i}")
        if word == 0:
            # hi-lo < A², so at most one t even without spacing constraints.
            t = (hi - 1) // (A * A)
            if not (
                M <= t < 4 * M
                and t % (2 if t < 2 * M else 4) == 0
                and lo < t * A * A < hi
            ):
                raise ValueError(f"spurious singleton at j={a}")
            hits.append((a, t))
        else:
            if p == 0 or q == 0:
                raise ValueError(f"bad slope at row {i}")
            d = 4 if B * B <= 2 * M * M else 2
            k = p * a + (q * lo) // (d * A * A)
            X = 2 * k + p
            if 2 * X <= 3 * p * A:
                lower = d * (X - p * A) * A**2 <= 2 * q * lo
            elif 3 * p * B <= 2 * X:
                lower = d * (X - p * B) * B**2 <= 2 * q * lo
            else:
                lower = 4 * d * X**3 <= 54 * q * p**2 * lo
            upper = all(d * (X + 2 - p * y) * y**2 >= 2 * q * hi for y in (A, B))
            if not (lower and upper):
                raise ValueError(f"bad strip at row {i}, j={a}")
        a = b
    if a != M:
        raise ValueError(f"coverage ends at j={a}")
    return hits


def exhaustive(cutoff=300):
    """Independent scan by nearest integer t to S/y², ties upward."""
    hits = []
    for j in range(M // 2, M):
        z = (2 * j + 1) ** 2
        t = (S + z // 2) // z
        if (
            abs(t * z - S) < cutoff * M
            and M <= t < 4 * M
            and t % (2 if t < 2 * M else 4) == 0
        ):
            hits.append((j, t))
    return hits


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cutoff", type=int, default=300)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--read", type=Path, help="verify existing binary words")
    source.add_argument("--write", type=Path, help="save verified binary words")
    parser.add_argument("--scan", action="store_true", help="compare all 2**23 j")
    parser.add_argument("--hits", action="store_true", help="print j, t, signed gap")
    args = parser.parse_args()
    if args.read:
        data = args.read.read_bytes()
    else:
        data = b"".join(struct.pack("<I", w) for w in generate(args.cutoff))
    hits = verify((w for (w,) in struct.iter_unpack("<I", data)), args.cutoff)
    if args.scan and hits != exhaustive(args.cutoff):
        raise ValueError("exhaustive scan disagrees")
    if args.write:
        args.write.write_bytes(data)
    print(
        f"cutoff={args.cutoff} rows={len(data) // 4} hits={len(hits)} "
        f"bytes={len(data)} sha256={hashlib.sha256(data).hexdigest()}"
    )
    if args.hits:
        for j, t in hits:
            print(j, t, t * (2 * j + 1) ** 2 - S)


if __name__ == "__main__":
    main()
