"""Certify the finite sampling distribution and compare same-draw decisions.

A distribution here uses all 2^24 equally weighted numerators. This does
not assume any given finite Philox stream covers that grid uniformly.
"""

import argparse
import hashlib
import random
import struct
import subprocess
import sys
from pathlib import Path
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from tests.cross import attention_word as att
    from tests.cross import binary32 as f
else:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "cross"))
    import attention_word as att
    import binary32 as f

HERE = Path(__file__).resolve().parent
PROBE = Path("build/smol-law")
N = 1 << 24
MASK = (1 << 32) - 1
SMOL = "2727d48756f102479e57755242ec56cb1f2f6d7ae73e589de670b06b14e348b2"
EPS = (0x38D1B717, 0x3A83126F, 0x3C23D70A)  # binary32 1e-4, 1e-3, 1e-2


def draw(req, step, seed=0x20261220):
    # Philox4x32-10. Use Python exact products and extract the
    # high 24 bits after the last round as in the model harness.
    a, b, c, d = step, req, 0, 0
    for i in range(10):
        hi, lo = divmod(c * 0xCD9E8D57, 1 << 32)
        h, l = divmod(a * 0xD2511F53, 1 << 32)
        a, b, c, d = (
            hi ^ b ^ ((seed + i * 0x9E3779B9) & MASK),
            lo,
            h ^ d ^ ((i * 0xBB67AE85) & MASK),
            l,
        )
    return a >> 8


def softmax(words):
    # Independent exact-integer evaluation of this particular rounded
    # polynomial algorithm. The temperature is binary32 0.8.
    inv = f.divide(f.ONE, 0x3F4CCCCD)
    tiles = []

    def scale(z, s):
        return f.encode(f.units(z), 1 << s)

    peak = total = 0
    for j in range(0, len(words), 16):
        z = [
            att.coefficient(f.mul(f.mul(x, inv), 0x3FB8AA3B)) for x in words[j : j + 16]
        ]
        top = max(e for e, _ in z)
        leaves = [scale(c, top - e) for e, c in z]
        local = att.tree(leaves + [0] * (16 - len(leaves)))
        if j:
            high = max(peak, top)
            total = f.add(scale(total, high - peak), scale(local, high - top))
            peak = high
        else:
            peak, total = top, local
        tiles.append((top, leaves))
    reciprocal = f.divide(f.ONE, total)
    return [
        f.mul(y, scale(reciprocal, peak - t)) for t, leaves in tiles for y in leaves
    ]


def cut(total, prefix):
    # Boundary between the prefix word and its predecessor. A tie
    # goes down precisely when the prefix encoding is odd.
    if prefix == 0:
        return 0
    numerator = N * (f.units(prefix - 1) + f.units(prefix))
    q, r = divmod(numerator, 2 * f.units(total))
    return min(N, q + int(r != 0 or prefix % 2 == 1))


def partition(probs):
    if not probs or any(p >= f.INF for p in probs):
        raise ValueError("invalid nonnegative probabilities")
    order = sorted(range(len(probs)), key=lambda i: -probs[i])
    lo = f.mul(probs[order[0]], 0x3D4CCCCD)
    prefixes = []
    total = 0
    for i in order[:40]:
        if probs[i] < lo:
            break
        total = f.add(total, probs[i])
        prefixes.append((i, total))
        if total >= 0x3F666666:
            break
    if not 0 < total < f.INF:
        raise ValueError("invalid total")
    # The production loop returns the last ID on fallthrough.
    ends = [(i, cut(total, p)) for i, p in prefixes[:-1]] + [(prefixes[-1][0], N)]
    return total, ends


def law(words, full=False, grid=False):
    n = len(words)
    cmd = [str(PROBE)] + (["--grid"] if grid else [])
    data = subprocess.check_output(cmd, input=struct.pack(f"<{n + 1}I", n, *words))
    probs = list(struct.unpack_from(f"<{n}I", data))
    if full and probs != softmax(words):
        raise ValueError("integer softmax mismatch")
    count, total = struct.unpack_from("<II", data, 4 * n)
    ends = list(struct.iter_unpack("<II", data[4 * n + 8 :]))
    if count != len(ends) or (total, ends) != partition(probs):
        raise ValueError("different candidates, prefix rounding or grid cutoff")
    return masses(ends)


def masses(ends):
    prev = 0
    bins = {}
    for i, t in ends:
        if i in bins or not prev <= t <= N:
            raise ValueError("invalid partition")
        bins[i] = t - prev
        prev = t
    if prev != N:
        raise ValueError("missing draws")
    return bins


def intervals(bins):
    pos = 0
    ans = {}
    for i, m in bins.items():
        ans[i] = (pos, pos + m)
        pos += m
    if pos != N:
        raise ValueError("bad mass")
    return ans


def sample(bins, k):
    for i, m in bins.items():
        if k < m:
            return i
        k -= m
    raise ValueError("out of grid")


def mismatch(a, b):
    # The event 'same ID' is the disjoint union of equal-ID overlaps.
    left, right = intervals(a), intervals(b)
    equal = 0
    for t in left.keys() & right.keys():
        x, y = left[t]
        p, q = right[t]
        equal += max(0, min(y, q) - max(x, p))
    return N - equal


def by_id(bins):
    # Reorder integer counts, never the floating-point additions.
    return dict(sorted(bins.items()))


def compare(a, b):
    tv2 = sum(abs(a.get(i, 0) - b.get(i, 0)) for i in a.keys() | b.keys())
    native = mismatch(a, b)
    canonical = mismatch(by_id(a), by_id(b))
    if tv2 % 2 or not tv2 // 2 <= min(native, canonical) <= max(native, canonical) <= N:
        raise ValueError("coupling bound")
    return tv2 // 2, native, canonical


def perturbed(words, index):
    s = 0x13579BDF ^ ((index * 2654435761) & MASK)
    result = []
    for x in words:
        s ^= (s << 13) & MASK
        s ^= s >> 17
        s ^= (s << 5) & MASK
        result.append(f.add(x, EPS[index] | (0 if s & 1 else f.SIGN)))
    return result


def smol(path, all_rows):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != SMOL:
        raise ValueError("unrecognized control trace")
    width = 16 * 49152
    chunk = (16 + width + 2 * 30 * 3 * 54 * 64) * 4
    for request in range(4):
        ids = struct.unpack_from("<16I", raw, request * chunk)
        for step in range(16):
            focus = (request, step) == (2, 0)
            if not focus and not all_rows:
                continue
            start = request * chunk + 64 + step * 49152 * 4
            words = struct.unpack_from("<49152I", raw, start)
            a = law(words, full=focus, grid=focus)
            if sample(a, draw(request, step)) != ids[step]:
                raise ValueError("sampled token mismatch")
            for j in range(3):
                b = law(perturbed(words, j), full=focus, grid=focus)
                flips = sum(
                    sample(a, k) != sample(b, k)
                    for k in (draw(request, t) for t in range(1000))
                )
                if focus and flips != (0, 11, 23)[j]:
                    raise ValueError("did not reproduce earlier draws")
                print(
                    "smol",
                    request,
                    step,
                    j,
                    len(a),
                    len(b),
                    *compare(a, b),
                    flips,
                    flush=True,
                )


def qwen(folder):
    """Apply the same sampling policy to saved BF16 Qwen scores.

    Use only steps whose preceding exact-head token sequences match.
    """
    log = (HERE / "qwen/evidence/paths.txt").read_text().splitlines()
    table = {}
    prefix = {}
    for top, digests in zip(
        (s.split() for s in log if s.startswith("top ")),
        (s.split() for s in log if s.startswith("digests ")),
        strict=True,
    ):
        _, name, mode, t, _, token, *_ = top
        label = f"{name}-{mode}-{t}"
        raw = (folder / f"{label}.scores").read_bytes()
        if len(raw) != 303872 or hashlib.sha256(raw).hexdigest() != digests[2]:
            raise ValueError(f"unexpected score vector {label}")
        traj = prefix.setdefault((name, mode), [])
        if len(traj) != int(t):
            raise ValueError(label)
        a = law([x << 16 for (x,) in struct.iter_unpack("<H", raw)], full=False)
        if mode == "base":
            table[name, t] = (traj.copy(), a)
        else:
            previous, b = table[name, t]
            if previous != traj:
                raise ValueError(f"unaligned history for {label}")
            print("qwen", label, len(b), len(a), *compare(b, a), flush=True)
        traj.append(token)


def controls():
    if draw(0, 0, 0) != 0x6627E8:
        raise ValueError("Philox control")
    if cut(0x3F400000, 0x3F200000) != 13981013:
        raise ValueError("rounded product witness")
    # Odd and even owner at equality, power-of-two seams and zero.
    rng = random.Random(6489)
    for total in (1, 2, 3, 0x800000, 0x3E800001, f.ONE, 0x3F800001):
        for prefix in (
            0,
            total,
            total - 1,
            *(rng.randint(0, total) for _ in range(256)),
        ):
            t = cut(total, prefix)
            for k in (0, N - 1, t - 1, t):
                if 0 <= k < N and (f.encode(k * f.units(total), N) < prefix) != (k < t):
                    raise ValueError("boundary check")
    for width in [1, 2, 15, 16, 17, 63, 97]:
        law(
            [f.encode(rng.randint(-1024, 1024) * f.UNIT, 32) for _ in range(width)],
            full=True,
        )
    law([f.ONE] * 99, full=True)
    pair = [{0: N // 2, 1: N // 2}, {1: N // 2, 0: N // 2}]
    if compare(*pair) != (0, N, 0):
        raise ValueError("wrong equal-mass coupling")
    for bad in [[], [(0, N - 1)], [(0, N), (0, N)], [(0, 5), (1, 4), (2, N)]]:
        try:
            masses(bad)
        except ValueError:
            continue
        raise ValueError(f"accepted invalid partition {bad}")
    print("integer probabilities, filters, grid cuts and coupling controls passed")


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--smol", type=Path)
    p.add_argument("--all-rows", action="store_true")
    p.add_argument("--qwen", type=Path)
    args = p.parse_args()
    if args.all_rows and not args.smol:
        p.error("--all-rows needs --smol")
    controls()
    if args.smol:
        smol(args.smol, args.all_rows)
    if args.qwen:
        qwen(args.qwen)
