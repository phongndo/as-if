"""What does a Q8-only FMA certificate cover on fixed raw dots?

Classify each activation group against every legal weight and weight
scale. Separately count exact products on the supplied weights. Compare
unconditional FMA splitting with the captured fused x86 order. All
differences here precede the tensor-wide scale.
"""

import argparse
import ctypes as ct
import hashlib
import math
import struct
from collections import Counter
from pathlib import Path

import ggml_probe
import q8_ref
import test_fusion
import test_peak
import test_q8
from state import require

# Unsigned scale times 512, signed E2M1 times two, half times 2^24.
# Thus one integer unit of a product or accumulator is 2^-34.
WEIGHT = tuple(q8_ref.scale(i, 3) for i in range(127))
CODES = test_peak.CODES


def rounded(x):
    n = abs(x)
    s = n.bit_length() - 24
    if s <= 0:
        return x
    # Add half an ulp minus one plus the last retained bit.
    y = (n + (1 << (s - 1)) - 1 + ((n >> s) & 1)) >> s << s
    return -y if x < 0 else y


def reduce8(a):
    for n in (4, 2, 1):
        a = [rounded(a[i] + a[i + n]) for i in range(n)]
    return struct.pack("<f", math.ldexp(a[0], -34))


def classify(raw, probe, counts):
    groups = q8_ref.read_acts(raw)
    result = []
    for r, (d, q) in enumerate(groups):
        h = struct.unpack_from("<H", raw, 34 * (r // 2))[0]
        require(d == math.ldexp(test_peak.HALF[h], 24), "activation scale")
        hits = []
        for j in range(0, 16, 4):
            codes = q[j : j + 4]
            peak = test_peak.reference(codes)
            ok = test_peak.predicted(peak, h)
            got = probe(struct.pack("<4b", *codes), 4, h)
            require(got == 2 * peak + ok, ("C guard", codes, h))
            hits.append(ok)
        counts["eligible4"] += sum(hits)
        counts["eligible16"] += all(hits)
        counts["groups"] += 4
        if r % 2:
            counts["eligible32"] += all(hits) and all(result[-1][2])
        result.append((d, q, hits))
    return result


def replay(w, raw, probe, counts):
    groups = classify(raw, probe, counts)
    rows, rem = divmod(len(w), 9 * len(groups))
    require(not rem and rows > 0, "shape")
    fused, separate = bytearray(), bytearray()
    records = struct.iter_unpack("<4B8s8s8s8s", w)
    exact = eligible = affected = updates = histories = local = 0
    for _ in range(rows):
        a, b = [0] * 8, [0] * 8
        diverged = False
        for i, (d, q, hits) in enumerate(groups):
            j = i % 4
            if not j:
                block = next(records)
            weight = block[4 + j]
            factor = WEIGHT[block[j]] * d
            for k in range(4):
                index = (k % 2) * 4
                shift = (k // 2) * 4
                pos = k * 4
                dot = (
                    CODES[(weight[index] >> shift) & 15] * q[pos]
                    + CODES[(weight[index + 1] >> shift) & 15] * q[pos + 1]
                    + CODES[(weight[index + 2] >> shift) & 15] * q[pos + 2]
                    + CODES[(weight[index + 3] >> shift) & 15] * q[pos + 3]
                )
                term = dot * factor
                p = rounded(term)
                eligible += hits[k]
                if p == term:
                    exact += 1
                slot = 4 * (i % 2) + k
                previous = a[slot]
                a[slot] = rounded(previous + term)
                # Local sensitivity holds the incoming fused accumulator
                # fixed. Affected counts include propagated differences.
                if p != term:
                    require(not hits[k], ("inexact certified product", i, k))
                    local += a[slot] != rounded(previous + p)
                b[slot] = rounded(b[slot] + p)
                affected += a[slot] != b[slot]
                diverged |= a[slot] != b[slot]
                updates += 1
        u, v = reduce8(a), reduce8(b)
        fused += u
        separate += v
        histories += diverged
        counts["different"] += u != v
        require(diverged or u == v, "unexpected output divergence")
    counts.update(
        rows=rows,
        exact=exact,
        eligible=eligible,
        affected=affected,
        histories=histories,
        local=local,
        updates=updates,
    )
    return bytes(fused), bytes(separate)


def controls(probe, split):
    tally = Counter()
    for case, _, w, x, y in test_fusion.cases():
        a, b = replay(w, x, probe, tally)
        require(a == y[4:] and b == bytes(4), ("control", case))
    require(
        tally["rows"] == 1744
        and tally["different"] == 872
        and tally["updates"] - tally["exact"] == 1744,
        ("control counts", tally),
    )
    mixed = Counter()
    h = hashlib.sha256()
    for name, w, x in test_q8.synthetic():
        a, b = replay(w, x, probe, mixed)
        both = q8_ref.reference(w, x)
        require(both[len(a) :] == a, ("mixed fused", name))
        test_q8.driver(split, w, x, both[: len(a)] + b, name)
        h.update(a + b)
    require(
        mixed
        == {
            "affected": 2079,
            "different": 29,
            "eligible": 16912,
            "eligible16": 133,
            "eligible32": 64,
            "eligible4": 672,
            "exact": 84275,
            "groups": 4128,
            "histories": 66,
            "local": 91,
            "rows": 256,
            "updates": 85504,
        }
        and h.hexdigest()
        == "c72f3ffeeec456c5ca365ea463ba7d7608518f6c24ab269b3d136bac2f5c4f83",
        ("mixed coverage", mixed, h.hexdigest()),
    )
    print(
        "NV Q8 split controls",
        tally["rows"],
        tally["different"],
        mixed["different"],
        h.hexdigest(),
    )


# Rerun only with the pinned external packet and both physical captures.
EXPECTED = {
    2304: (
        {
            "affected": 1097246,
            "different": 8258,
            "eligible": 9460224,
            "eligible16": 608,
            "eligible32": 251,
            "eligible4": 4106,
            "exact": 23625548,
            "groups": 10368,
            "histories": 35956,
            "local": 86821,
            "rows": 41472,
            "updates": 23887872,
        },
        "e68096cab8c776e0972aec7e31a6680cde738efb569f71ee5308cf570cd0bc2c",
    ),
    1152: (
        {
            "affected": 213827,
            "different": 3272,
            "eligible": 7916544,
            "eligible16": 485,
            "eligible32": 179,
            "eligible4": 3436,
            "exact": 11882385,
            "groups": 5184,
            "histories": 18320,
            "local": 24271,
            "rows": 41472,
            "updates": 11943936,
        },
        "499240b5cc5929bbd6ef4d6cc00b527b97c2c0fb589194dc8d27025a3e50e044",
    ),
}


def physical(paths, probe, split):
    packet, apple, amd = (path.read_bytes() for path in paths)
    for buf, pin in zip(
        (packet, apple, amd), (test_q8.INPUT, *test_q8.LIBRARY), strict=True
    ):
        require(hashlib.sha256(buf).hexdigest() == pin, "capture identity")
    start = 0
    for expected_width, (w, vectors) in zip(
        EXPECTED, ggml_probe.batches(packet), strict=True
    ):
        tally = Counter()
        sha = hashlib.sha256()
        for x in vectors:
            q = q8_ref.encode(x, False)
            end = start + len(q)
            require(
                q == q8_ref.encode(x, True) == amd[start:end] == apple[start:end],
                "activation identity",
            )
            a, b = replay(w, q, probe, tally)
            require(
                len(a) == len(b) == 9216 and a == amd[end : end + 9216],
                "captured x86 result",
            )
            test_q8.driver(split, w, q, apple[end : end + 9216] + b, end)
            sha.update(b)
            start = end + 9216
        width = len(vectors[0]) // 4
        require(
            tally["rows"] == 41472
            and tally["groups"] == 18 * width // 4
            and tally["updates"] == tally["groups"] * 2304
            and tally["eligible"] == tally["eligible4"] * 2304,
            "projection coverage",
        )
        require(
            width == expected_width and (tally, sha.hexdigest()) == EXPECTED[width],
            ("replay", width, tally, sha.hexdigest()),
        )
        print(width, dict(sorted(tally.items())), sha.hexdigest(), flush=True)
    require(start == len(apple) == len(amd), "output lengths")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("library", type=Path)
    parser.add_argument("split", type=Path)
    parser.add_argument("--physical", type=Path, nargs=3)
    args = parser.parse_args()
    probe = ct.CDLL(str(args.library.resolve())).check_peak
    probe.argtypes = (ct.c_char_p, ct.c_uint, ct.c_uint)
    probe.restype = ct.c_uint
    controls(probe, args.split)
    if args.physical:
        physical(args.physical, probe, args.split)
