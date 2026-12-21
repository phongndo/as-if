"""Account for every projection slot, including the rows that lost.

The two raw FP32 captures are SGEMM at one and sixteen queries. The
independent exact and interval arrays come from screen.py --triplets.
These arrays are too large to retain here. Check per-query commitments,
the full source transcript and a direct local byte comparison separately.
"""

import argparse
import hashlib
import struct
from pathlib import Path

import dot16
import head_cases

ROWS = 151936


def distance(x, y):
    """Representable steps between finite binary32 values. Identify both zeros."""

    def rank(a):
        return -(a & 0x7FFFFFFF) if a >> 31 else a

    return abs(rank(x) - rank(y))


def narrow(x):
    if x & 0x7FFFFFFF >= 0x7F800000:
        raise ValueError("nonfinite")
    return (x + 32767 + ((x >> 16) & 1)) >> 16


def wide(scores):
    return list(struct.unpack(f"<{ROWS}I", scores))


def array128(block):
    return [a + (b << 64) for a, b in struct.iter_unpack("<Qq", block)]


def compare(name, a, b):
    steps = [distance(x, y) for x, y in zip(a, b, strict=True)]
    i = max(range(ROWS), key=steps.__getitem__)
    # Compare signed integers in units of the binary32 subnormal.
    delta = [
        abs(dot16.decode(x, 23, 127) - dot16.decode(y, 23, 127))
        for x, y in zip(a, b, strict=True)
    ]
    j = max(range(ROWS), key=delta.__getitem__)

    def top(values):
        return max(range(ROWS), key=lambda k: dot16.decode(values[k], 23, 127))

    print(
        "pair",
        name,
        top(a),
        top(b),
        sum(x != y for x, y in zip(a, b, strict=True)),
        sum(narrow(x) != narrow(y) for x, y in zip(a, b, strict=True)),
        steps[i],
        i,
        f"{a[i]:08x}",
        f"{b[i]:08x}",
        delta[j] * 2.0**-149,
        j,
        f"{a[j]:08x}",
        f"{b[j]:08x}",
    )


def schedule(lo, hi, exact, expected, count):
    if not all(a <= x <= b for a, b, x in zip(lo, hi, exact, strict=True)):
        raise ValueError("invalid enclosure")
    order = range(len(lo))
    winner = max(order, key=exact.__getitem__)
    floor = max(order, key=lo.__getitem__)
    survivors = [k for k, h in enumerate(hi) if h >= lo[floor]]
    if (winner, len(survivors)) != (expected, count):
        raise ValueError("wrong winner or number of survivors")

    def need(target, i):
        return {j for j in order if lo[j] < hi[j] and (hi[j], -j) >= (target[i], -i)}

    # Best-first, with known scores at trivial intervals requiring no
    # reads. After the first score reaches all remaining upper endpoints
    # there is no need to probe any other interval.
    asked = []
    best = lo[floor], -floor
    for j in sorted(survivors, key=lambda j: (-hi[j], j)):
        if (hi[j], -j) <= best:
            break
        asked.append(j)
        best = max(best, (exact[j], -j))
    mandatory = need(exact, winner)
    uniform = need(lo, floor)
    if (
        best != (exact[winner], -winner)
        or set(asked) != mandatory
        or not mandatory <= uniform <= set(survivors)
    ):
        raise ValueError("certificate violation")
    # Reconstruct the calls implied by head_choose, including its
    # possibly suboptimal center seed and original matrix row order.
    seed = max(order, key=lambda j: lo[j] + hi[j])
    cpu = [seed]
    best = exact[seed], -seed
    for j in order:
        if j != seed and (hi[j], -j) > best:
            cpu.append(j)
            best = max(best, (exact[j], -j))
    if best != (exact[winner], -winner) or not mandatory <= set(cpu):
        raise ValueError("incorrect CPU schedule")
    return seed, cpu, asked, uniform


def run(folder, reference):
    outputs = {}
    for label in ("fp1", "fp16", "values"):
        path = folder / (label + ".bin")
        data = path.read_bytes()
        print("blob", label, len(data), hashlib.sha256(data).hexdigest())
        outputs[label] = data
    if outputs["values"] != reference.read_bytes():
        raise ValueError("CPU and CUDA arrays differ")
    records = head_cases.commitments(head_cases.REAL)
    if (
        len(records) != 16
        or len(outputs["fp16"]) != 16 * ROWS * 4
        or len(outputs["values"]) != 16 * ROWS * 48
    ):
        raise ValueError("unexpected lengths")
    saved = (head_cases.RECORDS / "screen.txt").read_text().splitlines()
    decisions = [line.split() for line in saved if line.startswith("decision ")]
    if len(decisions) != len(records):
        raise ValueError("decision count")
    key = hashlib.sha256()
    for i, (name, expected, count, digest) in enumerate(records):
        block = outputs["values"][i * ROWS * 48 : (i + 1) * ROWS * 48]
        if hashlib.sha256(block).hexdigest() != digest:
            raise ValueError("wrong query transcript")
        lo, hi, exact = (
            array128(block[k * ROWS * 16 : (k + 1) * ROWS * 16]) for k in range(3)
        )
        seed, cpu, asked, uniform = schedule(lo, hi, exact, expected, count)
        if decisions[i] != [
            "decision",
            name,
            str(seed),
            str(expected),
            str(len(cpu)),
            str(exact[expected]),
        ]:
            raise ValueError("CPU replay differs")
        key.update(
            struct.pack("<I", expected)
            + exact[expected].to_bytes(16, "little", signed=True)
        )
        if i in (0, 15):
            print("decision_hash", i + 1, key.hexdigest())
        print("refine", name, count, len(uniform), len(cpu), len(asked), *asked)
        actual = wide(outputs["fp16"][i * ROWS * 4 : (i + 1) * ROWS * 4])
        ideal = [dot16.rounded(x, -96, 23, 127) for x in exact]
        direct = [dot16.rounded(x, -96, 7, 127) for x in exact]
        if i == 0:
            first = wide(outputs["fp1"])
            compare("one-vs-batch", first, actual)
            compare("one-vs-rn", first, ideal)
        compare(name, actual, ideal)
        # Classify disagreements by comparing direct RN16, double
        # rounding of the exact result, and narrowing the measured FP32.
        via = list(map(narrow, ideal))
        measured = list(map(narrow, actual))

        def diff(a, b):
            return sum(x != y for x, y in zip(a, b, strict=True))

        print(
            "bf16",
            name,
            diff(direct, via),
            diff(direct, measured),
            diff(via, measured),
            sum(
                a != b and b == c for a, b, c in zip(direct, via, measured, strict=True)
            ),
            flush=True,
        )


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("reference", type=Path)
    args = p.parse_args()
    run(args.folder, args.reference)
