"""Cross-check native row decisions against the two archived readout prompts.

Check every weight, sum, quotient and scaled product on the unit rows
and two post-hoc rescalings. Run with the softmax-check executable.
"""

import argparse
import struct
import subprocess
import sys
from fractions import Fraction
from functools import cache
from itertools import batched
from math import ceil, factorial, floor
from pathlib import Path
from typing import NamedTuple

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "tests/inference"))
from tests.cross import binary32 as fp
from tests.inference import softmax_records as records
from tests.observations.softmax import evaluate, require, total, weight

N = 49152
ARCHIVE = struct.Struct(f"<{N}I")
ARRAY = struct.Struct(f"={N}I")
HEADER = struct.Struct("=8I")
SIZE = HEADER.size + 3 * ARRAY.size
ACCEPTED, SEARCH, SERIAL = 1, 3, 4


class Result(NamedTuple):
    peak: int
    word: int
    divided: int
    scaled: int
    direct_path: int
    scaled_path: int
    denominator: int
    weights: tuple[int, ...]
    quotients: tuple[int, ...]
    products: tuple[int, ...]


def native(binary: Path, rows):
    for batch in batched(rows, 8):
        data = b"".join(ARRAY.pack(*ARCHIVE.unpack(row)) for row in batch)
        output = subprocess.check_output([binary, "--rows"], input=data)
        require(len(output) == SIZE * len(batch), "native result extent")
        for i in range(len(batch)):
            ordinal, *fields = HEADER.unpack_from(output, i * SIZE)
            require(ordinal == i, "missing or repeated native row")
            start = i * SIZE + HEADER.size
            vectors = (
                ARRAY.unpack_from(output, start + j * ARRAY.size) for j in range(3)
            )
            yield Result(*fields, *vectors)


@cache
def factor(units: int) -> tuple[int, int]:
    """Enclose exp(-x) in integer multiples of 2^-149 for 0 <= x <= 32.

    Evaluate the degree-24 Taylor polynomial at -x/32 exactly. The
    alternating series puts the remainder in [-1/25!, 0]. Round out
    before each squaring to keep the integer lengths bounded.
    """
    u = fp.UNIT
    y = Fraction(units, 32 * u)
    require(0 <= y <= 1, "gap outside the unit-row Taylor bound")
    p = Fraction(1)
    for i in range(24, 0, -1):
        p = 1 - y * p / i
    lo = floor((p - Fraction(1, factorial(25))) * u)
    hi = ceil(p * u)
    for _ in range(5):
        lo, hi = lo * lo // u, -(-hi * hi // u)
    return lo, hi


def unit_weight(gap: int) -> int:
    # Split the 24-bit significand into three bytes. Only a few thousand
    # distinct small factors need rational arithmetic over the whole panel.
    value = fp.units(gap)
    shift = max(0, value.bit_length() - 24)
    significand = value >> shift
    require(0 <= value <= 32 * fp.UNIT, "unexpected unit gap")
    lo = hi = 1
    for offset in (0, 8, 16):
        a, b = factor(((significand >> offset) & 255) << (offset + shift))
        lo *= a
        hi *= b
    # A product of three factors is in units of (2^-149)^3.
    word = fp.encode(lo, fp.UNIT**2)
    if word != fp.encode(hi, fp.UNIT**2):
        raise ValueError(f"unresolved unit gap {gap:08x}")
    return word


def unit(binary: Path, rows) -> None:
    winners = {}
    for row, observed in zip(rows, native(binary, rows), strict=True):
        margin = records.inspect(row)
        k, m, rival, _ = margin.leaders
        require(observed[:6] == (k, m, k, k, ACCEPTED, ACCEPTED), "unit peak decision")
        d = observed.denominator
        require(fp.ONE <= d <= fp.encode(N * fp.UNIT), "unit serial sum out of range")
        require(
            all(
                w == unit_weight(fp.sub(m, x) & fp.MASK)
                for w, x in zip(observed.weights, ARCHIVE.unpack(row), strict=True)
            ),
            "unit exponential",
        )
        require(total(observed.weights) == d, "unit serial sum")
        r = fp.divide(fp.ONE, d)
        require(
            all(
                p == fp.divide(w, d) and q == fp.mul(w, r)
                for w, p, q in zip(
                    observed.weights, observed.quotients, observed.products, strict=True
                )
            ),
            "unit probability",
        )
        other = weight(margin.gap)
        for words, top, next_word in (
            (observed.weights, fp.ONE, other),
            (observed.quotients, r, fp.divide(other, d)),
            (observed.products, r, fp.mul(other, r)),
        ):
            require(
                max(words) == top == words[k]
                and words.count(top) == 1
                and words[rival] == next_word < top,
                "unit native maximum",
            )
        winners[row] = k
    records.check_positions(rows, winners)
    require(len(winners) == 74, "unit readout coverage")


def calibration(binary: Path, row: bytes):
    original = ARCHIVE.unpack(row)
    inputs = []
    for shift in (16, 17):
        xs = tuple(fp.encode(fp.units(x), 1 << shift, x == fp.SIGN) for x in original)
        require(
            all(
                fp.units(y) << shift == fp.units(x)
                for x, y in zip(original, xs, strict=True)
            ),
            "inexact rescaling",
        )
        inputs.append(ARCHIVE.pack(*xs))

    changes = []
    for raw, observed, winner in zip(
        inputs, native(binary, inputs), (77, 28), strict=True
    ):
        xs = ARCHIVE.unpack(raw)
        ref = evaluate(xs)
        for g, w in zip(ref.gaps, ref.weights, strict=True):
            records.check_weight(g, w)
        r = fp.divide(fp.ONE, ref.denominator)
        scaled = tuple(fp.mul(w, r) for w in ref.weights)
        require(
            (ref.winner, scaled.index(max(scaled))) == (winner, 77),
            "calibration winner",
        )
        require(
            observed[:7] == (77, xs[77], winner, 77, SERIAL, SEARCH, ref.denominator),
            "calibration decision or denominator",
        )
        require(observed.weights == ref.weights, "calibration exponential")
        require(observed.quotients == ref.probabilities, "calibration division")
        require(observed.products == scaled, "calibration reciprocal multiplication")
        changes.append(
            sum(a != b for a, b in zip(ref.probabilities, scaled, strict=True))
        )
    return changes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    binary = parser.parse_args().binary.resolve(strict=True)
    rows, selected, _ = records.archive()
    row = selected["[xd", 3, 15, 0]
    records.check_tag(("[xd", 3, 15, 0), records.inspect(row))
    unit(binary, rows)
    changes = calibration(binary, row)
    require(changes == [16540, 16495], "changed calibration differences")
    for data, why in (
        (b"", b"readout stream"),
        (row[:-4], b"short readout row"),
        (ARRAY.pack(*([0] * (N - 1)), fp.INF), b"nonfinite row"),
    ):
        run = subprocess.run(
            [binary, "--rows"], input=data, capture_output=True, check=False
        )
        require(
            run.returncode == 1 and not run.stdout and why in run.stderr,
            "malformed readout accepted or wrong failure",
        )
    print(
        f"Native softmax width={N} unit_rows=74 checked_lanes={N * len(rows)} "
        "calibration direct=77,28 scaled=77,77 "
        f"word_changes={changes[0]},{changes[1]}"
    )


if __name__ == "__main__":
    main()
