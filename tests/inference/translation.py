"""One exact softmax gap with several different implemented token laws."""

import argparse
import random
import struct
import subprocess
from fractions import Fraction
from pathlib import Path

import law
from law import att, f

EXE = Path("build/smol-translation")
REF = Path("build/smol-translation-ref")
ROOT = Path(__file__).resolve().parent
REPORT = ROOT / "evidence/translations.txt"
N = law.N
P = 0x3F666666
START = 0x3F60FEE8
END = 0x418E0FEF
GAP = 0x3FE0FEE8
D = Fraction(1843165, 2**20)


def real(w):
    return Fraction(f.units(w), f.UNIT)


def ideal(temp):
    # Bound exp(D/T) by a positive Taylor partial sum and a geometric
    # tail with the first omitted ratio as majorant.
    x = D / temp
    total = v = Fraction(1)
    for i in range(1, 29):
        v *= x / i
        total += v
    ratio = x / 29
    if not 0 < ratio < 1:
        raise ValueError("tail ratio")
    hi = total + v * ratio / (1 - ratio)
    a, b = total / (1 + total), hi / (1 + hi)
    if not (real(P - 2) + real(P - 1)) / 2 < a < b < (real(P - 1) + real(P)) / 2:
        raise ValueError("ideal probability rounding changed")
    return a, b


def oriented(m):
    d = f.units(m) - f.units(GAP)
    b = f.encode(d)
    if f.units(b) != d:
        raise ValueError("inexact second coordinate")
    yield (m, b)
    if m != START:
        yield (b ^ f.SIGN, m ^ f.SIGN)
    if m == GAP:
        yield (m, f.SIGN)
        yield (0, m ^ f.SIGN)


def terms(x, y):
    if real(x) - real(y) != D:
        raise ValueError("incorrect gap")
    t, u = [f.mul(f.mul(i, 0x3FA00000), 0x3FB8AA3B) for i in (x, y)]
    (a, w), (b, v) = att.coefficient(t), att.coefficient(u)
    s = f.encode(f.units(v), 1 << (a - b))
    p, q = law.softmax([x, y])
    z = f.divide(w, f.add(w, s))
    exact = f.encode(f.units(w) * f.UNIT, f.units(w) + f.units(s))
    _, ends = law.partition([p, q])
    bins = law.masses(ends)
    k = bins[0]
    return [
        x,
        y,
        t,
        u,
        w,
        s,
        p,
        q,
        z,
        int(exact >= P),
        len(bins),
        k,
        law.sample(bins, law.draw(0, 0, 7)),
    ]


def points():
    rng = random.Random(2120)
    special = [(0x411C1FDD + i, 0x41000000 + i) for i in (0, 1, 8, 9)]
    all_points = list(special)
    for m in (
        START,
        START + 1,
        GAP - 1,
        GAP,
        GAP + 1,
        0x41800000,
        END - 1,
        0x412A1891,
        *(rng.randrange(START, END) for _ in range(256)),
    ):
        all_points.extend(oriented(m))
    raw = b"".join(struct.pack("=II", *pair) for pair in all_points)
    lines = subprocess.check_output([str(EXE)], input=raw).decode().splitlines()
    for pair, line in zip(all_points, lines, strict=True):
        name, *words = line.split()
        if name != "point" or [
            int(w, 16 if i < 9 else 10) for i, w in enumerate(words)
        ] != terms(*pair):
            raise ValueError(line)
    for pair in special:
        law.law(pair, full=True, grid=True)
    for bad in (raw[:-1], struct.pack("=II", GAP + 1, 0), struct.pack("=II", f.INF, 0)):
        result = subprocess.run([str(EXE)], check=False, input=bad, capture_output=True)
        if result.returncode not in (1, 2):
            raise ValueError("accepted invalid point")
    return lines[: len(special)]


def stats(record, first, last):
    fields = record.split()
    lo, hi = [int(x, 16) for x in fields[:2]]
    n = int(fields[2])
    if (lo, hi) != (first, last) or not START <= lo < hi <= END:
        raise ValueError("wrong interval")
    if n != 2 * (hi - lo) - (lo == START) + 2 * (lo <= GAP < hi):
        raise ValueError("wrong cardinality")
    smallest, biggest = list(map(int, fields[5:7]))
    peak = tuple(int(x, 16) for x in fields[7:9])
    hist = list(map(int, fields[9:]))
    if len(hist) != 8 or min(hist) < 0 or sum(hist) != n:
        raise ValueError("incomplete census")
    if biggest and (
        len(peak) != 2
        or terms(*peak)[11] != N - biggest
        or not lo <= max(w & f.MASK for w in peak) < hi
    ):
        raise ValueError("incorrect extremum")
    return n, smallest, biggest, hist


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--full", action="store_true")
    p.add_argument("--mpfr", action="store_true")
    args = p.parse_args()
    if (
        real(GAP) != D
        or 2 * real(START) != D
        or not real(END - 1) < 16 + D < real(END)
        or 2 * (END - START) + 1 != 73015823
    ):
        raise ValueError("bad endpoints")
    for temp in (Fraction(4, 5), real(0x3F4CCCCD)):
        a, b = ideal(temp)
        print("T", temp, "integer bracket ×10^12", int(a * 10**12), int(b * 10**12) + 1)
    sample = points()
    retained = REPORT.read_text().splitlines()
    if len(retained) != 6 or sample != retained[:4]:
        raise ValueError("witness mismatch")
    print(*sample, sep="\n")
    if args.full:
        fresh = (
            subprocess.check_output([str(EXE), f"{START:x}", f"{END:x}"])
            .decode()
            .strip()
        )
        if fresh != retained[4]:
            raise ValueError(fresh)
    else:
        for start in (START, GAP - 2, END - 4):
            stats(
                subprocess.check_output(
                    [str(EXE), f"{start:x}", f"{start + 4:x}"]
                ).decode(),
                start,
                start + 4,
            )
    n, smallest, biggest, hist = stats(retained[4], START, END)
    expected = [n, smallest, biggest, *hist]
    mpfr = retained[5].split()
    if mpfr[:2] != ["MPFR", "4.2.2"] or list(map(int, mpfr[2:])) != expected:
        raise ValueError("MPFR reference and native partition disagree")
    if args.mpfr:
        fresh = subprocess.check_output([str(REF)]).decode().strip()
        print(fresh)
        if fresh.split()[0] != "MPFR" or list(map(int, fresh.split()[2:])) != expected:
            raise ValueError("different MPFR census")
    print(
        "retained",
        n,
        "top-only counts",
        *[sum(x for i, x in enumerate(hist) if i & bit) for bit in (4, 2, 1)],
    )


if __name__ == "__main__":
    main()
