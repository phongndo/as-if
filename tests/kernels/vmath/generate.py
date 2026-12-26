"""Fit the tables of kernels/x86_64/vmath_avx512.inc and vmath_avx2.inc.

    make vmath-generate          # compare with the tracked tables
    make vmath-generate WRITE=1  # replace them

Needs Python 3.13 or later, numpy and mpmath. targets.mk takes the packages from
the pinned nixpkgs. The tables do not depend on trust in this program: `make vmath`
and `make vmath-all` check the kernels without it.

Method, after RLIBM. For an input x whose exact result f(x) lies close to a
rounding boundary b, the kernel is right if its value before the final rounding
is on the same side of b as f(x). With the kernel's own rounded intermediate
values that is one linear condition on the coefficients. lists.py finds such inputs.
A linear program makes the smallest margin as large as possible. The few words
that rounding inside the polynomial still decides wrongly are repaired by tune.c.
"""

import argparse
import math
import struct
import subprocess
import sys
from functools import partial
from math import floor, ldexp
from pathlib import Path

import numpy as np
from mpmath import (
    atanh,
    cos,
    erf,
    erfc,
    exp,
    fabs,
    log1p,
    lu_solve,
    matrix,
    mp,
    mpf,
    pi,
    polyval,
    sqrt,
    tanh,
)

if not hasattr(math, "fma"):
    raise SystemExit("fitting these tables requires math.fma (Python 3.13 or later)")
fma = math.fma
mp.prec = 160
HERE = Path("tests/kernels/vmath")
KERNELS = Path("kernels/x86_64")
BUILD = Path("build/vmath")
INV_LN2 = float.fromhex("0x1.71547652b82fep0")
HALF = mpf(1) / 2

# Shapes, shared with the headers through the .inc files.
ERF_SLOPE, ERF_BEND = 5.75, 0.46
ERF_SLOPE8 = 1.02
GELU_A, GELU_B = 3.0, 2.90625
GELU_A8, GELU_B8, GELU_C8 = 5.0, 26.7, 1.8475
GELU_TIE = 2.0**-172


def number(word):
    return struct.unpack("<f", struct.pack("<I", word))[0]


def bits(x):
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def words(name):
    data = np.fromfile(BUILD / f"{name}.pairs", dtype="<u4").reshape(-1, 2)
    return [(number(int(a)), int(b)) for a, b in data]


def interpolate(f, a, b, n):
    """The n coefficients of the interpolant of f at Chebyshev points of [a, b]."""
    a, b = mpf(a), mpf(b)
    x = [(a + b) / 2 + (b - a) / 2 * cos(pi * (2 * k + 1) / (2 * n)) for k in range(n)]
    c = lu_solve(
        matrix([[t**k for k in range(n)] for t in x]), matrix([f(t) for t in x])
    )
    return [c[k] for k in range(n)]


def boundary(exact, word):
    """The rounding boundary next to the result `word` that is nearest to `exact`."""
    size = word & 0x7FFFFFFF
    y = mpf(number(size))
    up = (y + mpf(number(size + 1))) / 2
    down = (y + mpf(number(size - 1))) / 2 if size else -(mpf(2) ** -150)
    near = down if fabs(exact) - down < up - fabs(exact) else up
    return -near if word >> 31 else near


def maximize(A, b):
    """Largest s with A x + s <= b, by exchange of active rows."""
    rows, n = A.shape
    box = np.zeros((2 * n, n + 1))
    box[np.arange(2 * n), np.repeat(np.arange(n), 2)] = np.tile([1.0, -1.0], n)
    box[:, n] = 1
    G = np.vstack([box, np.hstack([A, np.ones((rows, 1))])])
    h = np.concatenate([np.full(2 * n, 1e7), b])
    active, unit = [0, 1, *range(2, 2 * n, 2)], np.eye(n + 1)[n]
    for _ in range(4000):
        M = G[active]
        z = np.linalg.solve(M, h[active])
        excess = G @ z - h
        worst = int(np.argmax(excess))
        if excess[worst] < 1e-7 * (1 + abs(z[n])):
            return z[:n], z[n], [i - 2 * n for i in active if i >= 2 * n]
        weight = np.linalg.solve(M.T, unit)
        d = np.linalg.solve(M.T, G[worst])
        out = min(
            (max(weight[i], 0) / d[i], -d[i], i) for i in range(n + 1) if d[i] > 1e-11
        )
        active[out[2]] = worst
    raise ValueError("the exchange did not finish")


class Fit:
    """One polynomial p on |r| <= radius. Margins in units of 2^-53 of the result."""

    GOAL, LEAVE = 2.5, 25

    def __init__(self, start, radius):
        self.c, self.radius, self.rows, self.b = start, mpf(radius), [], []
        self.unit = fabs(start[0]) * mpf(2) ** -53

    def add(self, r, exact, word, needed):
        """needed(y) is the value of p(r) that makes the kernel return y."""
        edge = boundary(exact, word)
        want, limit = needed(exact), needed(edge)
        unit = fabs((want - limit) * fabs(exact) * mpf(2) ** -53 / (exact - edge))
        side = 1 if want > limit else -1
        q, scale = mpf(r) / self.radius, -side * self.unit / unit
        self.rows.append([float(scale * q**k) for k in range(len(self.c))])
        self.b.append(float(side * (polyval(self.c[::-1], mpf(r)) - limit) / unit))

    def solve(self, label):
        A, b, left = np.array(self.rows), np.array(self.b), 0
        x, margin, active = maximize(A, b)
        while margin < self.GOAL and left < self.LEAVE:
            # Leave out the word that costs most. tune.c has to win it back.
            tries = []
            for i in active:
                keep = np.arange(len(b)) != i
                tries.append((maximize(A[keep], b[keep]), keep))
            best, keep = max(tries, key=lambda t: t[0][1])
            if best[1] <= margin:
                break
            (x, margin, active), A, b, left = best, A[keep], b[keep], left + 1
        print(f"  {label}: {len(self.b)} words, {left} left out, margin {margin:.1f}")
        return [
            float(c + self.unit * mpf(float(v)) / self.radius**k)
            for k, (c, v) in enumerate(zip(self.c, x))
        ]


def horner(r, c):
    p = c[-1]
    for k in reversed(c[:-1]):
        p = fma(p, r, k)
    return p


SCALE = [float(mpf(2) ** (mpf(j) / 8)) for j in range(8)]


def power(r):
    return mpf(2) ** r


class Avx512:
    """Reductions of vmath_avx512.h."""

    exp_poly = tuple(float(c) for c in interpolate(power, 0, mpf(1) / 8, 7))

    @staticmethod
    def near(x, c):
        y = x * c
        k = round(y * 8)
        return y - k / 8, k

    @classmethod
    def exp2(cls, x, c):
        y = x * c
        k = floor(y * 8)
        return ldexp(SCALE[k & 7] * horner(y - k / 8, cls.exp_poly), k >> 3)


class Avx2:
    """Reductions of vmath_avx2.h."""

    exp_poly = tuple(float(c) for c in interpolate(power, -mpf(1) / 16, mpf(1) / 16, 7))

    @staticmethod
    def near(x, c):
        bias = 1.5 * 2.0**49
        n = fma(x, c, bias) - bias
        return fma(x, c, -n), int(8 * n)

    @classmethod
    def exp2(cls, x, c):
        r, k = cls.near(x, c)
        return ldexp(SCALE[k & 7] * horner(r, cls.exp_poly), k >> 3)


def fit_tanh(isa):
    f = Fit(
        interpolate(lambda r: (power(r) - 1) / r, -mpf(1) / 16, mpf(1) / 16, 6),
        mpf(1) / 16,
    )
    for x, word in words("tanhf"):
        if x < 0:  # the kernel works on |x|
            continue
        r, k = isa.near(x, 2 * INV_LN2)
        s = mpf(ldexp(SCALE[k & 7], k >> 3))
        if r:
            f.add(
                r,
                tanh(mpf(x)),
                word,
                lambda y, r=r, s=s: ((1 + y) / (1 - y) / s - 1) / mpf(r),
            )
    return f.solve("tanh")


def fit_softplus(isa):
    f = Fit(
        interpolate(
            lambda t: 2 * atanh(sqrt(t)) / sqrt(t), mpf(2) ** -60, mpf(1) / 9, 9
        ),
        mpf(1) / 9,
    )
    for x, word in words("softplusf"):
        e = isa.exp2(-abs(x), INV_LN2)
        s, top = e / (e + 2), mpf(max(x, 0))
        exact = top + log1p(exp(-abs(mpf(x))))
        f.add(s * s, exact, word, lambda y, s=s, top=top: (y - top) / mpf(s))
    return f.solve("softplus")


def cells(label, starts, points):
    """One polynomial for each cell. points: cell, r, exact, word, needed."""
    fits = [s and Fit(*s) for s in starts]
    for cell, *point in points:
        fits[cell].add(*point)
    return [f and f.solve(f"{label} cell {i}") for i, f in enumerate(fits)]


def positive(name):
    return [(x, word) for x, word in words(name) if x > 0]


def erf_avx512():
    a, b = mpf(ERF_SLOPE), mpf(ERF_BEND)

    def curve(i, r):  # erf as a function of y = a (slope - bend a)
        if i == 0:
            return erf(2 * r / (a + sqrt(a * a - 4 * b * r))) / r
        return erf(2 * (i + r) / (a + sqrt(a * a - 4 * b * (i + r))))

    def points():
        for x, word in positive("erff"):
            y = x * fma(x, -ERF_BEND, ERF_SLOPE)
            k = round(y)
            r = y - k
            # The first cell is r p(r), all others p(r).
            yield (
                k,
                r,
                erf(mpf(x)),
                word,
                (lambda v, r=r: v / mpf(r)) if k == 0 else (lambda v: v),
            )

    end = mpf(3.92) * (a - b * mpf(3.92)) - 15
    ranges = [(mpf(2) ** -60, HALF)] + [(-HALF, HALF)] * 14 + [(-HALF, end)]
    starts = [
        (interpolate(partial(curve, i), lo, hi, 9 if i else 8), HALF)
        for i, (lo, hi) in enumerate(ranges)
    ]
    first, *rest = cells("erf", starts, points())
    return [[0.0, *first], *rest]


def erf_avx2():
    def curve(i, r):
        x = (i + r + HALF) / mpf(ERF_SLOPE8)
        return erf(x) / x

    def points():
        for x, word in positive("erff"):
            y = fma(x, ERF_SLOPE8, -0.5)
            k = round(y)
            yield k, y - k, erf(mpf(x)), word, lambda v, x=x: v / mpf(x)

    starts = [(interpolate(partial(curve, i), -HALF, HALF, 15), HALF) for i in range(4)]
    return cells("erf", starts, points())


def gelu_value(x):
    return mpf(x) * erfc(-mpf(x) / sqrt(mpf(2))) / 2


def gelu_ratio(u):
    return exp(u * u / 2) * erfc(u / sqrt(mpf(2))) / 2


def gelu_points(isa, place):
    for x, word in words("geluf"):
        u = abs(x)
        factor = fma(u, isa.exp2(u * u, -0.5 * INV_LN2), -GELU_TIE)
        top = mpf(max(x, 0))
        yield (
            *place(u),
            gelu_value(x),
            word,
            lambda y, f=factor, top=top: (top - y) / mpf(f),
        )


def gelu_avx512():
    def place(u):  # cells ((k - 1) / 16, k / 16], and cell 0 is k = 16
        t = GELU_B / (u + GELU_A)
        k = -floor(-16 * t)
        return k & 15, t - k / 16

    def curve(i, r):
        return gelu_ratio(mpf(GELU_B) / (mpf(i or 16) / 16 + r) - mpf(GELU_A))

    w, last = mpf(1) / 16, mpf(GELU_B) / (mpf(GELU_A) + 16)
    starts = []
    for i in range(16):
        end = (i or 16) * w
        used = end > last
        lo = max(-w, last - end)
        hi = mpf(GELU_B) / mpf(GELU_A) - 1 if i == 0 else mpf(0)
        starts.append((interpolate(partial(curve, i), lo, hi, 8), w) if used else None)
    found = cells("gelu", starts, gelu_points(Avx512, place))
    return [c or [0.0] * 8 for c in found]


def gelu_avx2():
    def place(u):
        t = GELU_B8 / (u + GELU_A8) - GELU_C8
        k = round(t)
        return k, t - k

    def curve(i, r):
        return gelu_ratio(mpf(GELU_B8) / (i + r + mpf(GELU_C8)) - mpf(GELU_A8))

    first = mpf(GELU_B8) / (mpf("14.7") + mpf(GELU_A8)) - mpf(GELU_C8)
    last = mpf(GELU_B8) / mpf(GELU_A8) - mpf(GELU_C8) - 3
    ranges = ((max(-HALF, first), HALF), (-HALF, HALF), (-HALF, HALF), (-HALF, last))
    starts = [
        (interpolate(partial(curve, i), lo, hi, 12), HALF)
        for i, (lo, hi) in enumerate(ranges)
    ]
    return cells("gelu", starts, gelu_points(Avx2, place))


def cbrt_start(n, terms, shifts):
    """A polynomial for m^(-1/3) in each of n cells of [1, 2), and 2^(-s/3)."""
    third = mpf(1) / 3
    rows = [
        interpolate(lambda m: m**-third, 1 + mpf(j) / n, 1 + mpf(j + 1) / n, terms)
        for j in range(n)
    ]
    return rows, [mpf(2) ** (-third * s) for s in shifts]


def single(x):
    return number(struct.unpack("<I", struct.pack("<f", float(x)))[0]).hex() + "f"


def braces(items):
    return "{" + ", ".join(items) + "}"


def table(kind, name, rows):
    shape = f"[{len(rows)}]"
    if isinstance(rows[0], str):
        body = ",\n    ".join(rows)
    else:
        shape += f"[{len(rows[0])}]"
        body = ",\n    ".join(braces(r) for r in rows)
    return f"static const {kind} {name}{shape} __attribute__((aligned(64))) = {{\n    {body}}};\n"


def split(patterns):
    """The low halves, then the high halves, of 64-bit words."""
    return [f"0x{p & 0xFFFFFFFF:08x}" for p in patterns] + [
        f"0x{p >> 32:08x}" for p in patterns
    ]


def transpose(rows):
    return [list(c) for c in zip(*rows)]


def constants(**values):
    return "".join(f"#define VM_{k} {float(v).hex()}\n" for k, v in values.items())


HEAD = """// Generated by tests/kernels/vmath/generate.py. Do not edit.
// clang-format off
"""


def text_avx512(t):
    hexes = partial(map, float.hex)
    out = HEAD + constants(
        ERF_SLOPE=ERF_SLOPE,
        ERF_BEND=ERF_BEND,
        GELU_A=GELU_A,
        GELU_B=GELU_B,
        GELU_TIE=GELU_TIE,
    )
    for name in ("exp_scale", "exp_poly", "tanh_scale", "tanh_poly", "softplus_poly"):
        out += table("double", f"vm16_{name}", list(hexes(t[name])))
    for name in ("erf_poly", "gelu_poly"):
        rows = [list(hexes(r)) for r in transpose(t[name])]
        out += table("double", f"vm16_{name}", rows)
    shifts = [0, 0, 1, 2] * 4
    poly, scale = cbrt_start(16, 3, shifts)
    out += table(
        "float", "vm16_cbrt_poly", [list(map(single, r)) for r in transpose(poly)]
    )
    out += table("float", "vm16_cbrt_scale", list(map(single, scale)))
    out += table("float", "vm16_cbrt_power", [single(2**s) for s in shifts])
    return out + "// clang-format on\n"


def text_avx2(t):
    hexes = partial(map, float.hex)
    out = HEAD + constants(
        ERF_SLOPE=ERF_SLOPE8,
        GELU_A=GELU_A8,
        GELU_B=GELU_B8,
        GELU_C=GELU_C8,
        GELU_TIE=GELU_TIE,
    )
    for name in ("exp_scale", "tanh_scale"):
        # vm8_scale adds the index to the exponent field
        both = split([bits(x) - (j << 49) for j, x in enumerate(t[name])])
        out += table("uint32_t", f"vm8_{name}", [both[:8], both[8:]])
    for name in ("exp_poly", "tanh_poly", "softplus_poly"):
        out += table("double", f"vm8_{name}", list(hexes(t[name])))
    for name in ("erf_poly", "gelu_poly"):
        rows = [split(map_bits(r)) for r in transpose(t[name])]
        out += table("uint32_t", f"vm8_{name}", rows)
    poly, scale = cbrt_start(8, 4, [j % 4 % 3 for j in range(8)])
    out += table(
        "float", "vm8_cbrt_poly", [list(map(single, r)) for r in transpose(poly)]
    )
    out += table("float", "vm8_cbrt_scale", list(map(single, scale)))
    return out + "// clang-format on\n"


def map_bits(row):
    return [bits(x) for x in row]


def tune(text, name, function, tables, names):
    """Compile tune.c against the fitted tables and take its result."""
    tree = BUILD / "tune"
    for part in (HERE, KERNELS):
        (tree / part).mkdir(parents=True, exist_ok=True)
    for path in (HERE / "tune.c", HERE / "kernels.h", KERNELS / f"vmath_{name}.h"):
        (tree / path).write_bytes(path.read_bytes())
    (tree / KERNELS / f"vmath_{name}.inc").write_text(text(tables))
    level = {"avx512": "x86-64-v4", "avx2": "x86-64-v3"}[name]
    subprocess.run(
        ["clang", "-O2", "-ffp-contract=off", f"-march={level}", "-Wno-unused",
         tree / HERE / "tune.c", "-o", tree / "tune"], check=True,
    )  # fmt: skip
    run = subprocess.run(
        [tree / "tune", function, BUILD / f"{function}.pairs", "2000000", *names],
        stdout=subprocess.PIPE, text=True, check=False,
    )  # fmt: skip
    if run.returncode:
        raise ValueError(f"{function} {name}: listed words are still wrong")
    found = iter(int(line, 16) for line in run.stdout.split())
    for n in names:
        fold = name == "avx2" and n.endswith("_scale")
        tables[n] = [
            struct.unpack(
                "<d", struct.pack("<Q", next(found) + (j << 49 if fold else 0))
            )[0]
            for j in range(len(tables[n]))
        ]


def fit(name):
    isa, erf_fit, gelu_fit, text = {
        "avx512": (Avx512, erf_avx512, gelu_avx512, text_avx512),
        "avx2": (Avx2, erf_avx2, gelu_avx2, text_avx2),
    }[name]
    print(name)
    tables = {
        "exp_scale": SCALE,
        "exp_poly": isa.exp_poly,
        "tanh_scale": SCALE,
        "tanh_poly": fit_tanh(isa),
        "softplus_poly": fit_softplus(isa),
        "erf_poly": erf_fit(),
        "gelu_poly": gelu_fit(),
    }
    sys.stdout.flush()
    tune(text, name, "tanhf", tables, ["tanh_poly", "tanh_scale"])
    tune(text, name, "softplusf", tables, ["softplus_poly"])
    return text(tables)


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument(
        "--write", action="store_true", help="replace the tracked tables"
    )
    a = parser.parse_args()
    stale = []
    for name in ("avx512", "avx2"):
        new, path = fit(name), KERNELS / f"vmath_{name}.inc"
        if a.write:
            path.write_text(new)
        elif new != path.read_text():
            (BUILD / path.name).write_text(new)
            stale.append(path.name)
    if stale:
        raise SystemExit(f"different from the tracked tables, see {BUILD}: {stale}")
    print("tables written" if a.write else "the tracked tables are reproduced")


if __name__ == "__main__":
    main()
