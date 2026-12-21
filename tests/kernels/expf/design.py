"""Exact exponential synthesis and obstruction certificates. No LP solver at replay."""

import argparse
import collections
import functools
import math
import sys
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).parent
OUTPUT = Path("kernels/x86_64/expf_round.inc")
# N=2**k, degree achieved, negative exponent of the excluded error radius.
FRONTIER = ((10, 49), (8, 43), (7, 44), (6, 42), (6, 51), (5, 44))
INV = F(0x171547652B82FE, 2**52)
MODES = ("fused", "exact", "split")


def require(condition, description):
    if not condition:
        raise ValueError(description)


def value(u):
    require(0 <= u < 2**32, "word out of range")
    e, m = divmod(u & 0x7FFFFFFF, 2**23)
    require(0 < e < 255, "sites must be normal")
    return (-1 if u >> 31 else 1) * (2**23 + m) * F(2) ** (e - 150)


@functools.cache
def cell(u, v):
    """Prove RN32(exp(x)) from two strict inequalities using rational bounds."""
    x, y = value(u), value(v)
    z = abs(x) / 256
    require(0 < z <= F(1, 2) and y > 0, "outside witness domain")
    total = term = F(1)
    for i in range(1, 21):
        term *= z / i
        total += term
    # Remaining terms decrease by at least a factor of two.
    a, b = total**256, (total + 2 * term * z / 21) ** 256
    if x < 0:
        a, b = 1 / b, 1 / a
    require(
        value(v - 1) + y < 2 * a and 2 * b < y + value(v + 1),
        f"wrong exp({u:08x}) -> {v:08x}",
    )
    return x, y


def sites(path):
    lines = path.read_text().splitlines()
    require(
        lines[0] == "# log2(N) constraint input-word nearest-word edge-direction",
        "unexpected format",
    )
    result = collections.defaultdict(list)
    for line in lines[1:]:
        k, kind, u, v, h = line.split()
        k, u, v, h = int(k), int(u, 16), int(v, 16), int(h)
        require(
            0 <= k < len(FRONTIER)
            and (
                (kind in ("fit", "exclude") and abs(h) == 1)
                or (kind == "node" and h == 0)
            ),
            "unexpected constraint",
        )
        cell(u, v)
        result[k, kind].append((u, v, h))
    return result


def rn(x, p=53):
    """Round a dyadic once, ties to even. Only used within the normal range."""
    num, den = x.as_integer_ratio()
    require(den & (den - 1) == 0, "expected a dyadic")
    shift = max(0, abs(num).bit_length() - p)
    y = F(round(F(num, 1 << shift)) << shift, den)
    require(not y or F(2) ** -1022 <= abs(y) < 2**1024, "range")
    return y


def reduce(k, x, mode):
    z = x * INV * (1 << k)
    m = round(z)
    require(round(rn(z)) == m and abs(m) < 8192, "ambiguous reduction")
    if mode == "exact":
        r = z - m
    elif mode == "split":
        r = rn(z) - m
    else:
        require(mode == "fused", "reduction mode")
        r = rn(z - m)
    n, j = divmod(m, 1 << k)
    require(-200 <= n <= 200 and abs(r) <= F(501, 1000), "reduction range")
    return r, n, j


def constraints(k, rows, mode):
    for u, v, h in rows:
        x, y = cell(u, v)
        r, n, j = reduce(k, x, mode)
        edge = (y + value(v + h)) * F(2) ** (-1 - n)
        yield h, r, j, edge


def solve(matrix, rhs):
    """Small full-rank rational systems. Verify solutions against original rows."""
    n = len(matrix)
    require(n and all(len(row) == n for row in matrix), "wrong rank")
    a = [row + [b] for row, b in zip(matrix, rhs, strict=True)]
    for j in range(n):
        p = next((i for i in range(j, n) if a[i][j]), None)
        if p is None:
            raise ValueError("singular system")
        a[p], a[j] = a[j], a[p]
        a[j] = [x / a[j][j] for x in a[j]]
        for i in range(n):
            if i != j and a[i][j]:
                a[i] = [x - a[i][j] * y for x, y in zip(a[i], a[j], strict=True)]
    sol = [row[-1] for row in a]
    for row, b in zip(matrix, rhs, strict=True):
        require(sum(x * y for x, y in zip(row, sol, strict=True)) == b, "residual")
    return sol


def weights(matrix, count):
    # Normalize first, then clear denominators. The checker below only needs
    # signs and dot products, not a correct solution algorithm.
    w = solve(matrix + [[F(1)] * count], [F(0)] * len(matrix) + [F(1)])
    common = math.lcm(*(x.denominator for x in w))
    return [int(common * x) for x in w]


def obstruction(k, rows, mode):
    """Necessary inequalities linear in all coefficients and reciprocal scales."""
    d, p = FRONTIER[k]
    data = list(constraints(k, rows, mode))
    matrix = [[h * r**i for h, r, _, _ in data] for i in range(1, d)]
    for t in sorted({j for _, _, j, _ in data}):
        matrix.append([h * e if j == t else F(0) for h, _, j, e in data])
    w = weights(matrix, len(data))
    require(len(w) == len(data) and min(w) > 0, "nonpositive weight")
    # Check every table index independently, even those absent from these rows.
    for i in range(1, d):
        require(
            sum(a * h * r**i for a, (h, r, _, _) in zip(w, data, strict=True)) == 0,
            "polynomial moment",
        )
    for t in range(1 << k):
        require(
            sum(a * h * e for a, (h, _, j, e) in zip(w, data, strict=True) if j == t)
            == 0,
            "reciprocal scale moment",
        )
    gap = F(sum(a * h for a, (h, *_) in zip(w, data, strict=True)), sum(w))
    require(gap > F(1, 2**p), "insufficient margin")
    return gap


@functools.cache
def table(k, j):
    """Nearest binary64 to 2**(j/2**k), by integer roots and a midpoint test."""
    n = 1 << k
    u = a = 1 << (52 * n + j)
    for _ in range(k):
        a = math.isqrt(a)
    require(a**n <= u < (a + 1) ** n, "root")
    mid = (2 * a + 1) ** n
    if mid < (u << n) or (mid == (u << n) and a % 2):
        a += 1
    return F(a, 2**52)


def fit(k, rows):
    d = FRONTIER[k][0]
    data = list(constraints(k, rows, "fused"))
    matrix = [[h * r**i for i in range(1, d + 1)] + [F(1)] for h, r, _, _ in data]
    rhs = [h * (e / table(k, j) - 1) for h, _, j, e in data]
    *c, slack = solve(matrix, rhs)
    # Positive weights also prove optimal common slack on these selected sites.
    transpose = [list(row) for row in zip(*matrix, strict=True)]
    w = weights(transpose[:-1], len(data))
    require(min(w) > 0 and slack > 0, "fit support")
    require(
        sum(a * b for a, b in zip(w, rhs, strict=True)) == slack * sum(w), "fit duality"
    )
    # Convert to binary64 and check each exact midpoint, independently of libc.
    result = []
    for i, x in enumerate(c, 1):
        y = F(float(x))
        require(0 < y <= F(1, 1 << (k * i)) and y == rn(y), "coefficient")
        e = y.numerator.bit_length() - y.denominator.bit_length()
        require(
            F(2) ** e < y < F(2) ** (e + 1) and abs(x - y) < F(2) ** (e - 53),
            "coefficient rounding",
        )
        result.append(y)
    return result


def tree(c, r, zero, one, fma):
    """Pair adjacent coefficients, then Horner in r squared."""
    u = fma(r, r, zero)
    t = c + [zero]
    pairs = [fma(t[i + 1], r, t[i]) for i in range(0, len(c), 2)]
    y = pairs.pop()
    while pairs:
        y = fma(y, u, pairs.pop())
    return fma(y, r, one)


def horner(c, r, zero, one, fma):
    y = c[-1]
    for x in reversed(c[:-1]):
        y = fma(y, r, x)
    return fma(y, r, one)


def estrin(c, r, zero, one, fma):
    a = [one] + c
    while len(a) > 1:
        a = [
            fma(a[i + 1], r, a[i]) if i + 1 < len(a) else a[i]
            for i in range(0, len(a), 2)
        ]
        if len(a) > 1:
            r = fma(r, r, zero)
    return a[0]


def budget(sizes):
    """Majorize |pre-narrow result / scale - P(r)| assuming correct normal answers.

    For a subexpression, store (ideal magnitude, absolute evaluation error).
    Only finite intermediate results can lead to the required positive finite
    answers in these trees. Bound every multiply-add as if it could split.
    """

    def bound(a, b, c):
        x, e = a
        y, f = b
        z, g = c
        exact = x * y + z
        product = (x + e) * (y + f)
        upper = product + z + g
        if z + g:
            upper += product / 2**53 + F(1, 2**800)
        return exact, upper - exact + upper / 2**53 + F(1, 2**800)

    r = (F(501, 1000), F(0))
    zero, one = (F(0), F(0)), (F(1), F(0))
    c = [(z, F(0)) for z in sizes]
    # On a correct witness the final binary64 product rounds to a normal
    # number far from either end of the double range. Its relative bound
    # therefore applies unchanged after division by any exact positive scale.
    return max(
        bound(graph(c, r, zero, one, bound), one, zero)[1]
        for graph in (tree, horner, estrin)
    )


def envelope(k, rows, mode):
    """Eliminate a priori coefficient bounds using a second set of normal answers."""
    d = FRONTIER[k][0] - 1
    # The extra node is +0. P(0)=1 exactly in each tree, so S_0 must be
    # within 2^-24 of 1 (binary64 scale, nearest binary32 result 1).
    rhs = [F(1)]
    a = [[F(1)] + [F(0)] * d]
    for u, v, _ in rows:
        x, y = cell(u, v)
        r, n, j = reduce(k, x, mode)
        require(n == j == 0 and F(1, 2) < y < 2, "interpolation node")
        a.append([(2 * r) ** i for i in range(d + 1)])
        rhs.append(y)
    est = solve(a, rhs)
    columns = [solve(a, [F(i == j) for j in range(d + 1)]) for i in range(d + 1)]
    norms = [sum(map(abs, row)) for row in zip(*columns, strict=True)]
    # Let B=max_i |c_i|/2^i >= 1. All error bounds scale at most
    # linearly with B since variable subtrees never multiply each other
    # when both contain coefficients. The node slack includes the rounding
    # cell radius and uncertainty in S_0.
    coarse = budget([F(1 << i) for i in range(1, d + 1)])
    slack = F(1, 2**22)
    require(F(3, 2**24 - 1) < slack, "node slack")
    base = max(abs(x) + t * slack for x, t in zip(est, norms, strict=True))
    slope = max(norms) * coarse
    require(slope < 1, "interpolation cannot bound coefficients")
    # B <= base + slope*B. Feed the result back into each row separately.
    b = base / (1 - slope)
    error = slack + coarse * b
    sizes = [(abs(est[i]) + norms[i] * error) * (1 << i) for i in range(1, d + 1)]
    return budget(sizes)


def evaluate(k, c, u):
    r, n, j = reduce(k, value(u), "fused")
    y = tree(c, r, F(0), F(1), lambda a, b, c: rn(a * b + c))
    return rn(rn(y * table(k, j) * F(2) ** n), 24)


def render(groups):
    # Encoded table words subtract j steps of size 2^(52-k) so that one
    # shift and one integer add apply both the index bias and the exponent.
    out = ["// Generated by tests/kernels/expf/design.py --emit"]
    for k, (d, p) in enumerate(FRONTIER):
        gaps = [obstruction(k, groups[k, "exclude"], mode) for mode in MODES]
        limit = max(envelope(k, groups[k, "node"], mode) for mode in MODES)
        require(limit < min(gaps), "error budget")
        coeffs = fit(k, groups[k, "fit"])
        for rows in groups.values():
            for u, v, _ in rows:
                require(
                    evaluate(k, coeffs, u) == value(v),
                    f"rounded fit k={k} failed at {u:08x}",
                )
        n = 1 << k
        out.append(f"static const double as_if_expf_c{n}[{d}] = {{")
        out.extend(f"    {float(x).hex()}," for x in coeffs)
        out.append("};")
        if k:
            out.append(
                f"static const double as_if_expf_t{n}[{n}] "
                "__attribute__((aligned(64))) = {"
            )
            for j in range(n):
                a = table(k, j) * 2**52
                require(a.denominator == 1, "inexact table")
                adj = a - (j << (52 - k))
                require(2**51 <= adj < 2**53, "biased table")
                # All adjusted words have exponent 1022 or 1023.
                x = adj / 2**52 if adj >= 2**52 else (adj + 2**52) / 2**53
                require(F(float(x)) == x, "inexact biased scale")
                out.append(f"    {float(x).hex()},")
            out.append("};")
        print(
            f"N={n:2d} degree={d:2d} "
            f"tree bound {float(limit):.6g} < min gap {float(min(gaps)):.6g}",
            file=sys.stderr,
        )
    return ("\n".join(out) + "\n").encode()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--emit", action="store_true", help="write generated C to stdout")
    args = p.parse_args()
    data = render(sites(HERE / "sites.txt"))
    if args.emit:
        sys.stdout.buffer.write(data)
    else:
        require(OUTPUT.read_bytes() == data, "stale exponential data")


if __name__ == "__main__":
    main()
