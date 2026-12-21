"""Exact finite checks for the direct binary32 inverse-root refinements.

Coordinates are scaled by P=2^25. A midpoint is the odd integer 2j+1.
The accompanying Lean proofs bound a separating midpoint and the first
iterate. This file checks all the remaining inputs using integers only.
See docs/direct-root.md for the distinction between assumptions and checks.
"""

from midpoint_strips import M, S, generate, verify

P = 2 * M
ONE = P**3
K = 2 * ONE
FIRST_BAD = 6656350344026340112  # X*G^2 - P^3 for the limiting positive error


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def rn(i, *, up=False):
    """24 significant bits. Floor division handles negative ties too."""
    bits = abs(i).bit_length() - 24
    if bits <= 0:
        return i
    step = 1 << bits
    q, r = divmod(i, step)
    inc = r != 0 if up else 2 * r > step or (2 * r == step and q % 2 == 1)
    return (q + inc) * step


def exact(value, scale):
    q, r = divmod(value, scale)
    require(r == 0, (value, scale))
    return q


def coord(bits):
    """Positive normal binary32 word with unbiased exponent at least -2."""
    sig = M // 2 + (bits % (M // 2))
    return sig << ((bits >> 23) - 125)


def first(x, g, coeff):
    """λ = coeff/2^23. No shifts when coeff is zero."""
    a = rn(g * g - 8 * coeff)
    d = rn(ONE - ((3 << 51) if coeff else 0) - x * a)
    return exact(rn(g * (K + d)), K)


def finish(x, y, *, quadratic=False):
    s = rn(y * y)
    e = y * y - s
    require(rn(e) == e, ("inexact residual", x, y))
    t = rn(ONE - x * s)
    r = rn(t - x * e)
    if quadratic:
        u = rn(r * (K + r), up=True)
        return exact(rn(y * (K * K + u)), K * K)
    return exact(rn(y * (K + r)), K)


def cubic_first(x, g):
    s = rn(x * g)
    r = rn(ONE - s * g)
    p = rn(4 * ONE + 3 * r)
    q = rn(g * r)
    return exact(rn(g * (8 * ONE**2) + p * q), 8 * ONE**2)


def cubic_finish(x, y, c):
    """c is the final bias in units of 2^-71."""
    s = rn(x * y)
    e = x * y - s
    require(rn(e) == e, ("inexact low product", x, y))
    r = rn(rn(ONE - s * y) - e * y)
    u = rn(r + c * (K >> 71))
    return exact(rn(y * (K + u)), K)


def near(x, g, b):
    """|(g/P)*sqrt(x/P) - 1| <= b/M by squaring."""
    return (M - b) ** 2 * 4 * P <= x * g * g <= (M + b) ** 2 * 4 * P


def inside(gap):
    """Compare |sqrt(1+gap/P³)-1| strictly to sqrt(1+FIRST_BAD/P³)-1.

    For gap=-s<0 this means sqrt(1-s/P³)+sqrt(1+FIRST_BAD/P³)>2.
    Both sides of each squaring are nonnegative on the checked domain.
    """
    if gap >= 0:
        return gap < FIRST_BAD
    return (FIRST_BAD - gap) ** 2 < 8 * ONE * (FIRST_BAD + gap)


def encodings(x, q, b):
    # RN(T)=q/P with T=1/sqrt(x/P) <= 1. Hence |g-q| <= 2*b+1.
    for g in range(q - 2 * b - 1, q + 2 * b + 2):
        if rn(g) == g and near(x, g, b):
            yield g


def bracket(x, j):
    mid = 2 * j + 1
    diff = x * mid**2 - ONE
    require(0 < abs(diff) < 600 * M, (x, j, diff))
    q = 2 * (j + (diff < 0))
    # Both adjacent comparisons (with an even narrower grid below 1/2).
    require(x * (q - 1) ** 2 < ONE < x * (q + 1) ** 2 and M < q < P, (x, q))
    return q


def shifted(cases, *, optimal):
    """Binary32 λ in [1,1.25]. Endpoint checks cover every intermediate λ.

    The first update is nondecreasing in λ for fixed positive x,g. The
    last step need not be monotone. Verify that its acceptable y values
    make one interval on the allowed FP32 grid before using endpoints.
    """
    low, high, b = (0x927A52, 0x92E9A2, 1478) if optimal else (0x8290D3, 0x92E9A2, 1024)
    count = 0
    for x, _, q in cases:
        states = list(encodings(x, q, 5))
        good = [y for y in states if finish(x, y) == q]
        require(
            good and good == [y for y in states if good[0] <= y <= good[-1]],
            ("hole", x, good),
        )
        for g in encodings(x, q, b):
            if optimal and not inside(x * g * g - ONE):
                continue
            yl = first(x, g, low)
            yh = first(x, g, high)
            require(good[0] <= yl <= yh <= good[-1], (x, g, yl, yh, good))
            count += 1

    def refute(xbits, gbits, coeff, below, *, edge=False):
        x, g = coord(xbits), coord(gbits)
        q = next(z for a, _, z in cases if a == x)
        gap = x * g * g - ONE
        require(
            near(x, g, b)
            and (not optimal or (gap == FIRST_BAD if edge else inside(gap))),
            (x, g, gap),
        )
        y = first(x, g, coeff)
        good = [k for k in encodings(x, q, 5) if finish(x, k) == q]
        require(
            near(x, y, 5)
            and finish(x, y) != q
            and (y < min(good) if below else max(good) < y),
            (x, g, y, coeff),
        )

    refute(0x3FBA2A39, 0x3F544166 if optimal else 0x3F5442DA, low - 1, True)
    refute(0x4009F038, 0x3F2E6092, high + 1, False)
    if optimal:
        # For every coeff <= high, this same g produces too small a y.
        refute(0x3FBA2A39, 0x3F544AD5, high, True, edge=True)
        require(
            (M + 1477) ** 2 * 4 * P < ONE + FIRST_BAD < (M + 1478) ** 2 * 4 * P,
            "radius",
        )
    require(count == (111497 if optimal else 77245), ("shifted coverage", count))
    domain = "max-open" if optimal else "2^-14"
    print(f"shifted radius={domain} pairs={count} coeff={low:06x}..{high:06x}")


def cubic(cases):
    # A separating midpoint implies y is one neighbor. The end result is
    # nondecreasing in c, including ties. Test the two inner endpoints.
    low, high = 1 << 23, 3 << 22
    for x, j, q in cases:
        for y in (2 * j, 2 * j + 2):
            require(
                cubic_finish(x, y, low + 1) == q == cubic_finish(x, y, high - 1),
                (x, y, q),
            )
    for xb, gb, yb, c in (
        (0x407FFFFE, 0x3F000002, 0x3F000000, low),
        (0x403A18E3, 0x3F16209E, 0x3F16209E, high),
    ):
        x, g = coord(xb), coord(gb)
        y = cubic_first(x, g)
        q = next(z for a, _, z in cases if a == x)
        z = cubic_finish(x, y, c)
        require(
            near(x, g, 6144) and y == coord(yb) and (z < q if c == low else z > q),
            (x, g, y, z, q),
        )
    print(f"cubic neighbors={2 * len(cases)} coeff={low + 1:06x}..{high - 1:06x}")


def directed(cases):
    pairs = 0
    wrong = []
    for x, _, q in cases:
        for g in encodings(x, q, 5043):
            y = first(x, g, 0)
            require(near(x, y, 4), (x, g, y))
            z = finish(x, y, quadratic=True)
            pairs += 1
            if z != q:
                wrong.append((x, g, y, z, q))
                require(not near(x, g, 5042), (x, g))
    require(wrong == [(62179520, 24641696, 24649100, 24649104, 24649106)], wrong[:3])
    require(pairs == 380427, ("directed coverage", pairs))
    print(f"directed pairs={pairs} wrong={len(wrong)} b=5043")


def corruptions(words):
    # A false spacing of four would accept p=q=1 over one singleton.
    # Reject every replacement of a necessary singleton by that strip.
    rows = [i for i, w in enumerate(words) if not w]
    require(len(rows) == 107, "incomplete singleton set")
    for i in rows:
        words[i] = 0x00401000
        try:
            verify(words, 600)
        except ValueError as error:
            require(str(error).startswith(f"bad strip at row {i},"), error)
        else:
            raise ValueError(f"accepted false empty strip {i}")
        words[i] = 0
    first_strip = next(i for i, w in enumerate(words) if w)
    for broken in (
        words[:-1],
        words + words[-1:],
        words[:first_strip] + [0] + words[first_strip + 1 :],
        [-1],
        [4096],
        [1 << 32],
    ):
        try:
            if broken == words:
                raise RuntimeError("mutation did not change the certificate")
            verify(broken, 600)
        except ValueError:
            continue
        raise ValueError("accepted corrupt cover")
    print("rejected 107 false empty strips and 6 malformed covers")


def main():
    words = list(generate(600))
    wide = verify(words, 600)
    require((12143477, 32023850) in wide, "lost spacing witness")
    corruptions(words)
    narrow = [p for p in wide if abs(p[1] * (2 * p[0] + 1) ** 2 - S) < 300 * M]
    require(
        narrow == verify(generate(300), 300) and (len(wide), len(narrow)) == (107, 51),
        "coverage",
    )
    cases = [(2 * t, j, bracket(2 * t, j)) for j, t in narrow]
    require(len({x for x, _, _ in cases}) == 51, "duplicate inputs")
    cubic(cases)
    shifted(cases, optimal=False)
    shifted(cases, optimal=True)
    directed(cases)


if __name__ == "__main__":
    main()
