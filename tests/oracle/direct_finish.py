"""Falsify or delimit cheap corrections to a compensated product residual.

The interval search is over binary32 coefficients in [1/4, 1/2] and
the finite near-midpoint set only. A separate error bound is essential
to extend any surviving choice to inputs outside the set.
"""

from itertools import product

from direct_seeds import ONE, M, P, encodings, exact, generate, require, rn, verify


def rounded(z, mode):
    if mode == "RN":
        return rn(z)
    if mode == "RP" or (mode == "RZ" and z < 0):
        return rn(z, up=True)
    require(mode in ("RM", "RZ"), mode)
    return -rn(-z, up=True)


def residual(x, g, modes=("RN",) * 3):
    s = rounded(x * g, modes[0])
    e = x * g - s
    require(e == rn(e), ("inexact low part", x, g, modes))
    t = rounded(ONE - s * g, modes[1])
    r = rounded(t - e * g, modes[2])
    return t, r


def hard_pairs():
    result = []
    for j, t in verify(generate(600), 600):
        x = 2 * t
        q = 2 * (j + (x * (2 * j + 1) ** 2 < ONE))
        require(
            M < q < P and x * (q - 1) ** 2 < ONE < x * (q + 1) ** 2,
            ("wrong reference", x, q),
        )
        for g in encodings(x, q, 3):
            if (P - 5) ** 2 * P <= x * g * g <= (P + 5) ** 2 * P:
                result.append((x, g, q, *residual(x, g)))
    require(len(result) == len(set(result)) == 371, "seed coverage")
    return result


def finish(family, c, g, t, r):
    """c encodes c/P. The factor uses the earlier t or the corrected r."""
    v = rn(ONE * M + c * (r if family == "serial" else t))
    if family == "up":
        step = g * rn(v * r, up=True)
    else:
        step = v * rn(g * r)
    scale = ONE * ONE * P
    return exact(rn(g * scale + step), scale)


def restrict(family, lower, upper, g, q, t, r):
    sign = -1 if family != "serial" and t * r < 0 else 1

    def side(c):
        return sign * (finish(family, c, g, t, r) - q)

    def first(threshold):
        a, b = lower - 1, upper + 1
        while a + 1 < b:
            m = (a + b) // 2
            if side(m) >= threshold:
                b = m
            else:
                a = m
        return b

    return first(0), first(1) - 1


def interval(pairs, family, expected):
    # For fixed (x,g), rounding is monotonic. As c increases the
    # direction of the result depends on the signs of r and t.
    lower, upper = P // 4, P // 2
    for x, g, q, t, r in pairs:
        lower, upper = restrict(family, lower, upper, g, q, t, r)
        require(lower <= upper, (family, x, g, lower, upper))
    require((lower, upper) == expected, (family, lower, upper))
    # Repeat the extremal tests outside the binary search. Deliberately
    # break the factor by one step in both directions.
    for c, delta in ((lower, 0), (upper, 0), (lower - 1, -2), (upper + 1, 2)):
        bad = [
            z - q for _, g, q, t, r in pairs if (z := finish(family, c, g, t, r)) != q
        ]
        require(bad == ([delta] if delta else []), (family, c, bad[:3]))
    print(f"{family} pairs={len(pairs)} coefficient={lower:06x}..{upper:06x}")


MODES = ("RN", "RP", "RM", "RZ")


def affine(pairs):
    # A common affine expression, or any concave function of r, must
    # lie on or above the chord through A,C at the interior argument B.
    # Rounding a candidate value before the final FMA shifts each cut.
    points = [
        (48802020, 27823130, 27823128),
        (97568536, 19677500, 19677500),
        (48802020, 27823124, 27823128),
    ]
    args = []
    for x, g, q in points:
        require((x, g, q, *residual(x, g)) in pairs, (x, g, q))
        require(
            (1000 * M - 1809) ** 2 * 4 * P
            <= 10**6 * x * g * g
            <= (1000 * M + 1809) ** 2 * 4 * P,
            "witness outside radius",
        )
        args.append(
            {exact(residual(x, g, m)[1], ONE >> 48) for m in product(MODES, repeat=3)}
        )

    # Cuts are in units of 2^-49, residuals in 2^-48. Use units 2^-298
    # for the exact argument to round_mode, sufficient for binary32 FMA.
    cuts = [
        (-60699494, 28608815, 60699506),
        (-60699496, 28608814, 60699504),
        (-60699492, 28608816, 60699508),
        (-60699496, 28608816, 60699508),
    ]
    scale = 1 << 298
    for mode, bounds in zip(MODES, cuts, strict=True):
        for i, ((_, g, q), bound) in enumerate(zip(points, bounds, strict=True)):
            direction = 1 if i == 1 else -1
            u = rounded((bound << 249) + direction, mode)
            z = rn(g * (scale + u))
            require(direction * (z - q * scale) > 0, ("cut", mode, i))
        low, high, right = bounds
        for a, b, c in product(*args):
            require(a < b < c, (a, b, c))
            require(
                (c - b) * low + (b - a) * right > (c - a) * high,
                ("chord", mode, a, b, c),
            )
    print("affine obstruction verified for three pairs and four rounding modes")


if __name__ == "__main__":
    pairs = hard_pairs()
    interval(pairs, "up", (0x896C6E, 0x9B5B96))
    interval(pairs, "parallel", (0xD3700C, 0xE7F881))
    interval(pairs, "serial", (0xC00001, 0xE130ED))
    affine(pairs)
