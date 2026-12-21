"""Critical midpoint cases of a three-FMA reciprocal and a shared seed.

All values except bit patterns and explicitly indicated indices are
integers in units Q^-1. Upward operations take an exact argument in
units Q^-2. See the error bounds and scale constraints in staged-root.md.
"""

import math

from staged_grid import (
    M,
    N,
    Q,
    critical,
    critical_inverse,
    fma,
    nearest,
    normalized_word,
    require,
    root_sig,
    round24,
)

S = M * M
LO, HI = -37945922, 37945924  # signed product error numerators


def up(value):
    shift = max(0, abs(value).bit_length() - 24)
    rounded = -((-value) >> shift) << shift
    require(rounded % Q == 0 and 0 <= rounded - value < 1 << shift)
    return rounded // Q


def cubic(y, r, first=up, second=up):
    d = first(Q * Q - y * r)
    t = second(d * Q + d * d)
    return fma(r, t, r)


def seeds(low, high):
    """All candidate grid points j/(2M), low <= j <= high."""
    require(N <= low <= high < 4 * M)
    for j in range(low, high + 1):
        if j % (1 << (j.bit_length() - 24)) == 0:
            yield j, j * (Q // (2 * M))


def denominators():
    """Enumerate near upper and lower reciprocal cuts. Include endpoints."""
    bad = []
    pairs = near = 0
    for m in range(N, M):
        n = nearest(S, 2 * m)
        if min(abs(S - (2 * n + a) * m) for a in (-1, 1)) > 32:
            continue
        near += 1
        y = m * (Q // N)
        for j, r in seeds((S + LO + m - 1) // m, (S + HI) // m):
            e = m * j - S
            require(LO <= e <= HI)
            pairs += 1
            z = cubic(y, r)
            ref = n * (Q // M)
            if z != ref:
                bad.append((e, *map(normalized_word, (y, r, z, ref))))
    require(
        bad
        == [
            (LO, 0x3FC100C1, 0x3F29C79F, 0x3F29C7A1, 0x3F29C7A0),
            (HI, 0x3FC100C1, 0x3F29C7A2, 0x3F29C7A1, 0x3F29C7A0),
        ]
    )
    require((near, pairs) == (64, 197))
    print(f"denominators={near} seeds={pairs} endpoint_failures={len(bad)}")


def shared(t):
    """All seeds with |r sqrt(x) - 1| <= (11/5) * 2^-24."""
    a = (2 * M) ** 2 * N
    b = t * (5 * M) ** 2
    low = math.isqrt((a * (5 * M - 11) ** 2 - 1) // b) + 1
    high = math.isqrt(a * (5 * M + 11) ** 2 // b)
    for j, r in seeds(low, high):
        require(a * (5 * M - 11) ** 2 <= b * j * j <= a * (5 * M + 11) ** 2)
        yield r


def staged():
    bad, visible = [], []
    strict = short_errors = 0
    pairs = rn1 = rn2 = 0
    inputs = sorted(set(critical()) | set(critical_inverse()))
    for t in inputs:
        x = t * (Q // N)
        m = root_sig(t)
        y = m * (Q // N)
        ref = nearest(S, 2 * m) * (Q // M)
        for r in shared(t):
            pairs += 1
            require(cubic(y, r) == ref)
            rn1 += cubic(y, r, first=round24) != ref
            rn2 += cubic(y, r, second=round24) != ref
            s = round24(x * r)
            require(r % 2 == 0)
            root = fma(r // 2, fma(-s, s, x), s)
            # 2^-22.9 < 2.15u because 2*20^10 < (43/2)^10.
            require(2 * 40**10 < 43**10)
            v = (20 * M) ** 2 * r * r * x
            if (20 * M - 43) ** 2 * Q**3 <= v <= (20 * M + 43) ** 2 * Q**3:
                strict += 1
                short_errors += root != y
                wi = normalized_word(x)
                wz = normalized_word(cubic(root, r))
                if wz != normalized_word(ref):
                    visible.append((wi, normalized_word(r), wz, normalized_word(ref)))
                if wi & 0xFFFFFF == 0xFC114A:
                    wz = (wz - 1) | 1
                require(wz == normalized_word(ref))
            if y != root:
                bad.append(tuple(map(normalized_word, (x, r, y, root))))
    require(
        bad
        == [
            (0x3FA97BEF, 0x3F5E797E, 0x3F9349EA, 0x3F9349E9),
            (0x3FFC114A, 0x3F366D09, 0x3FB39FA6, 0x3FB39FA5),
            (0x406E9372, 0x3F049780, 0x3FF7226D, 0x3FF7226C),
        ]
    )
    require((len(inputs), pairs, rn1, rn2) == (298, 926, 1, 4))
    require((strict, short_errors) == (906, 2))
    require(visible == [(0x3FFC114A, 0x3F366D09, 0x3F366D08, 0x3F366D07)])
    print(
        f"strict_pairs={strict} wrong_roots={short_errors} visible={len(visible)} corrected=0"
    )
    print(
        f"inputs={len(inputs)} seeds={pairs} cubic=0 sqrt_failures={len(bad)} rn_first={rn1} rn_second={rn2}"
    )


if __name__ == "__main__":
    denominators()
    staged()
