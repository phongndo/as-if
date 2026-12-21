"""Integer model for speculative and serial signed sums.

All externally visible expressions are words. All intermediate mathematical
values are integers in least-subnormal units of the indicated format.
The two guard endpoints use exact rational radii and round twice.
"""

from functools import reduce

from ordered_sq import INF, QNAN, SIGN, N, units
from square_mean_ref import DINF, DNAN, rounded, wide_units

DSIGN = 1 << 63
POISON = SIGN | (127 << 23)
SUM, FLOAT, WIDE = range(3)


def dword(z, den=1):
    return rounded(abs(z), den, 52, DINF) | (DSIGN if z < 0 else 0)


def widen(x):
    w = x & (SIGN - 1)
    if w > INF:
        return DNAN
    return (DINF if w == INF else dword(units(w) << 925)) | ((x & SIGN) << 32)


def narrow(x):
    w = x & (DSIGN - 1)
    if w > DINF:
        return QNAN
    return (INF if w == DINF else rounded(wide_units(w), 1 << 925)) | (x >> 32 & SIGN)


def product(x, y, wide):
    sign = (x ^ y) & SIGN
    a, b = x & (SIGN - 1), y & (SIGN - 1)
    if a > INF or b > INF or (max(a, b) == INF and min(a, b) == 0):
        return DNAN if wide else QNAN
    if max(a, b) == INF:
        return DINF | (sign << 32) if wide else INF | sign
    p = units(a) * units(b)
    if wide:
        # Binary32 product grid is 2^-298. The exact product fits in binary64.
        return dword(p << 776) | (sign << 32)
    return rounded(p, 1 << 149) | sign


def add(x, y):
    a, b = x & (DSIGN - 1), y & (DSIGN - 1)
    if a >= DINF or b >= DINF:
        if a > DINF or b > DINF or (a == b and x != y):
            return DNAN
        return x if a == DINF else y
    u, v = wide_units(a), wide_units(b)
    return dword((-u if x & DSIGN else u) + (-v if y & DSIGN else v)) | (
        DSIGN if x == y == DSIGN else 0
    )


def magnitude_add(x, y):
    if max(x, y) >= INF:
        return INF if max(x, y) == INF else QNAN
    return rounded(units(x) + units(y), 1)


def tree(values, merge):
    end = len(values) & ~31
    level = [reduce(merge, values[j:end:32], 0) for j in range(32)]
    for k in (16, 8, 4, 2, 1):
        level = [merge(level[j], level[j + k]) for j in range(k)]
    return reduce(merge, values[end:], level[0])


def reductions(op, x, y):
    if op == SUM:
        terms = x
    else:
        terms = [product(a, b, op == WIDE) for a, b in zip(x, y, strict=True)]
    if op == WIDE:
        u = tree([t & (DSIGN - 1) for t in terms], add)
    else:
        u = widen(tree([t & (SIGN - 1) for t in terms], magnitude_add))
        terms = [widen(t) for t in terms]
    return reduce(add, terms, 0), tree(terms, add), u


def guard(op, n, a, u, contract):
    d = n - 1
    if n < 32:
        return 0, POISON
    if op == WIDE:
        if not 1 << 52 <= u < DINF - d:
            return 0, POISON
        factor, scale = d, 1 << 52
    else:
        if n > 1 << 26 or not widen(N) <= u <= widen(INF - 1):
            return 0, POISON
        factor, scale = d * ((1 << 24) + d), 1 << 76
    if (a & (DSIGN - 1)) >= DINF:
        raise ValueError("finite magnitude gate with a nonfinite signed result")
    center = wide_units(a & (DSIGN - 1)) * (-scale if a & DSIGN else scale)
    radius = wide_units(u) * factor
    # Sharing a rounded product can change either guard decision.
    # The split test uses a finite product, as guaranteed on real rows.
    split = wide_units(dword(radius, scale)) * scale
    lo = narrow(dword(center - (radius if contract & 1 else split), scale))
    hi = narrow(dword(center + (radius if contract & 2 else split), scale))
    return (1, lo) if lo == hi and (lo & (SIGN - 1)) else (0, POISON)
