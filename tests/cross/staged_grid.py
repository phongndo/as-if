"""Check the critical inputs of the two-rounding estimate algorithm.

No floating arithmetic. Unit Q represents 1. All operands, including
both residuals, must be exactly representable in these fixed units.
The argument reducing the search to the selected cuts is external.
"""

import math

N = 1 << 23
M = 2 * N
Q = 1 << 80
LIMIT = 128
EST = 1 << 14


def require(cond):
    if not cond:
        raise ArithmeticError("failed exact check")


def nearest(a, b):
    i, r = divmod(a, b)
    return i + (2 * r > b or (2 * r == b and i % 2))


def round24(raw):
    """RN binary, from units Q^-2 into Q^-1. Exponents are unbounded."""
    a = abs(raw)
    shift = max(0, a.bit_length() - 24)
    q = nearest(a, 1 << shift) << shift
    require(q % Q == 0)
    return (-q if raw < 0 else q) // Q


def fma(a, b, c):
    return round24(a * b + c * Q)


def normalized_word(w):
    # Only positive normal values near one.
    e = w.bit_length() - Q.bit_length()
    m, r = divmod(w, Q >> (23 - e))
    require(0 <= 23 - e <= 52 and N <= m < M and r == 0)
    return (127 + e) * N + m - N


def critical():
    """Each midpoint is h/(2N). x=t/N with t even in the upper binade."""
    for n in range(N, M):
        square = (2 * n + 1) ** 2
        # Nearest t only, since 2 LIMIT < 4 N.
        t = nearest(square, 4 * N)
        if abs(4 * N * t - square) > LIMIT or t >= 2 * N and t % 2:
            continue
        yield t


def root_sig(t):
    s = math.isqrt(t * N)
    return s + (4 * t * N > (2 * s + 1) ** 2)


def critical_inverse():
    """Find the two midpoint gaps around the reciprocal of every root.
    Find t by inverting both square-root comparisons."""
    for s in range(N, M + 1):
        n = nearest(2 * N * N, s)
        if min(abs(s * (2 * n + k) - M * M) for k in (-1, 1)) > LIMIT:
            continue
        for t in range(
            (2 * s - 1) ** 2 // (4 * N) + 1, (2 * s + 1) ** 2 // (4 * N) + 1
        ):
            if N <= t < 4 * N and (t < 2 * N or t % 2 == 0):
                require(root_sig(t) == s)
                yield t


def estimates(t):
    """All binary32 r with 1-2^-14 <= r sqrt(t/N) <= 1+2^-14.
    On this range r>1/4 and r<2. Its value in units 1/(4N)
    is an integer and the stride is 1, 2 or 4."""
    a = N * (4 * N) ** 2
    lo = a * (EST - 1) ** 2
    hi = a * (EST + 1) ** 2
    d = t * EST**2
    start = math.isqrt((lo - 1) // d) + 1
    stop = math.isqrt(hi // d)
    require(N <= start <= stop < 8 * N)
    for j in range(start, stop + 1):
        if j % (1 << (j.bit_length() - 24)) == 0:
            yield j * (Q // (4 * N))


# Bias is specified in absolute units at the inverse residual.
MIN_BIAS = (Q >> 48) + (Q >> 71)
MAX_BIAS = (Q >> 48) + (Q >> 49) - (Q >> 71)


def shifted(g, y, bias):
    d = fma(-g, y, Q)
    return fma(g, round24(Q * (d + bias)), g)


def check(t):
    x = t * (Q // N)
    s0 = root_sig(t)
    ref = s0 * (Q // N)
    target = nearest(2 * N * N, s0) * (Q // M)
    count = errors = 0
    witness = None
    for r in estimates(t):
        s = round24(x * r)
        d = fma(-r // 2, s, Q // 2)
        a = fma(s, d, s)
        g = fma(r, d, r)
        require(not (r % 2 or g % 2))
        y = fma(g // 2, fma(-a, a, x), a)
        require(y == ref)
        z = fma(g, fma(-g, y, Q), g)
        require(Q // 2 <= z <= Q)
        # The square-root input is in [1,4). It cannot round to 2
        # at the upper limit, so the significand equals y.
        require(Q <= y < 2 * Q)
        bump = fma(-y, z, Q) > (y >> 25)
        require(z + bump * (Q // M) == target)
        for bias in (MIN_BIAS, MAX_BIAS):
            require(shifted(g, y, bias) == target)
        count += 1
        if z != target:
            errors += 1
            if witness is None:
                witness = (r, z)
    require(count > 0)
    if witness:
        row = (x, witness[0], ref, witness[1], target)
        print("uncorrected", *(f"{normalized_word(w):08x}" for w in row), errors, count)
    return count, errors


def fixed(word):
    return (N + word % N) * (Q >> (23 + 127 - word // N))


def excluded(xw, rw, bias):
    x = fixed(xw)
    t = x * N // Q
    r = fixed(rw)
    require(r in estimates(t))
    s = round24(x * r)
    g = fma(r, fma(-r // 2, s, Q // 2), r)
    y = root_sig(t)
    z = shifted(g, y * (Q // N), bias)
    target = nearest(2 * N * N, y) * (Q // M)
    require(z < target if bias < MIN_BIAS else z > target)
    print("excluded", *(f"{normalized_word(w):08x}" for w in (x, r, g, z, target)))


def main():
    # The adjacent rejected biases are EXACTLY u^2 and 1.5u^2.
    # The final two operations are monotone in the bias since g > 0.
    excluded(0x407FFFFF, 0x3F000000, Q >> 48)
    excluded(0x40118223, 0x3F29C4FA, 3 * (Q >> 49))
    roots = set(critical())
    inverse = set(critical_inverse())
    selected = roots | inverse
    results = [check(t) for t in sorted(selected)]
    require((len(roots), len(inverse), len(selected)) == (51, 250, 298))
    require(sum(n for n, _ in results) == 452003)
    require(sum(e for _, e in results) == 3932)
    print(
        f"root={len(roots)} inverse={len(inverse)} union={len(selected)}",
        f"seeds={sum(n for n, _ in results)} uncorrected={sum(e for _, e in results)}",
        "mismatches=0",
    )


if __name__ == "__main__":
    main()
