"""JAX binary32 reference operations using only 32-bit integer arithmetic.

Accept and return arrays of uint32 words. Nearest-even, gradual underflow,
signed zeros, canonical quiet NaN. No exception flags. No host callbacks.
See docs/jax-audit.md for the assumptions and independent checks.
"""

import jax.numpy as jnp  # ty: ignore[import-not-found]
from jax import lax  # ty: ignore[import-not-found]

u32 = jnp.uint32
i32 = jnp.int32
where = jnp.where
SIGN = 0x80000000
MASK = 0x7FFFFFFF
INF = 0x7F800000
NAN = 0x7FC00000
ONE = 0x3F800000
HIDDEN = 1 << 23


def normalize(word):
    """Nonzero finite value = (-1)^s * m/2^23 * 2^(e-127)."""
    mag = word & u32(MASK)
    field = mag >> u32(23)
    m = (mag & u32(HIDDEN - 1)) | where(field != 0, u32(HIDDEN), u32(0))
    shift = lax.clz(m) - u32(8)
    e = jnp.maximum(field, u32(1)).astype(i32) - shift.astype(i32)
    return m << shift, where(mag == 0, i32(-600), e)


def product(a, b):
    """Exact unsigned 32 × 32 → 64 with separately bounded cross terms."""
    al, ah = a & u32(65535), a >> u32(16)
    bl, bh = b & u32(65535), b >> u32(16)
    ll = al * bl
    t = ah * bl + (ll >> u32(16))
    u = al * bh + (t & u32(65535))
    hi = ah * bh + (t >> u32(16)) + (u >> u32(16))
    lo = (u << u32(16)) | (ll & u32(65535))
    return hi, lo


def pack(m, sticky, e):
    """Bit 31 of m is the leading one. All discarded bits contribute once."""
    lower = jnp.clip(i32(1) - e, i32(0), i32(24)).astype(u32)
    half = u32(1) << (lower + u32(7))
    q = (m >> u32(1)) >> (lower + u32(7))
    odd = (q & u32(1)) != 0
    increment = ((m & half) != 0) & (sticky | odd | ((m & (half - u32(1))) != 0))
    # Addition includes carries to the next normal exponent or to infinity.
    base = jnp.maximum(e - i32(1), i32(0)).astype(u32) << u32(23)
    bits = base + q + increment.astype(u32)
    return where(e < -23, u32(0), where(e >= 255, u32(INF), bits))


def scale(a, n):
    """RN(a * 2^n) for int32 n. Preserve signed zero and nonfinite words."""
    m, e = normalize(a)
    # e in [-22,254]. Beyond this clip all finite nonzero results
    # round to zero or infinity. Clip before adding even at INT_MIN.
    shift = jnp.clip(jnp.asarray(n, dtype=i32), i32(-278), i32(278))
    mag = pack(m << u32(8), False, e + shift)
    return where((a & u32(MASK)) >= INF, a, (a & u32(SIGN)) | mag)


def right_jam(hi, lo, shift):
    """Right shift a 64-bit magnitude and OR lost bits into its lowest bit."""
    n = shift.astype(u32)
    k = n & u32(31)
    lost = ((n >= 32) & (lo != 0)) | ((n >= 64) & (hi != 0))
    lo = where(n < 32, lo, where(n < 64, hi, u32(0)))
    hi = where(n < 32, hi, u32(0))
    # k == 0 is handled explicitly. No backend-specific shift by 32.
    j = (u32(32) - k) & u32(31)
    lost |= (k != 0) & ((lo << j) != 0)
    carry = where(k == 0, u32(0), hi << j)
    return hi >> k, (lo >> k) | carry | lost.astype(u32)


def pack_pair(hi, lo, exponent):
    """Renormalize a magnitude whose nominal leading bit was bit 62."""
    s = lax.clz(hi) & u32(31)
    carry = where(s == 0, u32(0), lo >> ((u32(32) - s) & u32(31)))
    t = lax.clz(lo)
    m = where(hi != 0, (hi << s) | carry, lo << (t & u32(31)))
    sticky = (hi != 0) & ((lo << s) != 0)
    e = exponent + i32(1) - where(hi != 0, s, u32(32) + t).astype(i32)
    return where(m == 0, u32(0), pack(m, sticky, e))


def fma(a, b, c):
    """One rounding of a*b+c. Keep 48 product bits through cancellation."""
    ma, ea = normalize(a)
    mb, eb = normalize(b)
    mc, ec = normalize(c)
    x, y, z = a & u32(MASK), b & u32(MASK), c & u32(MASK)
    sp, sc = (a ^ b) & u32(SIGN), c & u32(SIGN)
    hi, lo = product(ma, mb)
    carry = hi >> u32(15)
    n = u32(16) - carry
    ph = (hi << n) | (lo >> (u32(32) - n))
    pl = lo << n
    pe = where((x == 0) | (y == 0), i32(-600), ea + eb - 127 + carry.astype(i32))
    ch = mc << u32(7)
    # Both leading bits are at position 62. The addend's low word is zero.
    first = (pe > ec) | ((pe == ec) & (ph >= ch))
    h, l = where(first, ph, ch), where(first, pl, u32(0))
    r, s = right_jam(where(first, ch, ph), where(first, u32(0), pl), jnp.abs(pe - ec))
    same = sp == sc
    lo = where(same, l + s, l - s)
    hi = where(same, h + r + (lo < l).astype(u32), h - r - (l < s).astype(u32))
    mag = pack_pair(hi, lo, jnp.maximum(pe, ec))
    sign = where((hi | lo) == 0, sp & sc, where(first, sp, sc))
    result = mag | sign
    pi = (x == INF) | (y == INF)
    invalid = (x > INF) | (y > INF) | (z > INF)
    invalid |= pi & ((x == 0) | (y == 0) | ((z == INF) & ~same))
    return where(
        invalid, u32(NAN), where(pi, sp | u32(INF), where(z == INF, c, result))
    )


def mul(a, b):
    ma, ea = normalize(a)
    mb, eb = normalize(b)
    x, y = a & u32(MASK), b & u32(MASK)
    hi, lo = product(ma, mb)
    carry = hi >> u32(15)
    n = u32(15) + carry
    m = (hi << (u32(32) - n)) | (lo >> n)
    sticky = (lo & ((u32(1) << n) - u32(1))) != 0
    mag = pack(m, sticky, ea + eb - 127 + carry.astype(i32))
    infinite = (x == INF) | (y == INF)
    zero = (x == 0) | (y == 0)
    invalid = (x > INF) | (y > INF) | (infinite & zero)
    mag = where(infinite, u32(INF), where(zero, u32(0), mag))
    return where(invalid, u32(NAN), ((a ^ b) & u32(SIGN)) | mag)


def add(a, b):
    x, y = a & u32(MASK), b & u32(MASK)
    first = x >= y
    large, small = where(first, x, y), where(first, y, x)

    def fields(mag):
        field = mag >> u32(23)
        m = (mag & u32(HIDDEN - 1)) | where(field != 0, u32(HIDDEN), u32(0))
        return m << u32(7), jnp.maximum(field, u32(1))

    h, he = fields(large)
    l, le = fields(small)
    # Keep seven low bits until after cancellation. An inexact alignment
    # requires a gap of at least eight, precluding deep cancellation.
    n = jnp.minimum(he - le, u32(31))
    l = (l >> n) | ((l & ((u32(1) << n) - u32(1))) != 0).astype(u32)
    same = ((a ^ b) & u32(SIGN)) == 0
    s = where(same, h + l, h - l)
    shift = lax.clz(s)
    m = s << (shift & u32(31))
    mag = pack(m, False, he.astype(i32) + 1 - shift.astype(i32))
    mag = where(s == 0, u32(0), mag)
    sign = where(s == 0, a & b, where(first, a, b)) & u32(SIGN)
    invalid = (large > INF) | ((small == INF) & ~same)
    return where(invalid, u32(NAN), sign | where(large == INF, u32(INF), mag))


def sub(a, b):
    return add(a, b ^ u32(SIGN))


def divide(a, b):
    """Restoring division. One guard bit and the final nonzero remainder suffice."""
    ma, ea = normalize(a)
    mb, eb = normalize(b)
    below = (ma < mb).astype(u32)
    r = (ma << below) - mb
    q = jnp.ones_like(r)

    def step(_, state):
        q, r = state
        t = r << u32(1)
        bit = t >= mb
        return (q << u32(1)) | bit.astype(u32), where(bit, t - mb, t)

    q, r = lax.fori_loop(0, 24, step, (q, r))
    mag = pack(q << u32(7), r != 0, ea - eb + 127 - below.astype(i32))
    x, y = a & u32(MASK), b & u32(MASK)
    invalid = (x > INF) | (y > INF) | ((x == INF) & (y == INF)) | ((x == 0) & (y == 0))
    mag = where(
        (x == INF) | (y == 0), u32(INF), where((y == INF) | (x == 0), u32(0), mag)
    )
    return where(invalid, u32(NAN), ((a ^ b) & u32(SIGN)) | mag)


def rsqrt(a):
    """Recover 25 leading bits by comparing q² times the significand to 2^73."""
    m, e = normalize(a)
    u = e - 127
    m <<= (u & i32(1)).astype(u32)

    def step(i, prefix):
        q = prefix | (u32(1) << u32(23 - i))
        hi, lo = product(q, q)
        h, t = product(hi, m)
        r, _ = product(lo, m)
        top = h + ((t + r) < t).astype(u32)
        return where(top < 512, q, prefix)

    # 2^24 <= sqrt(2^73/m) <= 2^25. Equality with an integer is
    # possible only at the upper endpoint, handled by the final carry.
    q = lax.fori_loop(0, 24, step, jnp.full_like(m, 1 << 24))
    mag = ((125 - (u >> i32(1))).astype(u32) << u32(23)) + ((q + u32(1)) >> u32(1))
    result = where(a == INF, u32(0), where(a > INF, u32(NAN), mag))
    return where((a & u32(MASK)) == 0, a | u32(INF), result)


def scale_pair(high, low, k):
    """Scale a positive normalized (RN, residual) pair by 2^k.

    The reduced exp2 pair has a positive, normal high word. At a
    subnormal midpoint retain the residual direction, including when
    that residual is itself subnormal. The input k is in [-150, 128].
    """
    e = (high >> u32(23)).astype(i32) + k
    frac = high & u32(HIDDEN - 1)
    regular = (e.astype(u32) << u32(23)) | frac
    shift = jnp.clip(1 - e, 1, 24).astype(u32)
    mid = u32(1) << (shift - u32(1))
    m = frac | u32(HIDDEN)
    q = m >> shift
    rem = m & ((mid << u32(1)) - u32(1))
    up = where((low & u32(MASK)) == 0, (q & u32(1)) != 0, low < u32(SIGN))
    rounded = q + ((rem > mid) | ((rem == mid) & up)).astype(u32)
    return where(
        e >= 255, u32(INF), where(e > 0, regular, where(e < -23, u32(0), rounded))
    )


SINPI_LIMIT = 0x33FC1538


def tiny_sinpi(a):
    """Magnitude of sin(pi*x) for input magnitude words below SINPI_LIMIT.

    The natural number model, including the guard bit, carry across a
    binade, and bounds on uint32 intermediates, is in SinPiWord.lean.
    A = 0x1921fb54442d = 2^13 * 0xc90fdaa2 + 1024 + 45.
    """
    field = a >> u32(23)
    m = (a & u32(HIDDEN - 1)) | where(field == 0, u32(0), u32(HIDDEN))
    high, low = m >> u32(16), m & u32(65535)
    extra = (m + ((m * u32(45)) >> u32(10))) >> u32(3)
    bottom = low * u32(0xDAA2) + extra
    middle = high * u32(0xDAA2) + low * u32(0xC90F) + (bottom >> u32(16))
    twice = high * u32(8 * 0xC90F) + (middle >> u32(13))  # floor(m*A/2^42)
    shift = (m >= 5340354).astype(u32) + (m >= 10680708).astype(u32)
    base = (jnp.maximum(field, u32(1)) - u32(1) + shift) << u32(23)
    return base + (((twice >> shift) + u32(1)) >> u32(1))
