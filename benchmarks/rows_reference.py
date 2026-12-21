"""Finite-case integer reference for the pinned ggml CPU row experiments."""

import struct
from decimal import Decimal, localcontext
from functools import lru_cache
from typing import TYPE_CHECKING

from record import require
from reference_import import references

if TYPE_CHECKING:
    from tests.kernels import ordered_sum_ref as dot
    from tests.kernels import square_mean_ref as fp
else:
    with references("kernels", "ordered_sq", "square_mean_ref", "ordered_sum_ref"):
        import ordered_sum_ref as dot
        import square_mean_ref as fp


def integer(w):
    a = w & (fp.SIGN - 1)
    if a >= fp.INF:
        raise ValueError("nonfinite row reference")
    return -fp.units(a) if w & fp.SIGN else fp.units(a)


def rn(z, den=1):
    w = fp.rounded(abs(z), den)
    require(w < fp.INF, "nonfinite rounded reference")
    return w | (fp.SIGN if z < 0 else 0)


def packed(words):
    return struct.pack(f"<{len(words)}I", *words)


def narrow_mean(s, n):
    # ggml_vec_sum_f32 returns float. Division is after narrowing.
    return fp.rounded(abs(integer(s)), n) | (s & fp.SIGN)


def normalize(row, m):
    # Ordered subtraction, including -0 minus +0. The installed Zen 4
    # ggml_vec_cvar_f32 sums 16 squares as a binary32 tree then widens
    # each block. It adds individual rounded squares for the tail.
    mu = integer(m)
    centered = [
        fp.SIGN if w == fp.SIGN and m == 0 else rn(integer(w) - mu) for w in row
    ]
    squares = [fp.product(w, w) for w in centered]
    s = 0
    end = len(row) & ~15
    for i in range(0, end, 16):
        block = squares[i : i + 16]
        for step in (8, 4, 2, 1):
            block = [
                rn(integer(block[j]) + integer(block[j + step])) for j in range(step)
            ]
        s = dot.add(s, dot.widen(block[0]))
    for w in squares[end:]:
        s = dot.add(s, dot.widen(w))
    scale = fp.scale(fp.mean(s, len(row)))
    return packed([fp.product(w, scale) for w in centered])


@lru_cache(maxsize=128)
def transcendental(op, w):
    # exp and ln are correctly rounded to the context's *decimal*
    # precision. Use both adjacent decimals as outward bounds. Each
    # input is an exact decimal conversion of a binary32 argument.
    x = Decimal.from_float(struct.unpack("<f", packed([w]))[0])
    if op is Decimal.ln:
        require(1 <= x <= 65536, "log-sum bound")
        if x == 1:
            return 0  # ln(1) = +0. Decimal neighbours have opposite signs.
    else:
        require(op is Decimal.exp and -128 <= x <= 0, "logit bound")
    for digits in (16, 32, 64, 128, 256):
        with localcontext() as ctx:
            ctx.prec = digits
            y = op(x)

            def bound(v):
                a, b = v.as_integer_ratio()
                return rn(a << 149, b)

            lo = bound(y.next_minus())
            if lo == bound(y.next_plus()):
                return lo
    raise ValueError(("undecided transcendental rounding", op, w))


def loss_terms(row, labels):
    # Each row contains a maximum of +0 and no positive logits. The CPU
    # helper accumulates expf in double and calls logf on the narrowed
    # sum. Check for possible platform libm differences before timing.
    require(0 in row and all(integer(w) <= 0 for w in row), "logit range")
    total = 0
    for w in row:
        total = dot.add(total, dot.widen(transcendental(Decimal.exp, w)))
    offset = integer(transcendental(Decimal.ln, dot.narrow(total)))
    return tuple(
        fp.product(rn(integer(w) - offset), l) for w, l in zip(row, labels, strict=True)
    )


@lru_cache(maxsize=64)
def decision(row):
    s, t, u = dot.reductions(dot.SUM, row, ())
    hit, value = dot.guard(dot.SUM, len(row), t, u, 0)
    result = dot.narrow(s)
    require(not hit or value == result == dot.narrow(t), "wrong guard reference")
    return result, hit, result != dot.narrow(t)


def answer(op, sizes, x, labels):
    """Return all output words and the expected guard and mutant counts."""
    out = bytearray()
    off = attempts = hits = wrong = 0
    for n, m in sizes:
        require(0 < n <= 65536 and 0 < m <= 4096, "row dimensions")
        total = 0
        for _ in range(m):
            row = struct.unpack_from(f"<{n}I", x, off)
            if op == "cross_entropy_loss":
                row = loss_terms(row, struct.unpack_from(f"<{n}I", labels, off))
            off += 4 * n
            s, accepted, differs = decision(row)
            attempts += n >= 32
            hits += accepted
            wrong += differs
            if op == "norm":
                out.extend(normalize(row, narrow_mean(s, n)))
            elif op == "cross_entropy_loss":
                # Single worker, one rounded binary32 addition per row.
                total = rn(integer(total) + integer(s))
            elif op in ("sum_rows", "mean"):
                out.extend(packed([s if op == "sum_rows" else narrow_mean(s, n)]))
            else:
                raise ValueError(op)
        if op == "cross_entropy_loss":
            out.extend(packed([fp.product(total, rn(-(1 << 149), m))]))
    require(
        off == len(x) and len(labels) == (off if op == "cross_entropy_loss" else 0),
        "input extent",
    )
    return bytes(out), attempts, hits, wrong
