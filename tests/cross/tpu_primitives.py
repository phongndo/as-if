"""What single StableHLO operations compute on the first device of JAX, compared bit by bit.

Each program is a StableHLO text of one or a few operations over 2^20 lanes. The reference is the
arithmetic of the host, and a sample of it is checked against exact integers here. Rows are split by
class, so a flush of subnormal numbers is told apart from a wrong rounding. Differences are results
of this survey and not errors: the exit status is 1 only if the reference or the comparison fails.

    python3 tests/cross/tpu_primitives.py [--json FILE]

See docs/hlo.md for the results.
"""

import hashlib
import json
import math
import os
import platform
import re
import sys
import time
from importlib import metadata

import jax  # ty: ignore[import-not-found]
import numpy as np  # ty: ignore[import-not-found]

jax.config.update("jax_enable_x64", True)
np.seterr(all="ignore")

N = 1 << 20
RNG = np.random.Generator(np.random.PCG64(0x5EED))
REPORT: dict = {"programs": {}}

# ---------------------------------------------------------------- formats

F = {
    "f32": (np.float32, np.uint32, 32, 23, 127),
    "f64": (np.float64, np.uint64, 64, 52, 1023),
}


def classes(words, t):
    """0 zero, 1 subnormal, 2 normal, 3 infinite, 4 NaN."""
    _, u, w, p, _ = F[t]
    mag = words & u((1 << (w - 1)) - 1)
    inf = u(((1 << (w - 1 - p)) - 1) << p)
    return np.select(
        [mag == 0, mag < u(1 << p), mag < inf, mag == inf], [0, 1, 2, 3], 4
    )


def edges(t):
    _, u, w, p, bias = F[t]
    one, top = bias << p, ((1 << (w - 1 - p)) - 1) << p
    half = (p + 1) // 2
    mags = [0, 1, 2, 3, (1 << (p - 1)), (1 << p) - 1, 1 << p, (1 << p) + 1, 2 << p]
    mags += [
        one - 1,
        one,
        one + 1,
        one + (1 << (p - 1)),
        one + (1 << p),
        one + (3 << (p - 1)),
    ]
    mags += [one - ((p + d) << p) for d in (0, 1, 2)]
    mags += [one + (((p + d) << p) | b) for d in (-1, 0, 1, 2) for b in (0, 1)]
    mags += [
        one + (half << p) + 1,
        one - (half << p) - 1,
        one + (((bias + 1) // 2) << p),
    ]
    mags += [
        one - (((bias + 1) // 2) << p),
        top - 1,
        top - (1 << p),
        top,
        top + 1,
        top + (1 << (p - 1)),
    ]
    return np.array([m | s for m in mags for s in (0, 1 << (w - 1))], dtype=u)


def pairs(t):
    """Edges against edges, random words, near operands, and ties of sums and products."""
    _, u, w, p, bias = F[t]
    e = edges(t)
    a, b = [np.repeat(e, len(e))], [np.tile(e, len(e))]
    k = (N - len(a[0])) // 4

    def word(n):
        return RNG.integers(0, 1 << w, n, dtype=u, endpoint=False)

    def sign(n):
        return RNG.integers(0, 2, n, dtype=u) << u(w - 1)

    a.append(word(k))
    b.append(word(k))
    # The exponents differ by less than p+3.
    x = (RNG.integers(bias - 40, bias + 40, k, dtype=u) << u(p)) | (
        word(k) & u((1 << p) - 1)
    )
    y = x - (RNG.integers(0, p + 3, k, dtype=u) << u(p))
    y ^= word(k) & u((1 << p) - 1)
    a.append(x | sign(k))
    b.append(y | sign(k))
    # Half a unit in the last place of a, exactly or with a neighbor.
    x = (RNG.integers(bias - 30, bias + 30, k, dtype=u) << u(p)) | (
        word(k) & u((1 << p) - 1)
    )
    y = ((x >> u(p)) - u(p + 1)) << u(p)
    y = y + RNG.integers(0, 3, k, dtype=u) - u(1)
    s = sign(k)
    a.append(x | s)
    b.append(y | s)
    # Products of a short odd integer and one with p+2 bits less, so that many are ties.
    k = N - sum(len(v) for v in a)
    h = (p + 1) // 2
    x = RNG.integers(1 << (h - 1), 1 << h, k, dtype=u) | u(1)
    y = RNG.integers(1 << (p + 1 - h), 1 << (p + 2 - h), k, dtype=u) | u(1)
    ft = F[t][0]
    a.append(x.astype(ft).view(u) | sign(k))
    b.append(y.astype(ft).view(u) | sign(k))
    return np.concatenate(a), np.concatenate(b)


def integers(bits):
    u = np.uint32 if bits == 32 else np.uint64
    e = [
        0,
        1,
        2,
        3,
        5,
        7,
        10,
        0xFFFF,
        0x10000,
        0x10001,
        0x7FFFFFFF,
        0x80000000,
        0x80000001,
        0xFFFFFFFF,
    ]
    if bits == 64:
        e += [
            1 << 32,
            (1 << 32) + 1,
            0xFFFFFFFE00000001,
            (1 << 53) - 1,
            1 << 53,
            (1 << 63) - 1,
        ]
        e += [1 << 63, (1 << 63) + 1, (1 << 64) - 2, (1 << 64) - 1, 0x0000FFFF0000FFFF]
    e = np.array(e, dtype=u)
    k = N - len(e) ** 2

    def ragged(n):
        # Every length of a number is as likely as every other one.
        return RNG.integers(0, 1 << bits, n, dtype=u) >> RNG.integers(
            0, bits, n, dtype=u
        )

    a = np.concatenate([np.repeat(e, len(e)), ragged(k)])
    b = np.concatenate([np.tile(e, len(e)), ragged(k)])
    b[-(1 << 16) :] = a[-(1 << 16) :]
    return a, b


# ---------------------------------------------------------------- an exact reference in integers


def exact(op, t, a, b):
    """One operation on two words, rounded once to nearest even, or None for special operands."""
    _, _, w, p, bias = F[t]
    unit = bias - 1 + p
    sgn, mask, top = 1 << (w - 1), (1 << (w - 1)) - 1, ((1 << (w - 1 - p)) - 1) << p

    def value(x):
        e, f = (x & mask) >> p, x & ((1 << p) - 1)
        m = (f | (1 << p)) << (e - 1) if e else f
        return -m if x & sgn else m

    if (a & mask) >= top or (b & mask) >= top:
        return None
    x, y = value(a), value(b)
    if op == "add":
        n, d, z = x + y, 1, a & b & sgn
    elif op == "subtract":
        n, d, z = x - y, 1, a & (b ^ sgn) & sgn
    elif op == "multiply":
        n, d, z = x * y, 1 << unit, (a ^ b) & sgn
    elif op == "divide":
        if y == 0:
            return None
        n, d, z = (x << unit) * (1 if y > 0 else -1), abs(y), (a ^ b) & sgn
    else:
        if x <= 0:
            return a if x == 0 else None
        # 2^64 times the root, with a sticky bit.
        r = math.isqrt(x << (unit + 128))
        n, d, z = (r << 1) | (r * r != x << (unit + 128)), 1 << 65, 0
    if n == 0:
        return z
    s = sgn if n < 0 else 0
    n = abs(n)
    shift = max(0, (n // d).bit_length() - (p + 1))
    q, r = divmod(n, d << shift)
    half = 2 * r - (d << shift)
    return s | min(top, (shift << p) + q + (half > 0 or (half == 0 and q & 1)))


# ---------------------------------------------------------------- programs


def compile_text(body, args, result):
    """`body` is a list of operations over the lanes x, y, z, with the result in %r."""
    sig = ", ".join(f"%{n}: tensor<{N}x{t}>" for n, t in zip("xyz", args))
    text = f"module @survey {{\n  func.func public @main({sig}) -> tensor<{N}x{result}> {{\n"
    text += "".join(f"    {line}\n" for line in body)
    text += f"    return %r : tensor<{N}x{result}>\n  }}\n}}\n"
    from jaxlib import xla_client  # ty: ignore[import-not-found]

    device = jax.devices()[0]
    options = xla_client.CompileOptions()
    return text, device.client.compile_and_load(
        text, xla_client.DeviceList((device,)), options
    )


NP = {
    "f32": np.float32, "f64": np.float64, "ui32": np.uint32, "ui64": np.uint64,
    "i32": np.int32, "i64": np.int64, "i1": np.bool_,
}  # fmt: skip


def run(name, body, args, result, arrays):
    """The result of a program, or None if the device refuses it."""
    row = REPORT["programs"].setdefault(name, {})
    start = time.monotonic()
    try:
        _text, program = compile_text(body, args, result)
        inputs = [
            jax.device_put(
                v.view(NP[t]) if v.dtype != np.bool_ else v, jax.devices()[0]
            )
            for v, t in zip(arrays, args)
        ]
        out = program.execute_sharded(inputs).disassemble_into_single_device_arrays()[
            0
        ][0]
        out = np.asarray(out)
    except Exception as error:  # noqa: BLE001
        row["refused"] = f"{type(error).__name__}: {str(error).strip()[:400]}"
        print(f"{name:34} REFUSED {row['refused'][:200]}")
        return None
    row["seconds"] = round(time.monotonic() - start, 3)
    if out.dtype != NP[result] or out.shape != (N,):
        raise ValueError(f"{name}: result {out.dtype} {out.shape}")
    return out


def ty(t):
    return f"tensor<{N}x{t}>"


def const(name, value, t):
    return f"%{name} = stablehlo.constant dense<{value}> : {ty(t)}"


def same(x, y, t):
    """Equal words, or a NaN in both."""
    if t in F:
        nan = classes(x, t) == 4
        return (x == y) | (nan & (classes(y, t) == 4))
    return x == y


def words(x):
    return (
        x.view(F["f32"][1])
        if x.dtype == np.float32
        else x.view(F["f64"][1])
        if x.dtype == np.float64
        else x
    )


def order(x, t):
    """Words to integers in the order of the numbers."""
    _, u, w, _, _ = F[t]
    m = (x & u((1 << (w - 1)) - 1)).astype(np.float64 if t == "f64" else np.int64)
    return np.where(x >> u(w - 1) != 0, -m, m)


def report(name, got, want, t, inputs=(), groups=None):
    """Count the differences per class of rows."""
    got, want = words(got), words(want)
    ok = same(got, want, t)
    if groups is None:
        groups = {"all": np.ones(N, bool)}
    row = REPORT["programs"].setdefault(name, {})
    row["sha256"] = hashlib.sha256(got.tobytes()).hexdigest()
    row["groups"] = {}
    line = []
    for label, mask in groups.items():
        total = int(mask.sum())
        if not total:
            continue
        bad = np.flatnonzero(mask & ~ok)
        entry = {"rows": total, "different": len(bad)}
        if len(bad):
            pick = bad[[0, len(bad) // 2, -1]] if len(bad) > 2 else bad
            entry["examples"] = [
                [
                    *(hex(int(words(v)[i])) for v in inputs),
                    "got",
                    hex(int(got[i])),
                    "want",
                    hex(int(want[i])),
                ]
                for i in pick
            ]
            if t in F:
                gap = np.abs(order(got[bad], t) - order(want[bad], t))
                entry["ulps"] = [float(np.median(gap)), float(gap.max())]
        row["groups"][label] = entry
        line.append(f"{label} {len(bad)}/{total}")
    print(f"{name:34} different: {', '.join(line)}")
    for label, entry in row["groups"].items():
        for e in entry.get("examples", [])[:2]:
            print(f"    {label}: {' '.join(e)}")
    return ok


def flush(x, t):
    """Replace a subnormal number by the zero of its sign."""
    _, u, w, _, _ = F[t]
    return np.where(classes(x, t) == 1, x & u(1 << (w - 1)), x)


# ---------------------------------------------------------------- the survey


def float_groups(inputs, want, t):
    """Rows by the classes of the operands and of the correct result."""
    c = [classes(words(v), t) for v in inputs]
    r = classes(words(want), t)
    special = np.any([k >= 3 for k in c], axis=0)
    sub_in = ~special & np.any([k == 1 for k in c], axis=0)
    rest = ~special & ~sub_in
    return {
        "normal": rest & (r != 1),
        "subnormal result": rest & (r == 1),
        "subnormal operand": sub_in,
        "inf or nan operand": special,
    }


BINARY = {
    "add": np.add, "subtract": np.subtract, "multiply": np.multiply, "divide": np.divide,
}  # fmt: skip


def check_reference(t, a, b):
    """The host against exact integers, on 40000 rows."""
    pick = np.concatenate([np.arange(3000), RNG.integers(0, N, 37000)])
    ft = F[t][0]
    for op, f in (*BINARY.items(), ("sqrt", None)):
        host = words(np.sqrt(a.view(ft)) if f is None else f(a.view(ft), b.view(ft)))
        seen = 0
        for i in pick:
            want = exact(op, t, int(a[i]), int(b[i]))
            if want is not None:
                seen += 1
                if want != int(host[i]):
                    raise ValueError(
                        f"host {op} {t} {a[i]:x} {b[i]:x}: {host[i]:x}, exact {want:x}"
                    )
        print(f"host {op} {t}: {seen} rows equal to exact integers")


def floats(t):
    ft, u, w, _p, _bias = F[t]
    a, b = pairs(t)
    x, y = a.view(ft), b.view(ft)
    check_reference(t, a, b)
    print(f"inputs {t} sha256 {hashlib.sha256(a.tobytes() + b.tobytes()).hexdigest()}")
    # The comparison must see a wrong bit, a flushed result and a lost sign.
    planted = a.copy()
    planted[7] ^= u(1)
    if (
        same(planted, a, t).sum() != N - 1
        or same(np.array([0, 1 << (w - 1)], u), np.array([1, 0], u), t).any()
    ):
        raise ValueError("the comparison misses a planted difference")

    # What reaches the device and returns.
    back = np.asarray(jax.device_put(x, jax.devices()[0]))
    report(f"{t} to the device and back", back, x, t, (x,), float_groups((x,), x, t))
    for op, f in BINARY.items():
        got = run(
            f"{t} {op}", [f"%r = stablehlo.{op} %x, %y : {ty(t)}"], (t, t), t, (a, b)
        )
        if got is None:
            continue
        want = f(x, y)
        report(f"{t} {op}", got, want, t, (x, y), float_groups((x, y), want, t))
        fa, fb = flush(a, t).view(ft), flush(b, t).view(ft)
        daz = flush(words(f(fa, fb)), t).view(ft)
        report(f"{t} {op}, flushed reference", got, daz, t, (x, y))
    for op, f in (("sqrt", np.sqrt), ("negate", np.negative), ("abs", np.abs), ("floor", np.floor),
                  ("round_nearest_even", np.rint)):  # fmt: skip
        z = np.where(a >> u(w - 1) != 0, a ^ u(1 << (w - 1)), a) if op == "sqrt" else a
        got = run(f"{t} {op}", [f"%r = stablehlo.{op} %x : {ty(t)}"], (t,), t, (z,))
        if got is not None:
            want = f(z.view(ft))
            report(
                f"{t} {op}",
                got,
                want,
                t,
                (z.view(ft),),
                float_groups((z.view(ft),), want, t),
            )
    for d, f in (
        ("LT", np.less),
        ("LE", np.less_equal),
        ("EQ", np.equal),
        ("NE", np.not_equal),
    ):
        name = f"{t} compare {d}"
        line = f"%r = stablehlo.compare {d}, %x, %y, FLOAT : ({ty(t)}, {ty(t)}) -> {ty('i1')}"
        got = run(name, [line], (t, t), "i1", (a, b))
        if got is not None:
            report(
                name,
                got,
                f(x, y),
                "i1",
                (x, y),
                float_groups((x, y), np.ones(N, ft), t),
            )
    ut = "ui32" if t == "f32" else "ui64"
    for s, d, v in ((t, ut, a), (ut, t, a)):
        name = f"bitcast {s} to {d}"
        got = run(
            name,
            [f"%r = stablehlo.bitcast_convert %x : ({ty(s)}) -> {ty(d)}"],
            (s,),
            d,
            (v,),
        )
        if got is not None:
            report(name, words(got), a, t, (x,), float_groups((x,), x, t))
    groups = float_groups((x, y), x + y, t)
    chains(t, a, b, groups)


def chains(t, a, b, groups):
    """Short programs that a compiler may contract, reorder or simplify."""
    ft, _u, _w, _, _ = F[t]
    x, y = a.view(ft), b.view(ft)
    c = np.roll(a, 12345)
    c[: N // 2] = words(-(x * y))[: N // 2]
    z = c.view(ft)
    three = hex(int(words(np.array([3.0], ft))[0]))
    tenth = hex(int(words(np.array([0.1], ft))[0]))
    s = x + y
    v = s - x

    def op(r, name, *args):
        return f"%{r} = stablehlo.{name} {', '.join('%' + i for i in args)} : {ty(t)}"

    cases = {
        "x*y+z": ([op("p", "multiply", "x", "y"), op("r", "add", "p", "z")], x * y + z),
        "(x+y)-x": ([op("s", "add", "x", "y"), op("r", "subtract", "s", "x")], v),
        "error of x+y": (
            [op("s", "add", "x", "y"), op("v", "subtract", "s", "x"), op("q", "subtract", "s", "v"),
             op("d", "subtract", "x", "q"), op("e", "subtract", "y", "v"), op("r", "add", "d", "e")],
            (x - (s - v)) + (y - v),
        ),
        "x/3": ([const("c", three, t), op("r", "divide", "x", "c")], x / ft(3)),
        "(x*3)*0.1": (
            [const("c", three, t), const("d", tenth, t), op("p", "multiply", "x", "c"), op("r", "multiply", "p", "d")],
            (x * ft(3)) * ft(0.1),
        ),
        "x+0": ([const("c", hex(0), t), op("r", "add", "x", "c")], x + ft(0)),
        "x*0": ([const("c", hex(0), t), op("r", "multiply", "x", "c")], x * ft(0)),
        "x-x": ([op("r", "subtract", "x", "x")], x - x),
        "x*z+y*z": (
            [op("p", "multiply", "x", "z"), op("q", "multiply", "y", "z"), op("r", "add", "p", "q")],
            x * z + y * z,
        ),
    }  # fmt: skip
    for name, (body, want) in cases.items():
        got = run(f"{t} {name}", body, (t, t, t), t, (a, b, c))
        if got is None:
            continue
        ok = report(f"{t} {name}", got, want, t, (x, y, z), groups)
        if name == "x*y+z" and t == "f32":
            fused = fused32(x, y, z)
            split = ~same(words(want), words(fused), t) & groups["normal"]
            print(f"    rows where a fused result differs {split.sum()}: separate {(ok & split).sum()}, "
                  f"fused {(same(words(got), words(fused), t) & split).sum()}")  # fmt: skip
            REPORT["programs"][f"{t} {name}"]["rows where a fused result differs"] = [
                int(split.sum()), int((ok & split).sum()), int((same(words(got), words(fused), t) & split).sum()),
            ]  # fmt: skip


def fused32(x, y, z):
    """x*y+z rounded once: the exact product and a sum rounded to odd in binary64."""
    p = x.astype(np.float64) * y.astype(np.float64)
    q = z.astype(np.float64)
    s = p + q
    v = s - p
    e = (p - (s - v)) + (q - v)
    u = s.view(np.uint64)
    move = (np.abs(e) > 0) & (u & np.uint64(1) == 0)
    u = np.where(
        move, np.where((s > 0) == (e > 0), u + np.uint64(1), u - np.uint64(1)), u
    )
    return u.view(np.float64).astype(np.float32)


def ints(bits):
    a, b = integers(bits)
    u, i = (np.uint32, np.int32) if bits == 32 else (np.uint64, np.int64)
    ut, st = f"ui{bits}", f"i{bits}"
    print(
        f"inputs ui{bits} sha256 {hashlib.sha256(a.tobytes() + b.tobytes()).hexdigest()}"
    )
    sa, sb = a.view(i), b.view(i)
    nz = b != 0
    fits = nz & ~((sa == np.iinfo(i).min) & (sb == -1))
    d, sd = np.where(nz, b, u(1)), np.where(fits, sb, i(1))
    quo = np.where(
        (sa < 0) != (sd < 0), -(np.abs(sa) // np.abs(sd)), np.abs(sa) // np.abs(sd)
    )
    low = np.iinfo(i).min
    # abs(low) wraps, so these rows use unsigned magnitudes.
    mag = np.where(sa < 0, u(0) - a, a) // np.where(
        sd < 0, u(0) - sd.view(u), sd.view(u)
    )
    quo = np.where((sa < 0) != (sd < 0), u(0) - mag, mag).view(i)
    rem = (a - quo.view(u) * sd.view(u)).view(i)
    count = b % u(bits)
    cases = [
        (ut, "add", a + b, None), (ut, "subtract", a - b, None), (ut, "multiply", a * b, None),
        (ut, "and", a & b, None), (ut, "or", a | b, None), (ut, "xor", a ^ b, None),
        (ut, "maximum", np.maximum(a, b), None), (ut, "minimum", np.minimum(a, b), None),
        (ut, "divide", np.where(nz, a // d, ~u(0)), {"divisor not 0": nz, "x/0 = -1": ~nz}),
        (ut, "remainder", np.where(nz, a % d, a), {"divisor not 0": nz, "x%0 = x": ~nz}),
        (st, "add", sa + sb, None), (st, "multiply", sa * sb, None),
        (st, "divide", np.where(nz, np.where(fits, quo, low), -1),
         {"defined": fits, "x/0 = -1": ~nz, "low/-1 = low": nz & ~fits}),
        (st, "remainder", np.where(nz, np.where(fits, rem, 0), sa),
         {"defined": fits, "x%0 = x": ~nz, "low%-1 = 0": nz & ~fits}),
    ]  # fmt: skip
    for t, op, want, groups in cases:
        got = run(
            f"{t} {op}", [f"%r = stablehlo.{op} %x, %y : {ty(t)}"], (t, t), t, (a, b)
        )
        if got is not None:
            report(f"{t} {op}", got, want.astype(NP[t]), t, (a, b), groups)
    # Counts within the width, and every other count.
    for t, op, inside, outside in [
        (ut, "shift_left", a << count, np.zeros(N, u)),
        (ut, "shift_right_logical", a >> count, np.zeros(N, u)),
        (st, "shift_right_arithmetic", sa >> count.view(i), sa >> i(bits - 1)),
    ]:
        for label, n, want in (
            ("", count, inside),
            (", count too large", np.where(b < bits, b + u(bits), b), outside),
        ):
            name = f"{t} {op}{label}"
            got = run(
                name, [f"%r = stablehlo.{op} %x, %y : {ty(t)}"], (t, t), t, (a, n)
            )
            if got is not None:
                report(name, got, want, t, (a, n))
    lead = np.zeros(N, u)
    for k in range(bits):
        lead += (a >> u(k)) == 0
    pop = np.zeros(N, u)
    for k in range(bits):
        pop += (a >> u(k)) & u(1)
    for op, want in (
        ("count_leading_zeros", lead),
        ("popcnt", pop),
        ("not", ~a),
        ("negate", u(0) - a),
    ):
        got = run(f"{ut} {op}", [f"%r = stablehlo.{op} %x : {ty(ut)}"], (ut,), ut, (a,))
        if got is not None:
            report(f"{ut} {op}", got, want, ut, (a,))
    for t, kind, l, r in ((ut, "UNSIGNED", a, b), (st, "SIGNED", sa, sb)):
        for d, f in (("LT", np.less), ("LE", np.less_equal), ("GT", np.greater), ("GE", np.greater_equal),
                     ("EQ", np.equal), ("NE", np.not_equal)):  # fmt: skip
            name = f"{t} compare {d}"
            line = f"%r = stablehlo.compare {d}, %x, %y, {kind} : ({ty(t)}, {ty(t)}) -> {ty('i1')}"
            got = run(name, [line], (t, t), "i1", (a, b))
            if got is not None:
                report(name, got, f(l, r), "i1", (a, b))
    # A choice, a loop with a carried state, and a table.
    body = [
        f"%c = stablehlo.compare LT, %x, %y, UNSIGNED : ({ty(ut)}, {ty(ut)}) -> {ty('i1')}",
        f"%r = stablehlo.select %c, %x, %y : {ty('i1')}, {ty(ut)}",
    ]
    got = run(f"{ut} select", body, (ut, ut), ut, (a, b))
    if got is not None:
        report(f"{ut} select", got, np.where(a < b, a, b), ut, (a, b))
    body = [
        "%i0 = stablehlo.constant dense<0> : tensor<i32>",
        "%n = stablehlo.constant dense<54> : tensor<i32>",
        "%i1 = stablehlo.constant dense<1> : tensor<i32>",
        const("three", 3, ut),
        f"%w:2 = stablehlo.while(%i = %i0, %s = %x) : tensor<i32>, {ty(ut)}",
        " cond {",
        "  %go = stablehlo.compare LT, %i, %n, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>",
        "  stablehlo.return %go : tensor<i1>",
        " } do {",
        f"  %m = stablehlo.multiply %s, %three : {ty(ut)}",
        f"  %k = stablehlo.xor %m, %y : {ty(ut)}",
        "  %j = stablehlo.add %i, %i1 : tensor<i32>",
        f"  stablehlo.return %j, %k : tensor<i32>, {ty(ut)}",
        " }",
        f"%zero = stablehlo.constant dense<0> : {ty(ut)}",
        f"%r = stablehlo.add %w#1, %zero : {ty(ut)}",
    ]
    want = a.copy()
    for _ in range(54):
        want = (want * u(3)) ^ b
    got = run(f"{ut} while, 54 steps", body, (ut, ut), ut, (a, b))
    if got is not None:
        report(f"{ut} while, 54 steps", got, want, ut, (a, b))
    table = RNG.integers(0, 1 << bits, 129, dtype=u)
    row = ", ".join(hex(int(v)) for v in table)
    for label, index, want in (
        ("", b % u(129), table[(b % u(129)).astype(np.int64)]),
        (", index too large", b | u(129), np.full(N, table[128])),
    ):
        body = [
            f"%t = stablehlo.constant dense<[{row}]> : tensor<129x{ut}>",
            f"%i = stablehlo.reshape %x : ({ty(ut)}) -> tensor<{N}x1x{ut}>",
            (
                '%r = "stablehlo.gather"(%t, %i) <{dimension_numbers = #stablehlo.gather<collapsed_slice_dims = [0], '
                "start_index_map = [0], index_vector_dim = 1>, slice_sizes = array<i64: 1>}> : "
                f"(tensor<129x{ut}>, tensor<{N}x1x{ut}>) -> {ty(ut)}"
            ),
        ]
        got = run(f"{ut} gather{label}", body, (ut,), ut, (index,))
        if got is not None:
            report(f"{ut} gather{label}", got, want, ut, (index,))


def bitcasts(a):
    """`bitcast_convert` between a signed and an unsigned type: the bits have to stay.

    The specification leaves the representation of an element to the implementation. So the results
    are also compared with changed references: one wrong bit, and what other representations or a
    conversion of the value would give. Nothing random is drawn here, and the inputs of all other
    programs stay as they were."""
    for bits, x in ((32, a.astype(np.uint32)), (64, a)):
        u, ut, st = (np.uint32 if bits == 32 else np.uint64), f"ui{bits}", f"i{bits}"
        minus, half = x >> u(bits - 1) != 0, u(bits // 2)
        bit = x.copy()
        bit[7] ^= u(1)
        magnitude = np.where(minus, (u(0) - x) | u(1 << (bits - 1)), x)
        for s, d, clamp in ((ut, st, (1 << (bits - 1)) - 1), (st, ut, 0)):
            name = f"bitcast {s} to {d}"
            line = f"%r = stablehlo.bitcast_convert %x : ({ty(s)}) -> {ty(d)}"
            got = run(name, [line], (s,), d, (x,))
            if got is None:
                continue
            right = report(name, got, x.view(NP[d]), d, (x,)).all()
            row = REPORT["programs"][name]["changed references"] = {}
            for label, other in (
                ("one bit", bit),
                ("sign and magnitude", magnitude),
                ("ones' complement", np.where(minus, x - u(1), x)),
                ("value clamped", np.where(minus, u(clamp), x)),
                ("halves swapped", x << half | x >> half),
            ):
                row[label] = int((~same(got.view(u), other, d)).sum())
                expected = int((other != x).sum())
                if not expected or (right and row[label] != expected):
                    raise ValueError(f"{name}: the comparison misses {label}")
            print("    rows that differ from a changed reference:", end=" ")
            print(", ".join(f"{k} {v}" for k, v in row.items()))


def converts():
    a, _ = integers(64)
    s = a.astype(np.uint32)
    with np.errstate(all="ignore"):
        cases = [
            ("ui32", "ui64", s, s.astype(np.uint64)),
            ("ui64", "ui32", a, s),
            ("i32", "i64", s, s.view(np.int32).astype(np.int64)),
            ("i64", "i32", a, a.view(np.int64).astype(np.int32)),
            ("ui32", "i32", s, s.view(np.int32)),
            ("i64", "ui64", a, a),
            ("i32", "ui64", s, s.view(np.int32).astype(np.int64).view(np.uint64)),
            ("ui32", "f32", s, s.astype(np.float32)),
            ("i32", "f32", s, s.view(np.int32).astype(np.float32)),
            ("ui64", "f64", a, a.astype(np.float64)),
            ("i64", "f64", a, a.view(np.int64).astype(np.float64)),
            ("i32", "f64", s, s.view(np.int32).astype(np.float64)),
        ]
    for f, t, x, want in cases:
        name = f"convert {f} to {t}"
        got = run(
            name, [f"%r = stablehlo.convert %x : ({ty(f)}) -> {ty(t)}"], (f,), t, (x,)
        )
        if got is not None:
            report(name, got, want, t, (x,))
    bitcasts(a)
    x = pairs("f32")[0]
    got = run(
        "convert f32 to f64",
        [f"%r = stablehlo.convert %x : ({ty('f32')}) -> {ty('f64')}"],
        ("f32",),
        "f64",
        (x,),
    )
    if got is not None:
        v = x.view(np.float32)
        report(
            "convert f32 to f64",
            got,
            v.astype(np.float64),
            "f64",
            (v,),
            float_groups((v,), v, "f32"),
        )
    v = pairs("f64")[0].view(np.float64)
    got = run(
        "convert f64 to f32",
        [f"%r = stablehlo.convert %x : ({ty('f64')}) -> {ty('f32')}"],
        ("f64",),
        "f32",
        (v,),
    )
    if got is not None:
        want = v.astype(np.float32)
        report(
            "convert f64 to f32", got, want, "f32", (v,), float_groups((v,), v, "f64")
        )
    flags = np.arange(N) % 3 == 0
    got = run(
        "convert i1 to ui64",
        [f"%r = stablehlo.convert %x : ({ty('i1')}) -> {ty('ui64')}"],
        ("i1",),
        "ui64",
        (flags,),
    )
    if got is not None:
        report("convert i1 to ui64", got, flags.astype(np.uint64), "ui64", (flags,))


def binary64_by_exponent():
    """How far 1 + 2^-k survives, and which powers of two do, for numbers that go to the device."""
    device = jax.devices()[0]
    kept = [
        k
        for k in range(1, 53)
        if np.asarray(jax.device_put(np.array([1 + 2.0**-k]), device))[0] == 1 + 2.0**-k
    ]
    exps = np.arange(-1074, 1024)
    powers = np.ldexp(1.0, exps)
    back = np.asarray(jax.device_put(powers, device))
    same_power = exps[back == powers]
    print(f"binary64 on the device: 1 + 2^-k survives for k <= {max(kept, default=0)}, "
          f"2^e for e from {same_power.min()} to {same_power.max()} ({len(same_power)} of {len(exps)})")  # fmt: skip
    REPORT["binary64 values"] = {
        "1+2^-k kept for k": kept, "2^e kept": [int(same_power.min()), int(same_power.max()), len(same_power)],
    }  # fmt: skip
    # The accuracy of one operation where no exponent is extreme.
    a = np.ldexp(RNG.uniform(1, 2, N), RNG.integers(-20, 20, N))
    b = np.ldexp(RNG.uniform(1, 2, N), RNG.integers(-20, 20, N))
    for op, f in (*BINARY.items(), ("sqrt", None)):
        body = [f"%r = stablehlo.{op} %x{'' if f is None else ', %y'} : {ty('f64')}"]
        got = run(f"f64 {op}, exponents within 20", body, ("f64", "f64"), "f64", (a, b))
        if got is None:
            continue
        want = np.sqrt(a) if f is None else f(a, b)
        ok = got == want
        worst = np.max(np.abs((got - want) / np.where(want == 0, 1, want)))
        bits = float(np.log2(worst)) if worst else None
        print(
            f"f64 {op}, exponents within 20: {int((~ok).sum())}/{N} different, worst relative 2^{bits}"
        )
        REPORT["programs"][f"f64 {op}, exponents within 20"].update(
            {
                "rows": N,
                "different": int((~ok).sum()),
                "worst relative difference, log2": bits,
            }
        )


def optimized():
    """The start of what XLA makes of three programs. It is not machine code."""
    for name, body, t in (
        ("ui64 multiply", [f"%r = stablehlo.multiply %x, %y : {ty('ui64')}"], "ui64"),
        ("f64 add", [f"%r = stablehlo.add %x, %y : {ty('f64')}"], "f64"),
        ("f32 divide", [f"%r = stablehlo.divide %x, %y : {ty('f32')}"], "f32"),
    ):
        try:
            _, program = compile_text(body, (t, t), t)
            text = program.hlo_modules()[0].to_string()
        except Exception as error:  # noqa: BLE001
            text = f"{type(error).__name__}: {str(error)[:300]}"
        ops = {}
        for line in text.splitlines():
            m = re.search(r" = .*?[}\])] ([a-z][a-z0-9-]*)\(", line)
            if m:
                ops[m[1]] = ops.get(m[1], 0) + 1
        print(f"optimized HLO of {name}: {ops}")
        REPORT.setdefault("optimized HLO", {})[name] = {
            "operations": ops,
            "text": text[:6000],
        }


def environment():
    device = jax.devices()[0]
    env = {
        "device": device.device_kind, "platform": device.platform, "devices": len(jax.devices()),
        "runtime": device.client.platform_version, "host": f"{platform.system()} {platform.machine()}",
        "python": sys.version.split()[0], "x64": bool(jax.config.jax_enable_x64), "lanes": N,
        "XLA_FLAGS": os.environ.get("XLA_FLAGS", ""), "LIBTPU_INIT_ARGS": os.environ.get("LIBTPU_INIT_ARGS", ""),
    }  # fmt: skip
    for package in ("jax", "jaxlib", "libtpu", "numpy"):
        try:
            env[package] = metadata.version(package)
        except metadata.PackageNotFoundError:
            env[package] = None
    REPORT["environment"] = env
    print(json.dumps(env, indent=1))


def main():
    start = time.monotonic()
    environment()
    ints(32)
    ints(64)
    converts()
    floats("f32")
    floats("f64")
    binary64_by_exponent()
    optimized()
    REPORT["seconds"] = round(time.monotonic() - start, 1)
    print("seconds", REPORT["seconds"])
    if "--json" in sys.argv:
        with open(sys.argv[sys.argv.index("--json") + 1], "w") as f:
            json.dump(REPORT, f, indent=1)
    else:
        print("JSON", json.dumps(REPORT))


if __name__ == "__main__":
    main()
