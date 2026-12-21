"""Exercise two- and three-dimensional hypot preimages using independent integer answers."""

import hashlib
import itertools
import re
import struct
import subprocess
from pathlib import Path

from norms import hard_pairs, norm, scaled

BUILD = Path("build/norm-ir")
TYPES = {23: "float", 52: "double"}
PRED = ["olt", "ole", "ogt", "oge", "ult", "ule", "ugt", "uge"]
SWAP = (2, 3, 0, 1, 6, 7, 4, 5)


def limits(f):
    sign = 1 << (31 if f == 23 else 63)
    return sign, sign - (1 << f), scaled(1, 0, f)


def constant(w, f):
    if f == 23:
        x = struct.unpack(">f", struct.pack(">I", w))[0]
        w = struct.unpack(">Q", struct.pack(">d", x))[0]
    return f"0x{w:016X}"


def probes(f):
    _, _, one = limits(f)
    lo, hi = (-50, 60) if f == 23 else (-450, 500)
    yield (2, None, False)
    yield (2, one, False)
    if f == 23:
        yield (3, one, False)
    if f == 23:
        yield (2, one, True)
        yield (2, 1, False)
        yield (2, 0x7F7FFFFF, False)
    for n in (2, 3):
        for t in (one + 1, scaled(1, lo, f), scaled(1, hi, f)):
            yield (n, t, n == 2 and f == 23)


def source(f, i, n, t, branch):
    ty = TYPES[f]
    symbol = "hypot" + ("3" if n == 3 else "") + ("f" if f == 23 else "")
    vals = ", ".join(f"{ty} %{a}" for a in "xyz"[:n])
    args = ", ".join(f"{ty} noundef %{a}" for a in "xyzt")
    rhs = constant(t, f) if t is not None else "%t"
    lines = [f"define i32 @probe_{i}({args}) {{", "start:"]
    prev = "0"
    label = "start"
    for k in range(8):
        lines.append(f"%h{k} = call {ty} @{symbol}({vals})")
        if k & 1:
            lines.append(f"%c{k} = fcmp {PRED[SWAP[k]]} {ty} {rhs}, %h{k}")
        else:
            lines.append(f"%c{k} = fcmp {PRED[k]} {ty} %h{k}, {rhs}")
        if branch:
            lines += [
                f"br i1 %c{k}, label %taken{k}, label %merge{k}",
                f"taken{k}:",
                f"br label %merge{k}",
                f"merge{k}:",
                f"%m{k} = phi i32 [ {1 << k}, %taken{k} ], [ 0, %{label} ]",
            ]
            label = f"merge{k}"
        else:
            lines += [f"%z{k} = zext i1 %c{k} to i32", f"%m{k} = shl i32 %z{k}, {k}"]
        lines.append(f"%r{k} = or i32 {prev}, %m{k}")
        prev = f"%r{k}"
    return "\n".join(lines + [f"ret i32 {prev}", "}"])


def emit():
    cases, ir, header = [], [], []
    for f, ty in TYPES.items():
        start = len(cases)
        for n in (2, 3):
            args = ", ".join([ty] * n)
            symbol = "hypot" + ("3" if n == 3 else "") + ("f" if f == 23 else "")
            ir.append(
                f'declare {ty} @{symbol}({args}) nounwind willreturn memory(none) "as-if-math"="rne-v1"'
            )
        args = ", ".join([ty] * 4)
        for n, t, branch in probes(f):
            i = len(cases)
            cases.append((f, n, t, branch))
            ir.append(source(f, i, n, t, branch))
            header.append(f"extern unsigned probe_{i}({args});")
        names = ", ".join(f"probe_{i}" for i in range(start, len(cases)))
        header.append(
            f"static unsigned (*const checks{32 if f == 23 else 64}[])({args})={{{names}}};"
        )
    (BUILD / "hypot-probes.h").write_text("\n".join(header) + "\n")
    (BUILD / "in.ll").write_text("\n".join(ir) + "\n")
    after = subprocess.run(
        [
            "opt",
            "-load-pass-plugin=build/AsIf.so",
            "-passes=as-if-hypot",
            "-verify-each",
            "-S",
            BUILD / "in.ll",
            "-o",
            "-",
        ],
        capture_output=True,
        text=True,
        check=True,
    ).stdout
    bodies = re.findall(r"define i32 @probe_\d+\([^\n]*?\{(.*?)\n\}", after, re.DOTALL)
    for (f, n, _, branch), body in zip(cases, bodies, strict=True):
        if "asif." not in body or " = fcmp " not in body:
            raise ValueError("no rewrite")
        if f == 23 and n == 2 and "call float @hypotf(" in body:
            raise ValueError("unexpected binary32 fallback")
        if (f == 52 or n == 3 or branch) and body.count("br i1 %asif.amb") != 8:
            raise ValueError("missing slow arm")
    # Bind retained calls privately before generic optimization so LLVM
    # cannot treat them as the system libm or run a different libcall fold.
    (BUILD / "pass.ll").write_text(after.replace("@hypot", "@ref_hypot"))
    return cases


def points(f, n, t):
    sign, inf, one = limits(f)
    pos = [
        0,
        1,
        2,
        (1 << f) - 1,
        1 << f,
        one - 1,
        one,
        one + 1,
        inf - 1,
        inf,
        inf + 1,
        inf + (1 << (f - 1)),
    ]
    axis = pos + [v | sign for v in pos]
    for x, y in itertools.product(axis, repeat=2):
        for z in [0, one, inf, inf + 1] if n == 3 else [0]:
            yield x, y, z
    if n == 3 and f == 23 and t == one:
        # The old widened sqrt narrowed to exactly 1. The correct
        # binary32 result is one word below, independent of operand order.
        triple = (0x3F7FFFFF, 0x397FFFFF, 0x338F1BBC)
        if norm(*triple) != one - 1:
            raise ValueError("3D double rounding reference")
        yield from itertools.permutations(triple)
    if t is None and f == 23:
        for x, y in hard_pairs():
            yield x, y, 0
    if t is not None:
        for delta, k in itertools.product(range(-4, 5), range(1, 2 * f + 3)):
            x = t + delta
            if 0 <= x < inf:
                y = max(t - (k << f), 1)
                yield x, y, 0
                yield y, x, y if n == 3 else 0
    for i in range(4096):
        rnd = hashlib.sha256(f"hypot-ir/{f}/{i}".encode()).digest()
        x, y, z = struct.unpack_from("<III" if f == 23 else "<QQQ", rnd)
        yield x, y, z if n == 3 else 0


def mask(f, h, t):
    sign, inf, _ = limits(f)
    a = t % sign
    if h > inf or a > inf:
        return 0xF0
    # The result is nonnegative. Negative zero compares equal to zero.
    c = -a if t >= sign else a
    ordered = (h < c) | ((h <= c) << 1) | ((h > c) << 2) | ((h >= c) << 3)
    return ordered * 17


def generate(cases):
    d = hashlib.sha256()
    count = 0
    with (BUILD / "inputs").open("wb") as out:
        for i, (f, n, t, _) in enumerate(cases):
            sign, inf, one = limits(f)
            for j, (x, y, z) in enumerate(points(f, n, t)):
                h = norm(x, y, z, fraction=f)
                extra = [0, 1, sign, one | sign, one, inf - 1, inf, inf + 1, sign | inf]
                thresholds = (
                    [t]
                    if t is not None
                    else [max(0, h - 1), h, h + 1, extra[j % len(extra)]]
                )
                for c in thresholds:
                    record = f"{i} {x:x} {y:x} {z:x} {c:x} {mask(f, h, c):x}\n".encode()
                    out.write(record)
                    d.update(record)
                    count += 1
        out.write(f"4294967295 {count}\n".encode())
    if count != 407970 or d.hexdigest() != (
        "842c90b85cb629affe238c52324916e3a6b01e98fc5b7ddf8351c5f63d12d6e4"
    ):
        raise ValueError("changed preimage grid or oracle bits")
    print("masks", count, d.hexdigest(), flush=True)
    return count


def main():
    BUILD.mkdir(parents=True, exist_ok=True)
    cases = emit()
    count = generate(cases)
    libs = subprocess.check_output(
        ["pkg-config", "--cflags", "--libs", "mpfr"], text=True
    ).split()
    for level in ("O0", "O3"):
        bc = BUILD / f"out-{level}.bc"
        obj = bc.with_suffix(".o")
        exe = bc.with_suffix("")
        subprocess.run(
            [
                "opt",
                f"-passes=default<{level}>",
                "-verify-each",
                BUILD / "pass.ll",
                "-o",
                bc,
            ],
            check=True,
        )
        subprocess.run(
            [
                "llc",
                f"-{level}",
                "-filetype=obj",
                "-relocation-model=pic",
                bc,
                "-o",
                obj,
            ],
            check=True,
        )
        subprocess.run(
            [
                "clang",
                "-O2",
                "-std=c11",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-ffp-contract=off",
                "-fno-fast-math",
                "-fno-lto",
                f"-I{BUILD}",
                "tests/oracle/hypot_ir.c",
                "tests/oracle/hypot_ref.c",
                obj,
                *libs,
                "-lm",
                "-o",
                exe,
            ],
            check=True,
        )
        data = (BUILD / "inputs").read_bytes()
        result = subprocess.run([exe], input=data, check=True, stdout=subprocess.PIPE)
        if result.stdout != f"checked {count} masks\n".encode():
            raise ValueError("missing norm observations")
        first = data.split(b"\n", 1)[0]
        fields, word = first.rsplit(b" ", 1)
        corrupt = fields + f" {int(word, 16) ^ 1:x}\n4294967295 1\n".encode()
        for bad in (b"", first + b"\n", data + b"0", corrupt):
            run = subprocess.run([exe], input=bad, check=False, capture_output=True)
            if run.returncode not in (1, 2) or (
                bad == corrupt and b"probe=0" not in run.stdout
            ):
                raise ValueError(f"unchecked input mutation at {level}")
        print(level, "passed", flush=True)


if __name__ == "__main__":
    main()
