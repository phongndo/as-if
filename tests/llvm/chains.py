"""Reflect signed comparison chains. Emit raw-word source operations and
raw-word output comparisons; propose three paths by integer bisection.
Lean checks the domain, both threshold paths and the reflected Boolean.
"""

import re
import subprocess
from pathlib import Path

from roots import FORMATS, PLUGIN, PREDS, parse, recover_words


def cases(f):
    n = 1 << f.fraction
    inf, sign, one = f.inf, f.sign, (f.inf - n) // 2
    three = one + n + n // 2
    window = one + 8 * n + n // 4  # 320
    quiet = sign + inf + n // 2 + 1
    small = {
        "f16": 0x211F,
        "bf16": 0x3C24,
        "f32": 0x3C23D70A,
        "f64": 0x3F847AE147AE147B,
    }[f.suffix]
    root = ("root",)
    yield [("div", window), root], small
    yield [("div", window), root], sign
    yield [("mul", three), ("sub", one)], 0
    yield [("fma", three, sign + one)], 0
    yield [("add", sign + three), root], one + 1
    yield [("add", one), ("mul", one - 1), ("div", small), root], sign + 1
    yield [("sub", inf - 1)], sign + inf
    yield [("fma", 1, sign + n)], sign + 1
    yield [("mul", one - n)], sign + n
    yield [("mul", inf - 1)], inf - 1
    yield [("div", 1)], sign + inf - 1
    yield [("div", inf - 1)], 1
    yield [("div", three)], sign + one + 1
    yield [("sub", sign + n), ("div", three), ("add", 1)], n - 1
    yield [root, ("mul", three), ("sub", one), root], one
    yield [("add", sign), root, ("fma", inf - 1, inf - 1)], inf
    yield [("mul", 1), root], quiet
    yield [("sub", sign + one), ("div", small)], inf + 1
    # Exact product is a midpoint, the addend is small but normal.
    # Widening the FMA to binary32 loses it in both cases; widening to
    # binary64 still loses it for BF16 with a 2^-80 addend.
    if f.suffix == "bf16":
        yield [("fma", 0x3F83, 0x3080)], 0x3FC4
        yield [("fma", 0x3F83, 0x1780)], 0x3FC4
    if f.suffix == "f16":
        yield [("fma", 0x3C03, 0x0400)], 0x6E04


def key(f, b):
    m = b % f.sign
    if m > f.inf:
        return 0
    return f.inf + 1 + (-m if b >= f.sign else m)


def signed(f, k):
    i = k - (f.inf + 1)
    return f.value(i) if i >= 0 else -f.value(-i)


def accepted(f, op, x, k):
    """Does one step at key x have key <= k? Use arithmetic midpoints,
    including the virtual overflow points. No calls to APFloat or libm.
    """
    z, top = f.inf + 1, 2 * f.inf + 1
    if k == top or x == 0:
        return True
    if op[0] == "root":
        if x < z:
            return True
        if k < z or x == top:
            return False
        a = signed(f, x) << (f.q + 2)
        b = (signed(f, k) + signed(f, k + 1)) ** 2
    else:
        if x in (1, top) or k == 0:
            return x <= k
        v = signed(f, x)
        c = signed(f, key(f, op[1]))
        unit = 1 << f.q
        if op[0] == "add":
            num, den = v + c, 1
        elif op[0] == "sub":
            num, den = v - c, 1
        elif op[0] == "div":
            num, den = v * unit, c
        elif op[0] == "mul":
            num, den = v * c, unit
        elif op[0] == "fma":
            num, den = v * c + unit * signed(f, key(f, op[2])), unit
        else:
            raise ValueError(op)
        a = 2 * num
        b = den * (signed(f, k) + signed(f, k + 1))
    return a < b or (a == b and (k - z) % 2 == 0)


def path(f, ops, k):
    ks = []
    for op in reversed(ops):
        lo, hi = 0, 2 * f.inf + 2
        while lo + 1 < hi:
            i = (lo + hi) // 2
            if accepted(f, op, i, k):
                lo = i
            else:
                hi = i
        k = lo
        ks.append(k)
    return list(reversed(ks))


def witness(f, ops, y):
    k = key(f, y)
    return [path(f, ops, i) for i in (0, max(0, k - 1), k)]


def lit(f, b):
    return f"f0x{b:0{f.width // 4}X}"


def body(f, ops, y, p, swap):
    t, x = f.ty, "%x"
    for i, op in enumerate(ops):
        name = op[0]
        if name == "root":
            instr = f"call {t} @llvm.sqrt.{f.suffix}({t} {x})"
        else:
            c = lit(f, op[1])
            a, b = (c, x) if swap and name in ("add", "mul", "fma") else (x, c)
            if name == "fma":
                instr = (
                    f"call {t} @llvm.fma.{f.suffix}({t} {a}, {t} {b}, "
                    f"{t} {lit(f, op[2])})"
                )
            else:
                instr = f"f{name} {t} {a}, {b}"
        x = f"%v{i}"
        yield f"  {x} = {instr}"
    a, b = x, lit(f, y)
    if swap:
        a, b = b, a
        p = (p & 9) | ((p & 2) << 1) | ((p & 4) >> 1)
    yield f"  %r = fcmp {PREDS[p]} {t} {a}, {b}"
    yield "  ret i1 %r"


def lean_op(op):
    args = "".join(f" ⟨{b}, by decide, by decide⟩" for b in op[1:])
    return f".{op[0]}{args}"


def lean_witness(ks):
    return "⟨" + ", ".join(map(str, ks)) + "⟩"


def main():
    ir, proofs, specs = (
        [],
        [
            "import AsIf.Optimizations.ChainCheck",
            "open AsIf AsIf.Chain",
            "set_option exponentiation.threshold 4096",
        ],
        {},
    )
    for f in FORMATS:
        t = f.ty
        ir.extend(
            [
                f"declare {t} @llvm.sqrt.{f.suffix}({t})",
                f"declare {t} @llvm.fma.{f.suffix}({t}, {t}, {t})",
            ]
        )
        for j, (ops, y) in enumerate(cases(f)):
            ident = f"{f.suffix}_{j}"
            fq = "Format." + f.lean
            w = witness(f, ops, y)
            spec = ", ".join(map(lean_op, ops))
            proofs.extend(
                [
                    f"def ops_{ident} : List (Op {fq}) := [{spec}]",
                    f"def proof_{ident} : Witness := {lean_witness(w)}",
                ]
            )
            for p in range(16):
                name = f"chain_{ident}_{p}"
                specs[name] = f, y, p, ident
                # The pass declines BF16 values it would have to freeze.
                defined = " noundef" if t == "bfloat" else ""
                ir.append(f"define i1 @{name}({t}{defined} %x) {{")
                ir.extend(body(f, ops, y, p, (j + p) % 2))
                ir.append("}")
    src = "\n".join(ir) + "\n"
    Path("build/chains.ll").write_text(src)
    out = subprocess.check_output(
        [
            "opt",
            f"-load-pass-plugin={PLUGIN}",
            "-passes=as-if-cuts",
            "-verify-each",
            "-S",
            "-o",
            "-",
            "-",
        ],
        input=src,
        text=True,
    )
    Path("build/chains.after.ll").write_text(out)
    functions = re.findall(
        r"^define i1 @(\w+)\((\w+)(?: noundef)? %x\) \{([^}]*)}", out, re.MULTILINE
    )
    if len(functions) != len(specs) or {a[0] for a in functions} != set(specs):
        raise ValueError("wrong function set")
    tokens = {}
    for name, ty, text in functions:
        f = specs[name][0]
        if ty != f.ty:
            raise ValueError(name)
        for token in re.findall(r"fcmp \w+ \w+ %[\w.]+, (\S+)", text):
            tokens[f, token] = None
    words = recover_words(list(tokens))
    for name, _, text in functions:
        f, y, p, ident = specs[name]
        expr = parse(f, text, words, word_code=True)
        proofs.append(
            f"-- {name}\nexample : verify Format.{f.lean} ops_{ident} {y} {p} "
            f"proof_{ident} {expr} = true := by decide +kernel"
        )
    # Negative controls: the zero threshold has a valid negative interval;
    # a rounded square misses a boundary; a fused and split multiply-add
    # differ at the binary64 word 0x3fd5555555555556.
    f = FORMATS[2]
    ops, y = next(cases(f))
    bad = witness(f, ops, y)
    bad[0][0] += 1
    proofs.extend(
        [
            (
                f"example : verify Format.binary32 ops_f32_0 {y} 2 {lean_witness(bad)} "
                "(.fcmp 2 0x3d03126f) = false := by decide +kernel"
            ),
            (
                "example : verify Format.binary32 ops_f32_1 0 5 proof_f32_1 "
                "(.both (.fcmp 3 0) (.fcmp 5 160)) = false := by decide +kernel"
            ),
            (
                f"example : verify Format.binary32 ops_f32_0 {y} 2 proof_f32_0 "
                "(.fcmp 2 0x3d03126e) = false := by decide +kernel"
            ),
            (
                "example : verify Format.binary64 ops_f64_3 0 2 proof_f64_3 "
                "(.fcmp 2 0x3fd5555555555556) = false := by decide +kernel"
            ),
            (
                "example : verify Format.bfloat16 ops_bf16_19 0x3fc4 2 proof_bf16_19 "
                "(.fcmp 2 0x3fc0) = false := by decide +kernel"
            ),
            (
                "example : verify Format.binary16 ops_f16_18 0x6e04 2 proof_f16_18 "
                "(.fcmp 2 0x6e00) = false := by decide +kernel"
            ),
        ]
    )
    file = Path("build/CheckChains.lean")
    file.write_text("\n".join(proofs) + "\n")
    subprocess.run(
        ["lake", "env", "lean", "-j1", "-DwarningAsError=true", file], check=True
    )
    print(f"opt: {len(specs)} signed chains checked by the kernel; 6 negative controls")


if __name__ == "__main__":
    main()
