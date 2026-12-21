"""Reflect defined lanes from the as-if-odd fixtures into Lean.

Reject unsupported IR, missing lanes and cross-lane reads. Share each
proof only between syntactically identical lane expressions. This checks
the plugin output before subsequent target legalization and scheduling.
"""

import re
import subprocess
from pathlib import Path

from roots import PLUGIN

FEATURES = "+avx512f,+fma,+f16c,+avx512bw,+avx512vl,+avx512bf16"
TYPES = {"half": "f16", "bfloat": "bf16"}
TRIPLE = 'target triple = "x86_64-unknown-linux-gnu"'
LAYOUT = (
    'target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-'
    'i64:64-i128:128-f80:128-n8:16:32:64-S128"'
)
ATTRIBUTES = f'attributes #0 = {{ "target-features"="{FEATURES}" }}'


def opt(ir, pipeline="as-if-odd"):
    return subprocess.check_output(
        [
            "opt",
            f"-load-pass-plugin={PLUGIN}",
            f"-passes={pipeline}",
            "-verify-each",
            "-S",
            "-o",
            "-",
            "-",
        ],
        text=True,
        input=ir,
    )


def fixture(t, n, defined):
    ty = f"<{n} x {t}>" if n else t
    op = (f"v{n}" if n else "") + TYPES[t]
    name = f"odd_{op}_{int(defined)}"
    args = ", ".join(f"{ty} %{v}" for v in "abc")
    params = args.replace(" %", " noundef %") if defined else args
    return (
        name,
        f"""define {ty} @{name}({params}) "target-features"="{FEATURES}" {{
  %r = call {ty} @llvm.fma.{op}({args})
  ret {ty} %r
}}""",
    )


def declined(t, n, defined):
    """A freeze of one BF16 lane can flush it, see llvm/Lowering.h."""
    return t == "bfloat" and n == 1 and not defined


def count(ty):
    return int(m[1]) if (m := re.fullmatch(r"v(\d+)\w+", ty)) else 1


def element(ty):
    return re.sub(r"^v\d+", "", ty)


def lanes(body, t, n, defined):
    ty = f"v{n}{t}" if n else t
    inputs = {f"%{v}": (ty, [("input", v, i) for i in range(n or 1)]) for v in "abc"}
    # A potentially undefined operand is available only through its single
    # freeze. Both directed roundings must see the same choice.
    env = inputs.copy() if defined else {}
    pending = {} if defined else inputs.copy()
    used = set()

    def get(k, v):
        if v in ("zeroinitializer", "poison"):
            return [(v,)] * count(k)
        if v not in env:
            raise ValueError(f"unknown or unfrozen operand {v}")
        used.add(v)
        actual, values = env[v]
        if actual != k:
            raise ValueError((k, actual))
        return values

    def parse(op):
        if m := re.fullmatch(r"freeze (\w+) (%[abc])", op):
            if m[1] != ty or m[2] not in pending:
                raise ValueError(op)
            return pending.pop(m[2])
        if m := re.fullmatch(
            r"shufflevector (\w+) (%\w+), \1 (\S+), v(\d+)i32 (.*)", op
        ):
            src = get(m[1], m[2]) + get(m[1], m[3])
            if m[5] == "zeroinitializer":
                idx = [0] * int(m[4])
            elif re.fullmatch(r"<i32 \d+(?:, i32 \d+)*>", m[5]):
                idx = [int(x) for x in re.findall(r"i32 (\d+)", m[5])]
            else:
                raise ValueError(op)
            if len(idx) != int(m[4]) or any(i >= len(src) for i in idx):
                raise ValueError(op)
            return f"v{m[4]}{element(m[1])}", [src[i] for i in idx]
        if m := re.fullmatch(
            r"insertelement v16float zeroinitializer, float (%[\w.]+), i64 0", op
        ):
            return "v16float", get("float", m[1]) + [("zeroinitializer",)] * 15
        if m := re.fullmatch(r"extractelement v16i16 (%\w+), i64 0", op):
            return "i16", get("v16i16", m[1])[:1]
        if m := re.fullmatch(
            r"(fpext|fptrunc|zext|bitcast) (\w+) (%[\w.]+) to (\w+)", op
        ):
            kind, orig, arg, dest = m.groups()
            a, b = element(orig), element(dest)
            if kind == "bitcast" and {a, b} in ({"i16", "bfloat"}, {"i32", "float"}):
                return dest, get(orig, arg)
            if (kind, a, b) in (
                ("fpext", "half", "float"),
                ("fptrunc", "float", "half"),
                ("zext", "i16", "i32"),
            ):
                return dest, [(kind, x) for x in get(orig, arg)]
        if m := re.fullmatch(r"(shl|add|sub|and|icmp eq) (\w+) (%\w+), (.*)", op):
            kind, k, arg, val = m.groups()
            if kind == "icmp eq" and val in ("0", "zeroinitializer"):
                return k.replace("i32", "i1"), [("zero", x) for x in get(k, arg)]
            if kind != "icmp eq" and element(k) in ("i16", "i32"):
                const = re.fullmatch(
                    rf"splat \({element(k)} (\d+)\)" if k.startswith("v") else r"(\d+)",
                    val,
                )
                if const and (kind != "shl" or int(const[1]) < int(element(k)[1:])):
                    return k, [(kind, x, int(const[1])) for x in get(k, arg)]
        if m := re.fullmatch(r"select (\w+) (%\w+), (\w+) (%[\w.]+), \3 (%[\w.]+)", op):
            return m[3], [
                ("if", *row)
                for row in zip(
                    get(m[1], m[2]), get(m[3], m[4]), get(m[3], m[5]), strict=True
                )
            ]
        if (
            m := re.fullmatch(
                r"call (float|v16float) @llvm\.x86\.avx512\.vfmadd\.(f32|ps\.512)"
                r"\(\1 (%\w+), \1 (%\w+), \1 (%\w+), i32 (9|10)\)",
                op,
            )
        ) and (m[1] == "float") == (m[2] == "f32"):
            args = [get(m[1], x) for x in m.group(3, 4, 5)]
            return m[1], [(m[6], *row) for row in zip(*args, strict=True)]
        if m := re.fullmatch(
            r"call v16bfloat @llvm\.x86\.avx512bf16\.cvtneps2bf16\.512"
            r"\(v16float (%\w+)\)",
            op,
        ):
            return "v16bfloat", [("cvt", x) for x in get("v16float", m[1])]
        raise ValueError(op)

    text = re.sub(r"<(\d+) x (\w+)>", r"v\1\2", body)
    *lines, ret = text.strip().splitlines()
    for line in lines:
        var, op = line.strip().split(" = ")
        k, vals = parse(op)
        if var in inputs or var in env or len(vals) != count(k):
            raise ValueError(line)
        env[var] = k, vals
    a, k, v = ret.split()
    if (a, k) != ("ret", ty):
        raise ValueError(ret)
    result = get(k, v)
    if pending or used != set(env):
        raise ValueError("missing input freeze or dead instruction")
    return result


def parse_output(text, specs):
    # The reader binds %a, %b and %c by name. The caller passes them by
    # position, so the entire ordered signature is part of the check.
    if re.findall(r"^target .*$", text, re.MULTILINE) != [LAYOUT, TRIPLE]:
        raise ValueError("unexpected target layout or triple")
    if re.findall(r"^attributes #0 = .*$", text, re.MULTILINE) != [ATTRIBUTES]:
        raise ValueError("unexpected function attributes")
    expected = {}
    for name, (t, n, defined) in specs.items():
        ty = f"<{n} x {t}>" if n else t
        arg = ty + (" noundef" if defined else "")
        params = ", ".join(f"{arg} %{v}" for v in "abc")
        expected[f"define {ty} @{name}({params}) #0 {{"] = name
    funcs = []
    for header, body in re.findall(r"^(define .*)\n([^}]*)^}$", text, re.MULTILINE):
        name = expected.pop(header, None)
        if name is None:
            raise ValueError(f"unexpected signature: {header}")
        funcs.append((name, body, lanes(body, *specs[name])))
    if expected or len(funcs) != len(re.findall(r"^define ", text, re.MULTILINE)):
        raise ValueError("unexpected function set")
    return funcs


def check_mutations(text, specs):
    # Changing only the first signature below changes (1, 2, 3) from
    # 1 * 2 + 3 = 5 to 3 * 2 + 1 = 7. The reflected body was unchanged.
    changes = [
        (
            "@odd_f16_1(half noundef %a, half noundef %b, half noundef %c)",
            "@odd_f16_1(half noundef %c, half noundef %b, half noundef %a)",
        ),
        ("<16 x bfloat> noundef %a", "<16 x bfloat> %a"),
        ("define half @odd_f16_0", "define fastcc half @odd_f16_0"),
        ("half %c) #0 {", "half %c) #1 {"),
        (TRIPLE, TRIPLE.replace("x86_64", "aarch64")),
        (LAYOUT, LAYOUT.replace('"e-', '"E-')),
        (FEATURES, FEATURES.replace("+avx512f", "-avx512f")),
        (ATTRIBUTES, ATTRIBUTES.replace("{ ", "{ denormal_fpenv(preservesign) ")),
        ("freeze half %c", "freeze half %a"),
        ("fpext half %1 to float", "fpext half %a to float"),
        ("<i32 0, i32 1,", "<i32 0, i32 poison,"),
    ]
    for before, after in changes:
        bad = text.replace(before, after, 1)
        if bad == text:
            raise ValueError(f"missing mutation: {before}")
        try:
            parse_output(bad, specs)
        except ValueError:
            continue
        raise ValueError(f"undetected mutation: {before} -> {after}")
    return len(changes)


def reflect(expr, lane):
    names, lines = {}, []

    def rec(e):
        if e in names:
            return names[e]
        op, *arg = e
        if op == "input":
            if arg[1] != lane:
                raise ValueError("cross-lane input")
            return arg[0]
        if op in ("zeroinitializer", "poison"):
            raise ValueError("padding selected")
        x = rec(arg[0])
        if op == "fpext" and x in ("a", "b", "c"):
            v = f"widen half n{x}.toNat {x}.toNat"
        elif op == "fptrunc":
            v = f"shrink half nan.toNat {x}.toNat"
        elif op == "zext":
            v = f"{x}.setWidth 32"
        elif op in ("shl", "and", "sub", "add"):
            sign = {"shl": "<<<", "and": "&&&", "sub": "-", "add": "+"}[op]
            v = f"{x} {sign} {arg[1]}"
        elif op == "zero":
            v = f"{x} == 0"
        elif op == "if":
            v = f"if {x} then {rec(arg[1])} else {rec(arg[2])}"
        elif op in ("9", "10"):
            fn = "fma .binary32 .downward lo" if op == "9" else "fmaUp .binary32 hi"
            args = " ".join(
                f"(read .binary32 {rec(y)}{'' if y[0] == 'fpext' else '.toNat'})"
                for y in arg
            )
            v = f"BitVec.ofNat 32 ({fn}.toNat {args})"
        elif op == "cvt":
            v = f"neBF16 {x}"
        else:
            raise ValueError(e)
        name = f"v{len(names)}"
        names[e] = name
        lines.append(f"    let {name} := {v}")
        return name

    result = rec(expr)
    return "\n".join([*lines, f"    {result}"])


def statement(t, body):
    if t == "half":
        return f"""example (na nb nc lo hi : DWord) (ha : wideNaN na) (hb : wideNaN nb)
    (hc : wideNaN nc) (hl : wideNaN lo) (hu : wideNaN hi) (nan a b c : Word) :
    (
{body}) = fma .binary16 .nearest nan.toNat (read .binary16 a.toNat)
        (read .binary16 b.toNat) (read .binary16 c.toNat) :=
  half_correct ha hb hc hl hu nan a b c"""
    return f"""example (lo hi : DWord) (hl : wideNaN lo) (hu : wideNaN hi) (a b c : Word) :
    ∃ nan : Word, 0x7fc0 ≤ nan.toNat % 0x8000 ∧
    (
{body}).toNat = fma .bfloat16 .nearest nan.toNat (read .bfloat16 a.toNat)
        (read .bfloat16 b.toNat) (read .bfloat16 c.toNat) :=
  bfloat_correct hl hu a b c"""


def negative(t, raw):
    if t == "half":
        # Both roundings downward: exact cancellation returns negative zero.
        wrong = raw.replace("i32 10)", "i32 9)")
        inputs = """let a : Word := 0x3c00
    let b : Word := 0x3c00
    let c : Word := 0xbc00
    let na : DWord := 0x7fc00000
    let nb := na
    let nc := na
    let nan : Word := 0x7e00"""
        suffix, fmt = "", "binary16"
    else:
        # Correcting by 127 instead of 128 changes the smallest subnormal.
        wrong = raw.replace("splat (i16 128)", "splat (i16 127)")
        inputs = """let hi := lo
    let a : Word := 1
    let b : Word := 0x3f80
    let c : Word := 0"""
        suffix, fmt = ".toNat", "bfloat16"
    if raw == wrong:
        raise ValueError("missing negative control")
    return f"""example :
    let lo : DWord := 0x7fc00000
    {inputs}
    let f := Format.{fmt}
    (
{reflect(lanes(wrong, t, 0, False)[0], 0)}){suffix} ≠
    fma f .nearest (f.inf + 1) (read f a.toNat) (read f b.toNat) (read f c.toNat)
    := by decide +kernel"""


def refusals():
    base = fixture("half", 0, False)[1]
    bf = fixture("bfloat", 0, False)[1]
    cases = [
        base.replace(FEATURES, "+fma,+f16c"),
        base.replace(FEATURES, FEATURES + ",-avx512f"),
        base.replace(FEATURES, FEATURES + ",+avx512fp16"),
        base.replace("+f16c,", ""),
        bf.replace(",+avx512bf16", ""),
        bf.replace(",+avx512vl", ""),
        base.replace("call half", "call afn half"),
        base.replace(' "target-features"', ' strictfp "target-features"'),
        base.replace(
            ' "target-features"', ' denormal_fpenv(preservesign) "target-features"'
        ),
        base.replace("half %c)\n", "half %c), !fpmath !0\n") + "\n!0 = !{float 1.0}",
        base.replace("half %c)\n", 'half %c) [ "deopt"(i32 1) ]\n'),
        base.replace("half", "float").replace("f16(", "f32("),
        fixture("half", 17, False)[1],
        fixture("bfloat", 128, True)[1],
        fixture("bfloat", 1, False)[1],
        fixture("half", 4, False)[1]
        .replace("<4 x", "<vscale x 4 x")
        .replace("llvm.fma.v4f16", "llvm.fma.nxv4f16"),
    ]
    modules = [TRIPLE + "\n" + fn for fn in cases]
    modules.append('target triple = "aarch64-unknown-linux-gnu"\n' + base)
    for ir in modules:
        if opt(ir) != opt(ir, "verify"):
            raise ValueError(f"refused module changed: {ir}")
    return len(modules)


def main():
    specs, ir = {}, [TRIPLE]
    for t in TYPES:
        for n in (0, *range(1, 17), 32, 64):
            for defined in (False, True):
                if declined(t, n, defined):
                    continue
                name, fn = fixture(t, n, defined)
                specs[name] = t, n, defined
                ir.append(fn)
    src = "\n".join(ir) + "\n"
    Path("build/odd-fixture.ll").write_text(src)
    out = opt(src)
    Path("build/odd-fixture.after.ll").write_text(out)
    funcs = parse_output(out, specs)
    rejected = check_mutations(out, specs)
    lean = [
        "import AsIf.Optimizations.OddBits",
        "open AsIf AsIf.Odd AsIf.Fused AsIf.X86",
    ]
    unique, total, negatives = {}, 0, []
    for name, raw, expressions in funcs:
        t, n, defined = specs[name]
        for i, e in enumerate(expressions):
            s = statement(t, reflect(e, i))
            unique[s] = unique.get(s, 0) + 1
            total += 1
        if not defined and n == 0:
            negatives.append(negative(t, raw))
        if not defined and n == 32:
            wrong = raw.replace("<i32 16, i32 17,", "<i32 17, i32 16,", 1)
            try:
                reflect(lanes(wrong, t, n, defined)[16], 16)
            except ValueError as e:
                if str(e) != "cross-lane input":
                    raise
            else:
                raise ValueError(f"undetected shuffle damage: {name}")
    if len(funcs) != 75 or sorted(unique.values()) != [465, 466] or len(negatives) != 2:
        raise ValueError("unexpected odd fixture coverage")
    for s, n in unique.items():
        lean.append(f"-- {n} identical lanes\n{s}")
    lean.extend(negatives)
    file = Path("build/CheckOdd.lean")
    file.write_text("\n\n".join(lean) + "\n")
    subprocess.run(
        ["lake", "env", "lean", "-j1", "-DwarningAsError=true", file], check=True
    )
    print(
        f"odd: {len(specs)} programs, {total} lanes, {len(unique)} kernel-checked expressions;"
        f" 2 kernel counterexamples, 2 rejected shuffles, {rejected} parser mutations rejected,"
        f" {refusals()} refusals"
    )


if __name__ == "__main__":
    main()
