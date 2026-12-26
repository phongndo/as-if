"""Reflect the matched subtraction, quotient comparison and its replacement.

The source generator shares x with the subtrahend. Recover each operand,
type, comparison predicate, constant, use of fneg and select in the result.
Defined lanes make freeze the identity. The check does not model poison.
"""

import re
import subprocess
import sys
from pathlib import Path

import comparison
from divide import FORMATS, fixture, floor32, recover_words, transform, ty
from divide_native import build

PASS = "as-if-divide-difference"


def thresholds(f):
    if f.width >= 32:
        n = 1 << f.fraction
        one = (f.inf - n) // 2
        yield from (one - n, one)


def promoted(f):
    if f.ty == "float":
        for u in thresholds(FORMATS[3]):
            yield from (u, u + 1, u + (1 << 28), u + (1 << 29) - 1)


def source(name, f, c, p, swap=False, n=0, defined=False, ext=False):
    t = ty(f.ty, n)
    src = fixture(name, f, c, p, swap, n, defined, ext)
    return src.replace("{\n", f"{{\n  %den = fsub {t} %y, %x\n").replace(
        f"fdiv {t} %x, %y", f"fdiv {t} %x, %den"
    )


def refusals():
    f, d = FORMATS[2:]
    h = 0x3F000000
    base = source("base", f, h, 2)
    vector = source("vec", f, h, 2, n=2)
    ext = source("ext", f, 0x3FE0000000000000, 2, ext=True)
    cases = [
        base.replace("fdiv", "fdiv arcp"),
        base.replace("fcmp", "fcmp nnan"),
        base.replace("fsub", "fsub nsz"),
        base.replace("fsub", "fsub fast"),
        base.replace("fsub", "fadd"),
        base.replace("%y, %x", "%x, %y"),
        base.replace("%y, %x", "%y, %y"),
        base.replace("%x, %den", "%x, %y"),
        base.replace("%x, %den", "%den, %x"),
        base.replace("%x, %den", "%y, %den"),
        base.replace("ret i1 %c", "%more = fcmp ogt float %den, %y\n  ret i1 %c"),
        base.replace("ret i1 %c", "%more = fcmp ogt float %q, %y\n  ret i1 %c"),
        base.replace("f0x3F000000", "%y"),
        base.replace(") {", ") strictfp {"),
        base.replace(") {", ") denormal_fpenv(dynamic) {"),
        base.replace(") {", ") denormal_fpenv(ieee, float: preservesign) {"),
        base.replace("%y, %x\n", "%y, %x, !fpmath !0\n") + "\n!0 = !{float 1.0}",
        base.replace("%x, %den\n", "%x, %den, !fpmath !0\n") + "\n!0 = !{float 1.0}",
        vector.replace("<2 x", "<vscale x 2 x"),
        vector.replace("splat (float f0x3F000000)", "<float 0.5, float 1.0>"),
        vector.replace("splat (float f0x3F000000)", "<float 0.5, float poison>"),
        ext.replace("fpext", "fpext nnan"),
        ext.replace("to double\n", "to double, !fpmath !0\n") + "\n!0 = !{float 1.0}",
        ext.replace(") {", ") denormal_fpenv(ieee, float: preservesign) {"),
        ext.replace(") {", ") denormal_fpenv(preservesign, float: ieee) {"),
        ext.replace("ret i1 %c", "%more = fcmp ogt double %q, 0.0\n  ret i1 %c"),
        ext.replace("ret i1 %c", "%more = fcmp ogt float %d, %y\n  ret i1 %c"),
        source("half", FORMATS[0], 0x3800, 2),
        source("bf16", FORMATS[1], 0x3F00, 2),
        source("wide", d, 0x3FE0000000000000, 2).replace(
            ") {", ") denormal_fpenv(dynamic) {"
        ),
        source("incl", f, h, 3),
        source("incl", f, 0x3F800000, 3),
        source("incl", f, 0x3FE0000000000000, 3, ext=True),
        source("incl", f, 0x3FF0000000000000, 3, ext=True),
    ]
    for op, operands in [("fsub", "%y, float %x"), ("fdiv", "%x, float %den")]:
        name = f"@llvm.experimental.constrained.{op}.f32"
        decl = f"declare float {name}(float, float, metadata, metadata)"
        call = (
            f'call float {name}(float {operands}, metadata !"round.tonearest", '
            'metadata !"fpexcept.ignore")'
        )
        args = operands.replace("float ", "")
        cases.append(decl + "\n" + base.replace(f"{op} float {args}", call))
    for kind in ("fcmp", "fcmps"):
        name = f"@llvm.experimental.constrained.{kind}.f32"
        decl = f"declare i1 {name}(float, float, metadata, metadata)"
        call = (
            f'call i1 {name}(float %q, float 0.5, metadata !"ogt", '
            'metadata !"fpexcept.ignore")'
        )
        cases.append(decl + "\n" + base.replace("fcmp ogt float %q, f0x3F000000", call))
    for c in (
        0,
        1,
        0x3E800000,
        h - 1,
        h + 1,
        0x3F400000,
        0x3F800001,
        0x40000000,
        f.inf,
        f.inf + 1,
        f.sign + h,
    ):
        cases.append(source("other", f, c, 2))
    for c in thresholds(d):
        for u in (c - 1, c + (1 << 29)):
            cases.append(source("other", f, u, 2, ext=True))
    for p in (0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15):
        cases.append(source("other", f, h, p))
    for fn in cases:
        if transform(fn, PASS) != transform(fn, "no-op-function"):
            raise ValueError(f"changed refused case:\n{fn}")
    return len(cases)


def parse(f, n, body, words, defined, *, split=False):
    t, pred = ty(f.ty, n), ty("i1", n)
    name = r"(%[\w.]+)"
    suffix = (f"v{n}" if n else "") + f.suffix
    fmt = f"Format.{f.lean}"
    env = {"%x": (t, "x.toNat"), "%y": (t, "y.toNat")}
    if split:
        # A second independent freeze in a negative control (frozen.py).
        env["%second"] = t, "z.toNat"
    frozen = set()
    out = []
    coefficient = None

    def val(arg, kind=t):
        actual, v = env[arg]
        if actual != kind or (
            arg in ("%x", "%y") and not defined and arg not in frozen
        ):
            raise ValueError(f"wrong type or missing freeze: {arg}")
        return v

    def op(text):
        nonlocal coefficient
        if m := re.fullmatch(rf"freeze {t} {name}", text):
            if defined or m[1] in frozen or m[1] not in ("%x", "%y"):
                raise ValueError(text)
            frozen.add(m[1])
            return t, env.pop(m[1])[1]
        if m := re.fullmatch(rf"fneg {t} {name}", text):
            return t, f"Difference.flip {fmt} {val(m[1])}"
        if m := re.fullmatch(
            rf"call {t} @llvm\.fma\.{suffix}\({t} (.*), {t} {name}, {t} {name}\)", text
        ):
            if coefficient is not None:
                raise ValueError("second FMA")
            token = m[1]
            if n:
                splat = re.fullmatch(rf"splat \({f.ty} (\S+)\)", token)
                if not splat:
                    raise ValueError(token)
                token = splat[1]
            coefficient = words[f, token]
            read = f"Fused.read {fmt}"
            return t, (
                f"Fused.fma {fmt} .nearest n2 ({read} {coefficient}) "
                f"({read} {val(m[2])}) ({read} {val(m[3])})"
            )
        if m := re.fullmatch(rf"fcmp ogt {t} {name}, (\S+)", text):
            right = m[2]
            if right.startswith("%"):
                b = val(right)
            elif n and right == "zeroinitializer":
                b = 0
            elif not n:
                b = words[f, right]
            else:
                raise ValueError(text)
            return pred, f"Division.compare {fmt} 2 {val(m[1])} {b}"
        if m := re.fullmatch(rf"select {pred} {name}, {t} {name}, {t} {name}", text):
            return t, f"if {val(m[1], pred)} then {val(m[2])} else {val(m[3])}"
        if (m := re.fullmatch(rf"xor {pred} {name}, (.*)", text)) and m[2] == (
            "splat (i1 true)" if n else "true"
        ):
            return pred, f"!{val(m[1], pred)}"
        raise ValueError(text)

    lines = body.strip().splitlines()
    for j, raw in enumerate(lines[:-1]):
        var, text = raw.strip().split(" = ")
        if not re.fullmatch(name, var) or var in env or var in frozen:
            raise ValueError(raw)
        kind, expr = op(text)
        env[var] = kind, f"v{j}"
        out.append(f"    let v{j} := {expr}")
    end = re.fullmatch(rf"ret {pred} {name}", lines[-1].strip())
    if not end or coefficient is None or len(frozen) != (0 if defined else 2):
        raise ValueError(body)
    out.append("    " + val(end[1], pred))
    return "\n".join(out), coefficient


def statement(f, u, p, inc, inv, swap, ext, expr, coeff, *, name=None):
    c = floor32(u) if ext else u
    n = 1 << f.fraction
    one = (f.inf - n) // 2
    k = int(c != one)
    args = " ".join(str(b).lower() for b in (inc, inv, swap))
    fmt = f"Format.{f.lean}"
    g = FORMATS[3] if ext else f
    second = "x" if name is None else "z"
    src = f"(divide {fmt} n1 x.toNat (NMS.IoU.sub {fmt} n0 y.toNat {second}.toNat))"
    params = ""
    layout = "single" if f.width == 32 else "double"
    ok = "(.inr rfl)" if k else "(.inl rfl)"
    proof = (
        f"Difference.verified Format.Binary.{layout} {ok} pow coef h0 h1 h2 "
        f"x.isLt y.isLt {args}"
    )
    if ext:
        params = f"\n    (b1 : n1 < 2^32) (n3 : Nat) (h3 : {g.inf} < n3 % {g.sign})"
        src = f"(Odd.widen Division.single.toExtension n3 {src})"
        proof = (
            f"Difference.promoted {ok} pow coef h0 h1 b1 h2 h3 x y {u}#64 "
            f"(by decide) (by decide) {args}"
        )
    return comparison.statement(
        f.width,
        f"""(n0 n1 n2 : Nat)
    (h0 : {f.inf} < n0 % {f.sign}) (h1 : {f.inf} < n1 % {f.sign})
    (h2 : {f.inf} < n2 % {f.sign}){params}""",
        expr,
        f"Division.reference .{g.lean} {p} {str(swap).lower()} {src} {u + inc}",
        f"""  have pow : Power {fmt} {k} {c} {one + k * n} := by constructor <;> decide +kernel
  have coef : Residual.Coefficient {fmt} {2 + k} {coeff} := by constructor <;> decide +kernel
  exact {proof}""",
        name=name,
        repeated=True,
    )


def constants(out):
    fused = re.findall(
        r"@llvm\.fma\.\w+\((?:<\d+ x )?(\w+)>? (?:splat \(\w+ )?([^\s),]+)", out
    )
    zeros = re.findall(r"fcmp ogt (float|double) %[\w.]+, ([^%\s]+)", out)
    tokens = {(f, x): None for t, x in fused + zeros for f in FORMATS if f.ty == t}
    return recover_words(list(tokens))


def check(stem, ext):
    specs, src = {}, []
    for f in FORMATS:
        for j, u in enumerate((promoted if ext else thresholds)(f)):
            for inc in (False, True):
                for inv in (False, True):
                    for swap in (False, True):
                        p = ((4 if swap else 2) + inc) ^ (15 if inv else 0)
                        for n in (0, 128 // f.width, 512 // f.width):
                            name = f"div_{f.suffix}_{j}_{int(swap)}_{p}_{n}"
                            defined = (j + n + inc + swap) % 2 == 1
                            specs[name] = f, u, p, inc, inv, swap, n, defined
                            src.append(
                                source(name, f, u + inc, p, swap, n, defined, ext)
                            )
    raw = "\n".join(src) + "\n"
    Path(f"build/{stem}-fixture.ll").write_text(raw)
    out = transform(raw, PASS)
    Path(f"build/{stem}-fixture.after.ll").write_text(out)
    funcs = re.findall(r"^define (.*?) @(\w+)\((.*?)\) \{([^}]*)}", out, re.MULTILINE)
    if len(funcs) != len(specs) or {fn[1] for fn in funcs} != set(specs):
        raise ValueError("unexpected function set")
    words = constants(out)
    unique, total, negatives = {}, 0, []
    for result, name, params, body in funcs:
        f, u, p, inc, inv, swap, n, defined = specs[name]
        arg = ty(f.ty, n) + (" noundef" if defined else "")
        if result != ty("i1", n) or params != f"{arg} %x, {arg} %y":
            raise ValueError(name)
        e = parse(f, n, body, words, defined)
        s = statement(f, u, p, inc, inv, swap, ext, *e)
        unique.setdefault(s, []).append(name)
        total += n or 1
        if not ext and u == 0x3F000000 and p == 2 and not swap and not n:
            for old, new, x, y in [
                ("3.000000e+00", "2.000000e+00", 0x3F800000, 0x40000000),
                ("%asif.x, %asif.y", "%asif.y, %asif.x", 0x3F800000, 0),
                ("fneg float %asif.y", "fneg float %asif.x", 0x3F800000, 0x40400000),
            ]:
                if body.count(old) != 1:
                    raise ValueError(f"missing mutation: {old} in {body}")
                altered = parse(f, n, body.replace(old, new), words, defined)[0]
                negatives.append(f"""example :
    let x := {x}#32
    let y := {y}#32
    let n2 := 0x7fc00000
    (
{altered}) ≠ Difference.original .binary32 {u} n2 n2 x.toNat y.toNat := by decide +kernel""")
    if not ext and len(negatives) != 3:
        raise ValueError("missing mutations")
    lean = [
        "import AsIf.Optimizations.DivideDifference",
        "open AsIf AsIf.Division",
        "set_option exponentiation.threshold 4096",
    ]
    for s, names in unique.items():
        lean.extend(["-- " + ", ".join(names), s])
    file = Path(f"build/Check{stem.title()}.lean")
    file.write_text("\n".join(lean + negatives) + "\n")
    subprocess.run(
        ["lake", "env", "lean", "-j1", "-DwarningAsError=true", file], check=True
    )
    print(
        f"{stem}: {len(specs)} programs, {total} lanes, {len(unique)} kernel-checked "
        f"expressions, {len(negatives)} mutations distinguished"
    )


if __name__ == "__main__":
    if sys.argv[1:] == ["--native"]:
        build("difference", thresholds)
        build("difference_ext", promoted)
    elif not sys.argv[1:]:
        print(f"difference: {refusals()} refusals")
        check("difference", False)
        check("difference_ext", True)
    else:
        raise SystemExit("usage: difference.py [--native]")
