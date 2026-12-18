"""Reflect scalar and fixed-width quotient decisions from opt into Lean.

The grammar allows only lane-wise operations with the fixture's exact vector
length and scalar types. Splat constants and identical instruction sequences
share proofs. Freeze has no effect on a lane of defined inputs.
"""

from pathlib import Path
import re
import subprocess

from roots import FORMATS, PLUGIN, PREDS, recover_words

WIDE = {"half": (FORMATS[2], "half"), "bfloat": (FORMATS[3], "bfloat"),
        "float": (FORMATS[3], "single")}


def transform(src, passes="as-if-divide"):
    return subprocess.check_output([
        "opt", f"-load-pass-plugin={PLUGIN}", f"-passes={passes}", "-verify-each",
        "-S", "-o", "-", "-"], input=src, text=True)


def cases(f):
    # Emit strict comparisons with c and inclusive comparisons with c+1.
    n = 1 << f.fraction
    one = (f.inf - n) // 2
    yield from (one, one - n, one - 2*n, one - 7*n, n)
    if f.ty == "double":
        return
    yield from (n+1, one-1, one+1, one+n//2, one+n, f.inf-2, f.inf-1)
    if f.ty == "float":
        yield from (0x3e99999a, 0x3f333333, 0x3f733333)


def ty(t, n):
    return f"<{n} x {t}>" if n else t


def fixture(name, f, c, p, swap, n, defined):
    t, result = ty(f.ty, n), ty("i1", n)
    param = t + (" noundef" if defined else "")
    word = f"f0x{c:0{f.width//4}X}"
    val = f"splat ({f.ty} {word})" if n else word
    args = f"{val}, %q" if swap else f"%q, {val}"
    return f"""define {result} @{name}({param} %x, {param} %y) {{
  %q = fdiv {t} %x, %y
  %c = fcmp {PREDS[p]} {t} {args}
  ret {result} %c
}}"""


def parse(f, n, body, words):
    # Integers are BitVecs. Floating data use the semantics' raw Nat words;
    # an input bitcast and its inverse are just a view of the same bits.
    g, extension = WIDE.get(f.ty, (None, None))
    w, t, i = f.width, f.ty, f"i{f.width}"
    env = {"%x": (t, "x"), "%y": (t, "y")}
    lines, widening = [], 0
    constant = None

    def val(k, a):
        actual, v = env[a]
        if k != actual:
            raise ValueError((k, a, actual))
        return v

    def literal(k, a):
        if not n:
            return a
        m = re.fullmatch(rf"splat \({k} (\S+)\)", a)
        if not m:
            raise ValueError(a)
        return m[1]

    def op(s):
        nonlocal widening, constant
        # Tokenize vector types only if the width matches the signature.
        if n:
            if re.search(r"(?<!<)\b(?:float|half|bfloat|double|i\d+) %", s):
                raise ValueError(s)
            s = re.sub(rf"<{n} x (\w+)>", r"\1", s)
        if m := re.fullmatch(r"bitcast (\w+) (%[\w.]+) to (\w+)", s):
            if {m[1], m[3]} == {t, i}:
                return m[3], val(m[1], m[2])
        if m := re.fullmatch(rf"freeze {i} (%[\w.]+)", s):
            return i, val(i, m[1])
        if m := re.fullmatch(rf"and {i} (%[\w.]+), (.*)", s):
            mask = int(literal(i, m[2])) % (1 << w)
            return i, f"{val(i, m[1])} &&& (BitVec.ofNat {w} {mask})"
        if m := re.fullmatch(rf"xor {i} (%[\w.]+), (%[\w.]+)", s):
            return i, f"{val(i, m[1])} ^^^ {val(i, m[2])}"
        if m := re.fullmatch(rf"fpext {t} (%[\w.]+) to (\w+)", s):
            if g and g.ty == m[2] and widening < 2:
                widening += 1
                return m[2], (f"Odd.widen Division.{extension}.toExtension n{widening} "
                              f"{val(t, m[1])}.toNat")
        if m := re.fullmatch(r"fmul (\w+) (%[\w.]+), (.*)", s):
            fmt = g if widening else f
            if constant is None and m[1] == fmt.ty:
                c = literal(fmt.ty, m[3])
                constant = words[fmt, c]
                v = val(fmt.ty, m[2]) + ("" if widening else ".toNat")
                return fmt.ty, f"Division.mul .{fmt.lean} n3 {v} {constant}"
        if m := re.fullmatch(r"fcmp ogt (\w+) (%[\w.]+), (%[\w.]+)", s):
            fmt = g if widening else f
            if m[1] == fmt.ty:
                a, b = val(fmt.ty, m[2]), val(fmt.ty, m[3])
                if not widening:
                    if constant is None:
                        a += ".toNat"
                    b += ".toNat"
                return "i1", f"Division.compare .{fmt.lean} 2 {a} {b}"
        if m := re.fullmatch(r"xor i1 (%[\w.]+), (.*)", s):
            if literal("i1", m[2]) == "true":
                return "i1", f"!{val('i1', m[1])}"
        raise ValueError(s)

    raw = body.strip().splitlines()
    for j, line in enumerate(raw[:-1]):
        var, operation = line.strip().split(" = ")
        if var in env or not re.fullmatch(r"%[\w.]+", var):
            raise ValueError(line)
        key, expr = op(operation)
        env[var] = key, f"v{j}"
        lines.append(f"    let v{j} := {expr}")
    m = re.fullmatch(rf"ret {ty('i1', n)} (%[\w.]+)", raw[-1].strip())
    if not m or widening not in (0, 2):
        raise ValueError(body)
    lines.append(f"    {val('i1', m[1])}")
    return "\n".join(lines), constant, bool(widening)


def statement(f, c, p, inc, inv, swap, expression, constant, wide):
    fmt = f"Format.{f.lean}"
    args = " ".join(str(x).lower() for x in (inc, inv, swap))
    if wide:
        g, ext = WIDE[f.ty]
        cert = f"Boundary Division.{ext} {c} {constant}"
        proof = "wide_correct (by decide) cert hn h1 h2 h3 x y"
        params = (f"(n1 n2 : Nat) (h1 : {g.inf} < n1 % {g.sign}) "
                  f"(h2 : {g.inf} < n2 % {g.sign})")
    else:
        g = f
        one = (f.inf - (1 << f.fraction)) // 2
        k = (one - c) >> f.fraction
        cert = f"Power {fmt} {k} {c} {one if constant is None else constant}"
        proof = "power_correct (by decide) cert hn h3 x y"
        params = ""
    return f"""example (x y : BitVec {f.width}) (nan : Nat) (hn : {f.inf} < nan % {f.sign})
    {params} (n3 : Nat) (h3 : {g.inf} < n3 % {g.sign}) :
    (
{expression}) =
    Division.reference {fmt} {p} {str(swap).lower()}
      (divide {fmt} nan x.toNat y.toNat) {c+inc} := by
  have cert : {cert} := by constructor <;> decide +kernel
  exact verified cert.finite {args} ({proof})"""


def refusals():
    f = FORMATS[2]
    base = fixture("base", f, 0x3f000000, 2, False, 0, False)
    vec = fixture("vec", f, 0x3f000000, 2, False, 2, False)
    cases = [
        base.replace("fdiv", "fdiv arcp"), base.replace("fcmp", "fcmp nsz"),
        base.replace(") {", ") strictfp {"),
        base.replace(") {", ") denormal_fpenv(preservesign) {"),
        base.replace(") {", ") denormal_fpenv(dynamic) {"),
        base.replace("%x, %y\n", "%x, %y, !fpmath !0\n") + "\n!0 = !{float 1.0}",
        base.replace("ret i1 %c", "%a = fcmp ord float %q, %x\n  ret i1 %c"),
        base.replace("f0x3F000000", "%y"),
        vec.replace("<2 x", "<vscale x 2 x"),
        vec.replace("splat (float f0x3F000000)", "<float 0.5, float 1.0>"),
        vec.replace("splat (float f0x3F000000)", "<float 0.5, float poison>"),
        fixture("other", FORMATS[3], 0x3ff8000000000000, 2, False, 0, True),
        fixture("other", f, 0x3e99999a, 2, False, 0, True).replace(
            ") {", ") denormal_fpenv(preservesign, float: ieee) {"),
        fixture("other", FORMATS[0], 0x3801, 2, False, 0, True).replace(
            ") {", ") denormal_fpenv(ieee, float: preservesign) {"),
    ]
    for c in (0, 1, 0x7fffff, f.sign, 0xbf800000, f.inf, f.inf + 1):
        cases.append(fixture("other", f, c, 2, False, 0, True))
    cases.append(fixture("other", f, 0x800000, 3, False, 0, True))
    for p in (1, 4, 5, 6, 7, 8, 9, 10, 11, 14):
        cases.append(fixture("other", f, 0x3f000000, p, False, 0, True))
    for fn in cases:
        if transform(fn) != transform(fn, "no-op-function"):
            raise ValueError(f"changed refused case:\n{fn}")
    return len(cases)


def main():
    specs, src = {}, []
    for f in FORMATS:
        for j, c in enumerate(cases(f)):
            for inc in (False, True):
                for inv in (False, True):
                    for swap in (False, True):
                        p = ((4 if swap else 2) + inc) ^ (15 if inv else 0)
                        for n in (0, 128 // f.width, 512 // f.width):
                            name = f"div_{f.suffix}_{j}_{int(swap)}_{p}_{n}"
                            defined = (j + n + inc + swap) % 2 == 1
                            specs[name] = f, c, p, inc, inv, swap, n, defined
                            src.append(fixture(name, f, c + inc, p, swap, n, defined))
    raw = "\n".join(src) + "\n"
    Path("build/divide-fixture.ll").write_text(raw)
    out = transform(raw)
    Path("build/divide-fixture.after.ll").write_text(out)
    funcs = re.findall(r"^define (.*?) @(\w+)\((.*?)\) \{([^}]*)}", out, re.M)
    if len(funcs) != len(specs) or {fn[1] for fn in funcs} != set(specs):
        raise ValueError("unexpected function set")
    tokens = {}
    for t, k in re.findall(r"fmul (?:<\d+ x )?(\w+)>? %[\w.]+, (?:splat \(\w+ )?([^\s)]+)", out):
        fmt, = [f for f in FORMATS if f.ty == t]
        tokens[fmt, k] = None
    words = recover_words(list(tokens))
    unique, negatives, total = {}, [], 0
    for result, name, params, body in funcs:
        f, c, p, inc, inv, swap, n, defined = specs[name]
        arg = ty(f.ty, n) + (" noundef" if defined else "")
        if (result != ty("i1", n) or params != f"{arg} %x, {arg} %y" or
                body.count(" = freeze ") != int(not defined)):
            raise ValueError(name)
        e = parse(f, n, body, words)
        s = statement(f, c, p, inc, inv, swap, *e)
        unique.setdefault(s, []).append(name)
        total += n or 1
        if f.ty == "float" and n == 0 and p == 2 and not swap:
            if c == 0x3f000000:
                # Ignore the divisor's sign, e.g. at (1, -0).
                wrong = body.replace("-2147483648", "0")
                x, y = 0x3f800000, f.sign
            elif c == 0x3e99999a:
                # Use the widened threshold itself, omitting the half ulp.
                wrong = body.replace("f0x3FD3333350000000", "f0x3FD3333340000000")
                x, y = 0x3eaaab47, 0x3f8e3965
            else:
                continue
            if wrong == body:
                raise ValueError("unchanged negative control")
            words.update(recover_words([(FORMATS[3], "f0x3FD3333340000000")]))
            neg = parse(f, n, wrong, words)[0]
            extra = "let n1 := 0x7ff8000000000000\n    let n2 := n1" if e[2] else ""
            negatives.append(f"""example :
    let x := {x}#32
    let y := {y}#32
    {extra}
    let n3 := {0x7fc00000 if c == 0x3f000000 else 0x7ff8000000000000}
    (
{neg}) ≠ Division.compare .binary32 2
        (divide .binary32 0x7fc00000 x.toNat y.toNat) {c} := by decide +kernel""")
    if len(negatives) != 2:
        raise ValueError("missing counterexamples")
    lean = ["import AsIf.Optimizations.DivideCheck", "open AsIf AsIf.Division",
            "set_option exponentiation.threshold 4096"]
    for s, names in unique.items():
        lean.extend(["-- " + ", ".join(names), s])
    file = Path("build/CheckDivide.lean")
    file.write_text("\n".join(lean + negatives) + "\n")
    refused = refusals()
    subprocess.run(["lake", "env", "lean", "-j1", "-DwarningAsError=true", file], check=True)
    print(f"divide: {len(specs)} programs, {total} lanes, {len(unique)} kernel-checked "
          f"expressions, {len(negatives)} counterexamples, {refused} refusals")


if __name__ == "__main__":
    main()
