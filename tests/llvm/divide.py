"""Reflect scalar and fixed-width quotient decisions from opt into Lean.

The grammar allows only lane-wise operations with the fixture's exact vector
length and scalar types. Splat constants and identical instruction sequences
share proofs. Freeze has no effect on a lane of defined inputs.
"""

import re
import subprocess
from dataclasses import dataclass
from pathlib import Path

import comparison
from roots import FORMATS, PLUGIN, PREDS, frozen, recover_words

WIDE = {
    "half": (FORMATS[2], "half"),
    "bfloat": (FORMATS[3], "bfloat"),
    "float": (FORMATS[3], "single"),
}
PASSES = {
    "divide": "as-if-divide",
    "residual": "as-if-divide-fma",
    "mixed": "as-if-divide-bits",
}
PROMOTED = {"promote": "divide", "promote_fma": "residual", "promote_bits": "mixed"}


@dataclass(frozen=True)
class Residual:
    cut: int
    up: int
    neg: int
    down: int | None = None


def transform(src, passes="as-if-divide"):
    return subprocess.check_output(
        [
            "opt",
            f"-load-pass-plugin={PLUGIN}",
            f"-passes={passes}",
            "-verify-each",
            "-S",
            "-o",
            "-",
            "-",
        ],
        input=src,
        text=True,
    )


def cases(f):
    # Emit strict comparisons with c and inclusive comparisons with c+1.
    n = 1 << f.fraction
    one = (f.inf - n) // 2
    yield from (one, one - n, one - 2 * n, one - 7 * n, n)
    if f.ty == "double":
        return
    yield from (n + 1, one - 1, one + 1, one + n // 2, one + n, f.inf - 2, f.inf - 1)
    if f.ty == "float":
        yield from (0x3E99999A, 0x3F333333, 0x3F733333)


def residual_cases(f):
    if f.width < 32:
        return
    n = 1 << f.fraction
    one = (f.inf - n) // 2
    first = (f.fraction + 2) * n
    end = one + (f.fraction + 2) * n
    # k = bias-1, bias-2, interior, 1 and 0, including binade ends.
    yield from (
        first + 1,
        first + n - 1,
        first + n + 1,
        one - n - 1,
        one - n + 1,
        one - 1,
        one + 1,
        one + n // 2,
        one + n,
        end - 2 * n,
        end - n - 1,
        end - n,
        end - 1,
    )
    if f.width == 32:
        yield from (0x3E99999A, 0x3F333333, 0x3F733333)
    else:
        yield from (0x3FD3333333333333, 0x3FE6666666666666, 0x3FEE666666666666)


def promoted_cases(f, residual=False):
    if f.ty != "float":
        return
    # Double predecessor, exact value and both ends of a floor interval.
    yield from (
        0x3810000000000000,
        0x381000001FFFFFFF,
        0x3990000020000001,
        0x3FD3333333333333,
        0x3FD3333340000000,
        0x3FDFFFFFFFFFFFFF,
        0x3FE0000000000000,
        0x3FE0000000000001,
        0x3FE000001FFFFFFF,
        0x3FE0000020000000,
        0x3FE6666666666666,
        0x3FEFFFFFFFFFFFFF,
        0x3FF0000000000000,
        0x3FF000001FFFFFFF,
        0x417FFFFFFFFFFFFF,
    )
    if not residual:
        yield from (0x3810000020000000, 0x47EFFFFFE0000000, 0x47EFFFFFFFFFFFFF)


def floor32(u):
    # Integer bisection over exact values, independent of the pass's shift.
    f, g = FORMATS[2:]
    lo, hi = 0, f.inf
    while lo + 1 < hi:
        t = (lo + hi) // 2
        if f.value(t) << (g.q - f.q) <= g.value(u):
            lo = t
        else:
            hi = t
    return lo


def ty(t, n):
    return f"<{n} x {t}>" if n else t


def fixture(name, f, c, p, swap, n, defined, promoted=False):
    t, result = ty(f.ty, n), ty("i1", n)
    param = t + (" noundef" if defined else "")
    fmt = FORMATS[3] if promoted else f
    cmp_ty = ty(fmt.ty, n)
    word = f"f0x{c:0{fmt.width // 4}X}"
    val = f"splat ({fmt.ty} {word})" if n else word
    args = f"{val}, %q" if swap else f"%q, {val}"
    div = f"%q = fdiv {t} %x, %y"
    if promoted:
        div = f"%d = fdiv {t} %x, %y\n  %q = fpext {t} %d to {cmp_ty}"
    return f"""define {result} @{name}({param} %x, {param} %y) {{
  {div}
  %c = fcmp {PREDS[p]} {cmp_ty} {args}
  ret {result} %c
}}"""


def parse(f, n, body, words, *, split=False):
    # Integers are BitVecs. Floating data use the semantics' raw Nat words;
    # an input bitcast and its inverse are just a view of the same bits.
    g, extension = WIDE.get(f.ty, (None, None))
    w, t, i = f.width, f.ty, f"i{f.width}"
    env = {"%x": (t, "x"), "%y": (t, "y")}
    if split:
        # A second independent freeze in a negative control (frozen.py).
        env["%second"] = i, "z"
    lines, widening = [], 0
    constant = None
    raw_bits = set(env)
    residual = {}

    def val(k, a):
        actual, v = env[a]
        if k != actual:
            raise ValueError((k, a, actual))
        return v

    def literal(k, a):
        if not n:
            return a
        if k == i and a == "zeroinitializer":
            return "0"
        m = re.fullmatch(rf"splat \({k} (\S+)\)", a)
        if not m:
            raise ValueError(a)
        return m[1]

    def word(a):
        return val(t, a) + (".toNat" if a in raw_bits else "")

    def op(s):
        nonlocal widening, constant
        # Tokenize vector types only if the width matches the signature.
        if n:
            if re.search(r"(?<!<)\b(?:float|half|bfloat|double|i\d+) %", s):
                raise ValueError(s)
            s = re.sub(rf"<{n} x (\w+)>", r"\1", s)
        if (m := re.fullmatch(r"bitcast (\w+) (%[\w.]+) to (\w+)", s)) and {
            m[1],
            m[3],
        } == {t, i}:
            return m[3], val(m[1], m[2])
        if m := re.fullmatch(rf"freeze {i} (%[\w.]+)", s):
            return i, val(i, m[1])
        if m := re.fullmatch(rf"and {i} (%[\w.]+), (.*)", s):
            mask = int(literal(i, m[2])) % (1 << w)
            return i, f"{val(i, m[1])} &&& (BitVec.ofNat {w} {mask})"
        if m := re.fullmatch(rf"xor {i} (%[\w.]+), (%[\w.]+)", s):
            return i, f"{val(i, m[1])} ^^^ {val(i, m[2])}"
        if (
            (m := re.fullmatch(rf"icmp ult {i} (%[\w.]+), (.*)", s))
            and not residual
            and not widening
        ):
            cut = int(literal(i, m[2])) % (1 << w)
            residual["cut"] = cut
            return "pred", f"{val(i, m[1])}.toNat < {cut}"
        if m := re.fullmatch(rf"sub {i} (%[\w.]+), (.*)", s):
            delta = int(literal(i, m[2])) % (1 << w)
            return i, f"{val(i, m[1])} - (BitVec.ofNat {w} {delta})"
        if m := re.fullmatch(rf"select i1 (%[\w.]+), {i} (%[\w.]+), {i} (%[\w.]+)", s):
            return i, f"if {val('pred', m[1])} then {val(i, m[2])} else {val(i, m[3])}"
        if m := re.fullmatch(rf"select i1 (%[\w.]+), {t} (%[\w.]+), {t} (%[\w.]+)", s):
            return t, f"if {val('pred', m[1])} then {word(m[2])} else {word(m[3])}"
        if (m := re.fullmatch(rf"select i1 (%[\w.]+), {t} (.*), {t} (.*)", s)) and set(
            residual
        ) == {"cut", "up"}:
            a, b = (words[f, literal(t, m[side])] for side in (2, 3))
            residual["neg"] = a
            return t, f"if {val('pred', m[1])} then {a} else {b}"
        if (
            (m := re.fullmatch(rf"fpext {t} (%[\w.]+) to (\w+)", s))
            and g
            and g.ty == m[2]
            and widening < 2
        ):
            widening += 1
            return m[2], (
                f"Odd.widen Division.{extension}.toExtension n{widening} "
                f"{val(t, m[1])}.toNat"
            )
        if m := re.fullmatch(r"fmul (\w+) (%[\w.]+), (.*)", s):
            fmt = g if widening else f
            assert fmt is not None
            if m[1] == t and set(residual) in ({"cut"}, {"cut", "up"}):
                c = words[f, literal(t, m[3])]
                which = len(residual)
                residual["up" if which == 1 else "down"] = c
                return t, f"Division.mul .{f.lean} n{which} {word(m[2])} {c}"
            if constant is None and m[1] == fmt.ty:
                c = literal(fmt.ty, m[3])
                constant = words[fmt, c]
                v = val(fmt.ty, m[2]) + ("" if widening else ".toNat")
                return fmt.ty, f"Division.mul .{fmt.lean} n3 {v} {constant}"
        suffix = (f"v{n}" if n else "") + f.suffix
        if (
            m := re.fullmatch(
                rf"call {t} @llvm\.fma\.{suffix}\({t} (.*), {t} (%[\w.]+), {t} (%[\w.]+)\)",
                s,
            )
        ) and len(residual) == 3:
            if "down" in residual:
                coeff = words[f, literal(t, m[1])]
                residual["neg"] = coeff
            else:
                coeff = word(m[1])
            read = f"Fused.read .{f.lean}"
            return t, (
                f"Fused.fma .{f.lean} .nearest n3 ({read} {coeff}) "
                f"({read} {word(m[2])}) ({read} {word(m[3])})"
            )
        if m := re.fullmatch(r"fcmp ogt (\w+) (%[\w.]+), (%[\w.]+)", s):
            fmt = g if widening else f
            assert fmt is not None
            if m[1] == fmt.ty:
                a, b = (
                    (val(fmt.ty, m[2]), val(fmt.ty, m[3]))
                    if widening
                    else (word(m[2]), word(m[3]))
                )
                return "i1", f"Division.compare .{fmt.lean} 2 {a} {b}"
        if (m := re.fullmatch(r"xor i1 (%[\w.]+), (.*)", s)) and literal(
            "i1", m[2]
        ) == "true":
            return "i1", f"!{val('i1', m[1])}"
        raise ValueError(s)

    raw = body.strip().splitlines()
    for j, line in enumerate(raw[:-1]):
        var, operation = line.strip().split(" = ")
        if var in env or not re.fullmatch(r"%[\w.]+", var):
            raise ValueError(line)
        key, expr = op(operation)
        if key == t and operation.startswith("bitcast "):
            raw_bits.add(var)
        env[var] = key, f"v{j}"
        lines.append(f"    let v{j} := {expr}")
    m = re.fullmatch(rf"ret {ty('i1', n)} (%[\w.]+)", raw[-1].strip())
    if (
        not m
        or widening not in (0, 2)
        or (
            residual
            and (widening or constant is not None or body.count("@llvm.fma.") != 1)
        )
    ):
        raise ValueError(body)
    lines.append(f"    {val('i1', m[1])}")
    return (
        "\n".join(lines),
        Residual(**residual) if residual else constant,
        bool(widening),
    )


def statement(
    f,
    c,
    p,
    inc,
    inv,
    swap,
    expression,
    constant,
    wide,
    promoted=None,
    *,
    name=None,
    split=None,
):
    fmt = f"Format.{f.lean}"
    args = " ".join(str(x).lower() for x in (inc, inv, swap))
    check = "constructor <;> decide +kernel"
    if isinstance(constant, Residual):
        g = f
        if constant.neg <= f.sign:
            raise ValueError("expected a negative FMA coefficient")
        k = f.q + 2 - (c >> f.fraction)
        down = constant.down
        if down is None:
            # No FP downscale occurs. Supply the auxiliary power of two
            # required by Plan, and check the actual subtraction in Lean.
            down = (f.q + 1 - f.fraction - k) << f.fraction
            proof = "Residual.mixed_correct (by decide) cert hn h1 h3 x y"
            params = f"(n1 : Nat) (h1 : {f.inf} < n1 % {f.sign})"
        else:
            proof = "Residual.selects_correct (by decide) cert hn h1 h2 h3 x y"
            params = (
                f"(n1 n2 : Nat) (h1 : {f.inf} < n1 % {f.sign}) "
                f"(h2 : {f.inf} < n2 % {f.sign})"
            )
        cert = (
            f"Residual.Plan {fmt} {c} {k} {constant.neg - f.sign} "
            f"{constant.up} {down} {constant.cut}"
        )
        check = (
            "constructor <;> first | decide +kernel | constructor <;> decide +kernel"
        )
    elif wide:
        g, ext = WIDE[f.ty]
        cert = f"Boundary Division.{ext} {c} {constant}"
        proof = "wide_correct (by decide) cert hn h1 h2 h3 x y"
        params = (
            f"(n1 n2 : Nat) (h1 : {g.inf} < n1 % {g.sign}) "
            f"(h2 : {g.inf} < n2 % {g.sign})"
        )
    else:
        g = f
        one = (f.inf - (1 << f.fraction)) // 2
        k = (one - c) >> f.fraction
        cert = f"Power {fmt} {k} {c} {one if constant is None else constant}"
        proof = "power_correct (by decide) cert hn h3 x y"
        params = ""
    cmp_fmt, threshold = fmt, c + inc
    src = f"(divide {fmt} nan x.toNat y.toNat)"
    apply = "verified cert.finite"
    if promoted is not None:
        cmp_fmt, threshold = "Format.binary64", promoted + inc
        params += (
            f" (bn : nan < 2^{f.width}) (ext : Nat) "
            f"(he : {FORMATS[3].inf} < ext % {FORMATS[3].sign})"
        )
        src = f"(Odd.widen Division.single.toExtension ext {src})"
        apply = (
            f"Promote.verified (u := {promoted}#64) (x := x) (y := y) (c := {c}) "
            f"(by decide) (by decide) bn he"
        )
    params = f"""(nan : Nat) (hn : {f.inf} < nan % {f.sign})
    {params} (n3 : Nat) (h3 : {g.inf} < n3 % {g.sign})"""
    reference = (
        f"Division.reference {cmp_fmt} {p} {str(swap).lower()} {src} {threshold}"
    )
    original = comparison.statement(
        f.width,
        params,
        expression,
        reference,
        f"""  have cert : {cert} := by {check}
  exact {apply} {args} ({proof})""",
        name=name,
    )
    if split is None:
        return original
    if name is None or not isinstance(constant, Residual) or promoted is not None:
        raise ValueError("expected an unpromoted residual certificate")
    extra = "" if constant.down is None else " n2"
    bound = "" if constant.down is None else " h2"
    sign = f"(BitVec.ofNat {f.width} {f.sign})"
    mag = f"(BitVec.ofNat {f.width} {f.sign - 1})"
    return (
        original
        + f"""

theorem split_{name} {params} :
    Observation.Frozen.Split
      (fun (x y z : BitVec {f.width}) =>
{split})
      (fun x y _ => {reference}) := by
  refine Observation.Frozen.merge ({name} nan hn n1{extra} h1{bound} n3 h3)
    (Observation.Frozen.fields {sign}) (Observation.Frozen.fields_same _) ?_
  intro x y z
  dsimp only
  rw [show {mag} = ~~~{sign} by decide,
    Observation.Frozen.fields_left, Observation.Frozen.fields_right]"""
    )


def ordinary_refusals(residual):
    f = FORMATS[2]
    base = fixture("base", f, 0x3F000000, 2, False, 0, False)
    vec = fixture("vec", f, 0x3F000000, 2, False, 2, False)
    cases = [
        base.replace("fdiv", "fdiv arcp"),
        base.replace("fcmp", "fcmp nsz"),
        base.replace(") {", ") strictfp {"),
        base.replace(") {", ") denormal_fpenv(preservesign) {"),
        base.replace(") {", ") denormal_fpenv(dynamic) {"),
        base.replace("%x, %y\n", "%x, %y, !fpmath !0\n") + "\n!0 = !{float 1.0}",
        base.replace("ret i1 %c", "%a = fcmp ord float %q, %x\n  ret i1 %c"),
        base.replace("f0x3F000000", "%y"),
        vec.replace("<2 x", "<vscale x 2 x"),
        vec.replace("splat (float f0x3F000000)", "<float 0.5, float 1.0>"),
        vec.replace("splat (float f0x3F000000)", "<float 0.5, float poison>"),
    ]
    for c in (0, 1, 0x7FFFFF, f.sign, 0xBF800000, f.inf, f.inf + 1):
        cases.append(fixture("other", f, c, 2, False, 0, True))
    cases.append(fixture("other", f, 0x800000, 3, False, 0, True))
    for p in (1, 4, 5, 6, 7, 8, 9, 10, 11, 14):
        cases.append(fixture("other", f, 0x3F000000, p, False, 0, True))
    if residual:
        for fmt in FORMATS[:2]:
            cases.append(fixture("narrow", fmt, (fmt.inf >> 1) + 1, 2, False, 0, True))
        for fmt in FORMATS[2:]:
            n = 1 << fmt.fraction
            for c in (
                (fmt.fraction + 2) * n - 1,
                (fmt.inf - n) // 2 + (fmt.fraction + 2) * n,
            ):
                cases.append(fixture("limit", fmt, c, 2, False, 0, True))
        cases += [
            base.replace("f0x3F000000", "f0x3E99999A").replace(
                ") {", ") " + attr + " {"
            )
            for attr in ("strictfp", "denormal_fpenv(ieee, float: preservesign)")
        ]
    else:
        cases += [
            fixture("other", FORMATS[3], 0x3FF8000000000000, 2, False, 0, True),
            fixture("other", f, 0x3E99999A, 2, False, 0, True).replace(
                ") {", ") denormal_fpenv(preservesign, float: ieee) {"
            ),
            fixture("other", FORMATS[0], 0x3801, 2, False, 0, True).replace(
                ") {", ") denormal_fpenv(ieee, float: preservesign) {"
            ),
            fixture("other", FORMATS[0], 0x3800, 2, False, 0, True).replace(
                ") {", ") denormal_fpenv(ieee, float: preservesign) {"
            ),
            fixture("other", FORMATS[1], 0x3F80, 2, False, 0, True).replace(
                ") {", ") denormal_fpenv(ieee, float: preservesign) {"
            ),
        ]
    return cases


def promoted_refusals(residual):
    def promote(u=0x3FD3333333333333, p=2, n=0):
        return fixture("promote", FORMATS[2], u, p, False, n, False, True)

    src = promote()
    cases = [
        promote(i)
        for i in (
            0,
            1,
            0x380FFFFFFFFFFFFF,
            0x47F0000000000000,
            0x7FF0000000000000,
            0x7FF0000000000001,
            0xBFE0000000000000,
        )
    ]
    cases += [
        promote(0x3810000000000000, 3),
        promote(0x7FF0000000000000, 3),
        promote(p=1),
        promote(p=4),
        src.replace("fpext", "fpext nnan"),
        src.replace("fdiv", "fdiv fast"),
        src.replace("fcmp", "fcmp nsz"),
        src.replace(") {", ") strictfp {"),
        src.replace(") {", ") denormal_fpenv(ieee, float: preservesign) {"),
        src.replace(") {", ") denormal_fpenv(dynamic, float: ieee) {"),
        src.replace(") {", ") denormal_fpenv(preservesign, float: ieee) {"),
        src.replace("%c =", "%left = fcmp ogt float %d, %x\n  %c ="),
        src.replace("%c =", "%left = fcmp ogt double %q, 0.0\n  %c ="),
        src.replace("float", "half"),
        src.replace("float", "bfloat"),
        src.replace("%x, %y\n", "%x, %y, !fpmath !0\n") + "\n!0 = !{float 1.0}",
        src.replace("to double\n", "to double, !fpmath !0\n") + "\n!0 = !{float 1.0}",
        promote(n=2).replace("<2 x", "<vscale x 2 x"),
        promote(n=2).replace(
            "splat (double f0x3FD3333333333333)", "<double 0.5, double 1.0>"
        ),
        promote(n=2).replace(
            "splat (double f0x3FD3333333333333)", "<double 0.5, double poison>"
        ),
    ]
    if residual:
        cases += [promote(0x3810000020000000), promote(0x47EFFFFFFFFFFFFF)]
    return cases


def refusals(label, promoted=False):
    residual = label != "divide"
    cases = promoted_refusals(residual) if promoted else ordinary_refusals(residual)
    passes = PASSES[label]
    for fn in cases:
        if transform(fn, passes) != transform(fn, "no-op-function"):
            raise ValueError(f"changed refused case:\n{fn}")
    if residual and not promoted:
        # Same cheap power path; the affected sign choice is frozen once.
        for f in FORMATS[2:]:
            for n in (0, 512 // f.width):
                fn = fixture(
                    "power", f, (f.inf - (1 << f.fraction)) // 2, 2, False, n, False
                )
                if transform(fn, passes) != transform(fn):
                    raise ValueError("lost power path")
    return len(cases)


def counterexamples(f, c, body, words, label):
    if label != "divide":
        if c != 0x3E99999A:
            return
        # Always downscale the divisor, always upscale the numerator, and
        # change the FMA coefficient or exponent delta by one step.
        corruptions = [
            ("226492416", "0", 1, 4),
            ("226492416", "2147483647", 0x7E000000, 0x7F000000),
        ]
        if label == "mixed":
            corruptions.append(("218103808", "209715200", c + 1, 0x3F800000))
        else:
            corruptions.append(("f0xCB99999A", "f0xCB99999B", c + 1, 0x3F800000))
            words.update(recover_words([(f, "f0xCB99999B")]))
        nan = 0x7FC00000
    elif c == 0x3F000000:
        # Ignore the divisor's sign, e.g. at (1, -0).
        corruptions = [("-2147483648", "0", 0x3F800000, f.sign)]
        nan = 0x7FC00000
    elif c == 0x3E99999A:
        # Use the widened threshold itself, omitting the half ulp.
        corruptions = [
            ("f0x3FD3333350000000", "f0x3FD3333340000000", 0x3EAAAB47, 0x3F8E3965)
        ]
        words.update(recover_words([(FORMATS[3], "f0x3FD3333340000000")]))
        nan = 0x7FF8000000000000
    else:
        return
    for old, new, x, y in corruptions:
        if body.count(old) != 1:
            raise ValueError("ambiguous negative control")
        neg = parse(f, 0, body.replace(old, new), words)[0]
        extra = f"let n1 := {nan:#x}" if c != 0x3F000000 else ""
        if extra and label != "mixed":
            extra += "\n    let n2 := n1"
        yield f"""example :
    let x := {x}#32
    let y := {y}#32
    {extra}
    let n3 := {nan}
    (
{neg}) ≠ Division.compare .binary32 2
        (divide .binary32 0x7fc00000 x.toNat y.toNat) {c} := by decide +kernel"""


def constants(out):
    tokens = {}
    products = re.findall(
        r"fmul (?:<\d+ x )?(\w+)>? %[\w.]+, (?:splat \(\w+ )?([^\s)]+)", out
    )
    fused = re.findall(
        r"@llvm\.fma\.\w+\((?:<\d+ x )?(\w+)>? (?:splat \(\w+ )?([^\s),]+)", out
    )
    choices = re.findall(
        r"select (?:<\d+ x )?i1>? %[\w.]+, (?:<\d+ x )?(float|double)>? "
        r"(?:splat \(\w+ )?([^\s),]+)\)?, (?:<\d+ x )?\1>? "
        r"(?:splat \(\w+ )?([^\s)]+)",
        out,
    )
    for t, k in products + fused + [(t, x) for t, a, b in choices for x in (a, b)]:
        if k.startswith("%"):
            continue
        (fmt,) = [f for f in FORMATS if f.ty == t]
        tokens[fmt, k] = None
    return recover_words(list(tokens))


def check(stem):
    promoted = stem in PROMOTED
    label = PROMOTED.get(stem, stem)
    residual = label != "divide"
    specs, src = {}, []
    for f in FORMATS:
        values = (
            promoted_cases(f, residual)
            if promoted
            else residual_cases(f)
            if residual
            else cases(f)
        )
        for j, c in enumerate(values):
            for inc in (False, True):
                for inv in (False, True):
                    for swap in (False, True):
                        p = ((4 if swap else 2) + inc) ^ (15 if inv else 0)
                        for n in (0, 128 // f.width, 512 // f.width):
                            name = f"div_{f.suffix}_{j}_{int(swap)}_{p}_{n}"
                            defined = (j + n + inc + swap) % 2 == 1
                            specs[name] = f, c, p, inc, inv, swap, n, defined
                            src.append(
                                fixture(name, f, c + inc, p, swap, n, defined, promoted)
                            )
    raw = "\n".join(src) + "\n"
    Path(f"build/{stem}-fixture.ll").write_text(raw)
    out = transform(raw, PASSES[label])
    Path(f"build/{stem}-fixture.after.ll").write_text(out)
    funcs = re.findall(r"^define (.*?) @(\w+)\((.*?)\) \{([^}]*)}", out, re.MULTILINE)
    if len(funcs) != len(specs) or {fn[1] for fn in funcs} != set(specs):
        raise ValueError("unexpected function set")
    words = constants(out)
    unique, negatives, total = {}, [], 0
    for result, name, params, body in funcs:
        f, c, p, inc, inv, swap, n, defined = specs[name]
        u = c if promoted else None
        if promoted:
            c = floor32(u)
        promoted_power = promoted and c <= 0x3F800000 and (c & 0x7FFFFF) == 0
        use_fma = residual and not promoted_power
        arg = ty(f.ty, n) + (" noundef" if defined else "")
        if (
            result != ty("i1", n)
            or params != f"{arg} %x, {arg} %y"
            or body.count(" = freeze ") != (1 + use_fma) * int(not defined)
            or (use_fma and frozen(body) == defined)
        ):
            raise ValueError(name)
        e = parse(f, n, body, words)
        if use_fma != isinstance(e[1], Residual) or (
            use_fma and (e[1].down is None) != (label == "mixed")
        ):
            raise ValueError("unexpected strategy")
        s = statement(f, c, p, inc, inv, swap, *e, u)
        unique.setdefault(s, []).append(name)
        total += n or 1
        if not promoted and f.ty == "float" and n == 0 and p == 2 and not swap:
            negatives.extend(counterexamples(f, c, body, words, label))
    if promoted:
        # Substituting the nearest threshold for the floor, and taking
        # the predecessor at the wrong width, both change the predicate.
        negatives.extend(
            [
                (
                    "example : Promote.source 0x7fc00000 0x7ff8000000000000 0x40400000 0x41200000 "
                    "0x3fd3333333333333 ≠ gt .binary32 (divide .binary32 0x7fc00000 "
                    "0x40400000 0x41200000) 0x3e99999a := by decide +kernel"
                ),
                (
                    "example : Division.compare .binary64 3 0x3fe0000000000000 0x3fe0000000000001 ≠ "
                    "Division.compare .binary32 3 0x3f000000 0x3f000000 := by decide +kernel"
                ),
            ]
        )
    if len(negatives) != 2 + (residual and not promoted):
        raise ValueError("missing counterexamples")
    lean = [
        "import AsIf.Optimizations.DivideCheck",
        "open AsIf AsIf.Division",
        "set_option exponentiation.threshold 4096",
    ]
    if residual:
        module = "DivideGuard" if label == "mixed" else "DivideResidual"
        lean.insert(0, f"import AsIf.Optimizations.{module}")
    for s, names in unique.items():
        lean.extend(["-- " + ", ".join(names), s])
    file = Path(f"build/Check{stem.title()}.lean")
    file.write_text("\n".join(lean + negatives) + "\n")
    refused = refusals(label, promoted)
    subprocess.run(
        ["lake", "env", "lean", "-j1", "-DwarningAsError=true", file], check=True
    )
    print(
        f"{stem}: {len(specs)} programs, {total} lanes, {len(unique)} kernel-checked "
        f"expressions, {len(negatives)} counterexamples, {refused} refusals"
    )


if __name__ == "__main__":
    for strategy in (*PASSES, *PROMOTED):
        check(strategy)
