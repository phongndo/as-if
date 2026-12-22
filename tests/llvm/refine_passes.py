"""Ask Alive2 about the folds that refine.py does not cover.

Comparison chains, x / (y - x), the fused quotient and root tests, and BF16 FMA in
binary32. The sources come from the generators of the Lean checks. The options, the
verdicts and their meaning are those of refine.py. See docs/refinement.md.

Alive2 lets an operation return any NaN, and the BF16 passes rely on x86 returning
only quieted inputs or the default NaN. Their value queries therefore assume finite
inputs, whose fused result is never NaN.

A `poison` query asks only whether the output can be poison, for all inputs, even
poison ones. It contains no arithmetic.

A refinement holds at each input, so a counterexample at one input refutes the pass.
The planted defects that no solver finds within its limit are asked again at a fixed
input, next to the pass output without the defect, which must be proved there.
"""

import re
from dataclasses import dataclass, replace

import chains
import difference
import odd
import refine
import up_inverse
from roots import FORMATS, PREDS

HALF, _, FLOAT, DOUBLE = FORMATS
OEQ, OGT, OGE, OLT, ONE, ULT, ULE = 1, 2, 3, 4, 6, 12, 13


@dataclass(frozen=True)
class Case:
    """The names of the fields are those that refine.report reads."""

    fold: str
    ty: str
    what: str
    source: str
    shape: str = "scalar"
    # A name, a pattern in the pass output and its replacement
    planted: tuple = ()
    # The words of the inputs of a `witness` query
    inputs: tuple = ()

    @property
    def defect(self):
        return self.planted[0] if self.planted else ""

    @property
    def name(self):
        words = " ".join(map("=".join, self.inputs))
        parts = self.fold, self.ty, self.what, words, self.shape, self.defect
        return " ".join(filter(None, parts))


def poison(ir):
    """Is the result ever poison? Clearing it leaves its poison and no arithmetic."""
    found = re.search(r"^define (.+) @f\(", ir, re.MULTILINE)
    if not found:
        raise ValueError("no function\n" + ir)
    result, word = re.escape(found[1]), found[1].replace("bfloat", "i16")
    after = refine.once(f"define {result} @f", f"define {word} @f", ir)
    after = refine.once(
        rf"  ret {result} (%\S+)\n",
        rf"  %out.word = bitcast {found[1]} \1 to {word}\n"
        rf"  %out.clear = and {word} %out.word, zeroinitializer\n"
        rf"  ret {word} %out.clear\n",
        after,
    )
    head, body = after.split("{\n", 1)
    tail = body.split("\n}\n", 1)[1]
    before = f"{head}{{\n  ret {word} zeroinitializer\n}}\n{tail}"
    return before, after


def at(inputs, ir):
    """Replace the inputs by constants."""
    head, body = ir.split("{\n", 1)
    for name, word in inputs:
        body = re.sub(rf"%{name}(?![\w.])", f"f0x{word}", body)
    return head + "{\n" + body


STRICT = ("strict", r"fcmp ole", "fcmp olt")
INCLUSIVE = ("inclusive", r"fcmp ogt", "fcmp oge")
UNFROZEN = ("unfrozen", "", "")
NNAN = ("nnan", r"fcmp (o\w\w)", r"fcmp nnan \1")
# Lose the guard which rejects x < 0.
NEGATIVE = ("negative", r"fcmp oge (\w+ %\S+), 0\.0+e\+00", r"fcmp ord \1, 0.0")
# At x = y the difference is +0 and the quotient is infinite.
REVERSE = ("reverse", r"(%asif\.reverse = fcmp) ogt", r"\1 oge")
COEFFICIENT = ("coefficient", r"3\.0+e\+00", "2.000000e+00")


def chain(f, ops, y, p):
    # The pass declines BF16 values that it would have to freeze.
    noundef = " noundef" if f.ty == "bfloat" else ""
    body = "\n".join(chains.body(f, ops, y, p, False))
    return f"""define i1 @f({f.ty}{noundef} %x) {{
{body}
}}
declare {f.ty} @llvm.sqrt.{f.suffix}({f.ty})
declare {f.ty} @llvm.fma.{f.suffix}({f.ty}, {f.ty}, {f.ty})
"""


def loop(f, ops, y, p):
    *arithmetic, compare, _ = chains.body(f, ops, y, p, False)
    declarations = chain(f, ops, y, p).split("}\n", 1)[1]
    return refine.loop(f"{f.ty} %x", "\n".join(arithmetic), compare) + declarations


def cuts():
    for f in FORMATS:
        for j, (ops, y) in enumerate(chains.cases(f)):
            steps = "-".join(op[0] for op in ops)
            for p in (OEQ, OLT, ONE, ULE):
                what = f"{j} {steps} {PREDS[p]}"
                yield Case("as-if-cuts", f.ty, what, chain(f, ops, y, p))
    # sqrt(x / 320) < 0.01, and == a value that no finite root reaches
    ops, y = next(chains.cases(FLOAT))
    source = chain(FLOAT, ops, y, OLT)
    yield Case("as-if-cuts", "float", "0 div-root olt", source, planted=STRICT)
    source = chain(FLOAT, ops, 0x7F000000, OEQ)
    yield Case("as-if-cuts", "float", "div-root oeq wide", source)
    yield Case("as-if-cuts", "float", "div-root oeq wide", source, planted=UNFROZEN)
    for f in (HALF, FLOAT):
        for j, (ops, y) in zip(range(3), chains.cases(f)):
            steps = "-".join(op[0] for op in ops)
            for p in (OEQ, OLT):
                what, source = f"{j} {steps} {PREDS[p]}", loop(f, ops, y, p)
                yield Case("as-if-cuts", f.ty, what, source, "both iterations")
        ops, y = next(chains.cases(f))
        source = loop(f, ops, y, OLT)
        yield Case(
            "as-if-cuts", f.ty, "0 div-root olt", source, "both iterations", STRICT
        )


def quotient_difference():
    fold = "as-if-divide-difference"
    for f in (FLOAT, DOUBLE):
        for u in difference.thresholds(f):
            for inc, p in ((0, OGT), (1, OGE), (0, ULE), (1, ULT)):
                source = difference.source("f", f, u + inc, p)
                yield Case(fold, f.ty, f"{u + inc:x} {PREDS[p]}", source)
    for u in difference.promoted(FLOAT):
        source = difference.source("f", FLOAT, u, OGT, ext=True)
        yield Case(fold, "float", f"{u:x} ogt", source, "extended")
    half = difference.source("f", FLOAT, 0x3F000000, OGT)
    for planted in (COEFFICIENT, REVERSE):
        yield Case(fold, "float", "3f000000 ogt", half, planted=planted)


def fused():
    for fold in ("as-if-divide-fma", "as-if-divide-bits"):
        for ty in ("float", "double"):
            for c in ("0.3", "2"):
                for pred in ("ogt", "oge", "ult", "ule"):
                    source = refine.source(refine.Query("divide", ty, pred, c))
                    yield Case(fold, ty, f"{c} {pred}", source)
        # 0 / 0 is NaN, and both sides of the new comparison are 0.
        source = refine.source(refine.Query("divide", "float", "ogt", "0.3"))
        yield Case(fold, "float", "0.3 ogt", source, planted=INCLUSIVE)
    for f in (FLOAT, DOUBLE):
        for pred in ("olt", "ogt", "ole", "oge", "ult", "uge"):
            source = f"""define i1 @f({f.ty} %x, {f.ty} %y) {{
  %q = call {f.ty} @llvm.sqrt.{f.suffix}({f.ty} %x)
  %r = fcmp {pred} {f.ty} %q, %y
  ret i1 %r
}}
declare {f.ty} @llvm.sqrt.{f.suffix}({f.ty})
"""
            yield Case("as-if-fma", f.ty, pred, source)
            if pred == "olt":
                yield Case("as-if-fma", f.ty, pred, source, planted=NEGATIVE)


def undefined():
    """The poison question for each pass that Lean equates with its source.

    These passes freeze each input once and read only the frozen value, which the
    reflection tests require. An undef input is then one defined choice.
    """
    whole = [q for q in [*quotient_difference(), *fused()] if not q.planted]
    for q in whole:
        yield replace(q, shape="poison")
    for fold in dict.fromkeys(q.fold for q in whole):
        q = next(q for q in whole if q.fold == fold)
        yield replace(q, shape="poison", planted=NNAN)
        yield replace(q, shape="poison", planted=UNFROZEN)


def header(result, params):
    features = f'"target-features"="{odd.FEATURES}"'
    return f"{odd.LAYOUT}\n{odd.TRIPLE}\ndefine {result} @f({params}) {features} {{\n"


def finite(names):
    """Undefined behavior unless every named BF16 input is finite."""
    params = ", ".join(f"bfloat noundef %{v}" for v in names)
    lines = [
        line
        for v in names
        for line in (
            f"  %{v}.word = bitcast bfloat %{v} to i16",
            f"  %{v}.size = and i16 %{v}.word, 32767",
            f"  %{v}.finite = icmp ult i16 %{v}.size, 32640",
            f"  call void @llvm.assume(i1 %{v}.finite)",
        )
    ]
    return params, "\n".join(lines)


def scalar_fma():
    params, assume = finite("abc")
    return f"""{header("bfloat", params)}{assume}
  %r = call bfloat @llvm.fma.bf16(bfloat %a, bfloat %b, bfloat %c)
  ret bfloat %r
}}
declare void @llvm.assume(i1)
declare bfloat @llvm.fma.bf16(bfloat, bfloat, bfloat)
"""


def pair_fma():
    """The first two of eight lanes, which the packed pass joins in one word."""
    params, assume = finite([v + i for v in "abc" for i in "01"])
    t = "<8 x bfloat>"
    fill = "\n".join(
        f"  %{v}.low = insertelement {t} zeroinitializer, bfloat %{v}0, i64 0\n"
        f"  %{v} = insertelement {t} %{v}.low, bfloat %{v}1, i64 1"
        for v in "abc"
    )
    return f"""{header("<2 x bfloat>", params)}{assume}
{fill}
  %all = call {t} @llvm.fma.v8bf16({t} %a, {t} %b, {t} %c)
  %r = shufflevector {t} %all, {t} poison, <2 x i32> <i32 0, i32 1>
  ret <2 x bfloat> %r
}}
declare void @llvm.assume(i1)
declare {t} @llvm.fma.v8bf16({t}, {t}, {t})
"""


def lanes_fma(n):
    t = f"<{n} x bfloat>"
    params = ", ".join(f"{t} %{v}" for v in "abc")
    return f"""{header(t, params)}  %r = call {t} @llvm.fma.v{n}bf16({params})
  ret {t} %r
}}
declare {t} @llvm.fma.v{n}bf16({t}, {t}, {t})
"""


def bf16():
    for fold in ("as-if-bfone", "as-if-bfpack"):
        yield Case(fold, "bfloat", "finite", scalar_fma())
        lanes = Case(fold, "bfloat", "eight lanes", lanes_fma(8), "poison")
        yield lanes
        yield replace(lanes, planted=UNFROZEN)
    yield Case("as-if-bfpack", "bfloat", "finite", pair_fma(), "pair")
    for name, old, new in (
        ("gap", r"(add i32 \S+), 134217728\b", r"\1, 125829120"),
        ("bias", r"(add i32 \S+), 32767\b", r"\1, 32768"),
    ):
        source = scalar_fma()
        yield Case("as-if-bfone", "bfloat", "finite", source, planted=(name, old, new))
    planted = ("gap", r"\(i16 2047\)", "(i16 1919)")
    yield Case("as-if-bfpack", "bfloat", "finite", pair_fma(), "pair", planted)


WITNESS = {
    # 2 / (5 - 2) > 1/2
    ("as-if-divide-difference", "float", "coefficient"): "x=40000000 y=40A00000",
    ("as-if-divide-difference", "float", "reverse"): "x=3F800000 y=3F800000",
    # 0 / 0 is not above anything.
    ("as-if-divide-fma", "float", "inclusive"): "x=00000000 y=00000000",
    ("as-if-divide-bits", "float", "inclusive"): "x=00000000 y=00000000",
    # The root of -1 is not below 1.
    ("as-if-fma", "float", "negative"): "x=BF800000 y=3F800000",
    ("as-if-fma", "double", "negative"): "x=BFF0000000000000 y=3FF0000000000000",
    # The product is 2^-14 below a tie and c is 2^-14, so the sum is exactly a tie.
    ("as-if-bfone", "bfloat", "gap"): "a=3F81 b=3FFF c=3880",
    (
        "as-if-bfpack",
        "bfloat",
        "gap",
    ): "a0=3F81 a1=0000 b0=3FFF b1=0000 c0=3880 c1=0000",
}


def witnesses():
    hard = {}
    for q in [*quotient_difference(), *fused(), *bf16()]:
        if text := WITNESS.get((q.fold, q.ty, q.defect)):
            inputs = tuple(tuple(v.split("=")) for v in text.split())
            hard[q.fold, q.ty, q.defect] = q = replace(
                q, shape="witness", inputs=inputs
            )
            yield replace(q, planted=())
            yield q
    if set(hard) != set(WITNESS):
        raise ValueError("a witness has no defect")


def ask(q, seconds, folder, solver):
    # Numbered values would not survive the removal of an instruction.
    before = refine.transform(q.source, "instnamer")
    ir = refine.transform(q.source, f"{q.fold},instnamer")
    if ir == before:
        raise ValueError(f"the pass declined {q.name}")
    after = ir
    if q.defect == "unfrozen":
        after = refine.drop_freeze(ir)
    elif q.planted:
        after = refine.once(*q.planted[1:], ir)
    if q.shape == "poison":
        before, after = poison(after)
    elif q.shape == "witness":
        before, after = at(q.inputs, before), at(q.inputs, after)
    options = refine.UNROLL if q.shape == "both iterations" else ()
    return refine.settle(q.name, before, after, seconds, folder, solver, options)


def inverse():
    """Alive2 has no model of the x86 intrinsics, so even one input must stay unknown."""
    source = up_inverse.HEADER + up_inverse.SOURCE
    four = up_inverse.TY + " splat (float 4.0)"
    source = refine.once(r"(@llvm\.sqrt\.v16f32)\(.* %x\)", rf"\1({four})", source)
    yield Case(
        "as-if-up-inverse", "float", "one over the root of 4", source, "intrinsic"
    )


def queries():
    yield from cuts()
    yield from quotient_difference()
    yield from fused()
    yield from bf16()
    yield from undefined()
    yield from witnesses()
    yield from inverse()


if __name__ == "__main__":
    refine.main(list(queries()), ask, __doc__)
