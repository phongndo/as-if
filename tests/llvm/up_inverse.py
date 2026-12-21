"""Exercise exact selection and instruction order of as-if-up-inverse.

Pin a small positive example down to operands, masks and immediates.
This tests a translation boundary. It does not model machine instructions.
"""

import re
import subprocess
from pathlib import Path

from roots import PLUGIN

TY = "<16 x float>"
ONE = "splat (float 1.000000e+00)"
ATTR = '"target-features"="+avx512f,+fma"'
SOURCE = f"""define {TY} @test({TY} %x) {ATTR} {{
  %y = call {TY} @llvm.sqrt.v16f32({TY} %x)
  %q = fdiv {TY} {ONE}, %y
  ret {TY} %q
}}"""
HEADER = f"""target triple = "x86_64-unknown-linux-gnu"
declare {TY} @llvm.sqrt.v16f32({TY})
declare {TY} @other({TY})
declare {TY} @llvm.experimental.constrained.sqrt.v16f32({TY}, metadata, metadata)
declare {TY} @llvm.experimental.constrained.fdiv.v16f32({TY}, {TY}, metadata, metadata)
!0 = !{{float 1.000000e+00}}
"""


def apply(ir, pipeline="as-if-up-inverse"):
    return subprocess.check_output(
        [
            "opt",
            f"-load-pass-plugin={PLUGIN}",
            f"-passes={pipeline}",
            "-verify-each",
            "-S",
        ],
        text=True,
        input=ir,
    )


def body(ir, name="test"):
    match = re.search(
        rf"^define [^\n]*? @{name}\(.*?\{{\n(.*?)^\}}", ir, re.MULTILINE | re.DOTALL
    )
    if not match:
        raise ValueError(f"missing function {name}")
    return match[1].strip()


def check(text):
    expected = f"""%y = call {TY} @llvm.sqrt.v16f32({TY} %x)
  %1 = freeze {TY} %y
  %asif.seed = call {TY} @llvm.x86.avx512.rcp14.ps.512({TY} %1, {TY} zeroinitializer, i16 -1)
  %2 = fneg {TY} %1
  %3 = call {TY} @llvm.fma.v16f32({TY} %2, {TY} %asif.seed, {TY} {ONE})
  %asif.up = call {TY} @llvm.x86.avx512.vfmadd.ps.512({TY} %asif.seed, {TY} %3, {TY} %asif.seed, i32 10)
  %4 = call {TY} @llvm.fma.v16f32({TY} %2, {TY} %asif.up, {TY} {ONE})
  %asif.reciprocal = call {TY} @llvm.fma.v16f32({TY} %asif.up, {TY} %4, {TY} %asif.up)
  %asif.fixed = call {TY} @llvm.x86.avx512.mask.fixupimm.ps.512({TY} %asif.reciprocal, {TY} %1, <16 x i32> splat (i32 8390161), i32 0, i16 -1, i32 4)
  ret {TY} %asif.fixed"""
    if body(text) != expected:
        raise ValueError(f"unexpected lowering\n{body(text)}")


def excluded():
    for name, attr in (
        ("strict", "strictfp " + ATTR),
        ("implicit", "noimplicitfloat " + ATTR),
        ("default", ""),
        ("conflict", ATTR[:-1] + ',-avx512f"'),
        ("no512", '"target-features"="+avx2,+fma"'),
        ("nofma", '"target-features"="+avx512f"'),
        ("ftz", ATTR + " denormal_fpenv(ieee, float: preservesign)"),
        ("daz", ATTR + " denormal_fpenv(ieee|positivezero)"),
    ):
        yield name, SOURCE.replace(ATTR, attr)
    for flag in ("nnan", "nsz", "reassoc", "contract", "arcp", "afn", "fast"):
        for op in ("call", "fdiv"):
            yield op + flag, SOURCE.replace(op + " ", f"{op} {flag} ")
    yield "interposed", SOURCE.replace("@llvm.sqrt.v16f32", "@other")
    yield "otherden", SOURCE.replace(", %y", ", %x")
    yield "othernum", SOURCE.replace(ONE, "%x")
    yield "negative", SOURCE.replace("1.000000", "-1.000000")
    yield "undefnum", SOURCE.replace(ONE, "undef")
    yield "partialnum", SOURCE.replace(ONE, "<" + "float 1.0, " * 15 + "float poison>")
    yield "accuracy", SOURCE.replace(", %y", ", %y, !fpmath !0")
    yield "rootaccuracy", SOURCE.replace("%x)\n", "%x), !fpmath !0\n")
    yield "bundle", SOURCE.replace("%x)\n", '%x) [ "deopt"(i32 7) ]\n')
    meta = 'metadata !"round.tonearest", metadata !"fpexcept.ignore"'
    yield (
        "constrainedroot",
        SOURCE.replace(
            f"@llvm.sqrt.v16f32({TY} %x)",
            f"@llvm.experimental.constrained.sqrt.v16f32({TY} %x, {meta})",
        ),
    )
    yield (
        "constraineddiv",
        SOURCE.replace(
            f"fdiv {TY} {ONE}, %y",
            f"call {TY} @llvm.experimental.constrained.fdiv.v16f32({TY} {ONE}, {TY} %y, {meta})",
        ),
    )


def loop_checks():
    stock, late = (Path(f"build/up-{arm}.ll").read_text() for arm in ("stock", "late"))
    for name in ("map", "normalize", "force", "chain"):
        before, after = (body(ir, "root_" + name) for ir in (stock, late))
        if name == "chain":
            # Parsing IR may reorder predecessor comments.
            if re.sub(r";.*", "", before) != re.sub(r";.*", "", after):
                raise ValueError("scalar control changed")
            continue
        wide = "fdiv " + TY
        count = before.count(wide)
        if (
            not count
            or wide in after
            or after.count("@llvm.x86.avx512.mask.fixupimm.ps.512") != count
            or after.count("@llvm.x86.avx512.rcp14.ps.512") != count
            or after.count("fdiv ") + count != before.count("fdiv ")
        ):
            raise ValueError(f"incomplete or unintended transformation of {name}")


def main():
    loop_checks()
    ok = apply(HEADER + SOURCE)
    check(ok)
    check(apply(ok))
    for before, after in (
        ("i32 10)", "i32 8)"),
        ("i32 8390161", "i32 8390160"),
        ("i16 -1", "i16 1"),
        ("fneg", "freeze"),
        ("freeze", "fneg"),
        (f"{TY} %4", f"{TY} %3"),
    ):
        changed = ok.replace(before, after)
        apply(changed, "verify")
        try:
            check(changed)
        except ValueError:
            continue
        raise ValueError(f"missed mutation {before}")
    denied = dict(excluded())
    cases = HEADER + "\n".join(
        case.replace("@test(", f"@{key}(") for key, case in denied.items()
    )
    reference = apply(cases, "verify")
    lowered = apply(cases)
    for key in denied:
        if body(reference, key) != body(lowered, key):
            raise ValueError(f"lowered {key}")
    for source in (
        (HEADER + SOURCE).replace("x86_64", "aarch64"),
        (HEADER + SOURCE).replace("16 x float", "8 x float").replace("v16", "v8"),
        (HEADER + SOURCE)
        .replace("16 x float", "vscale x 16 x float")
        .replace("v16", "nxv16"),
    ):
        if body(apply(source)) != body(apply(source, "verify")):
            raise ValueError("wrong target or width")
    shared = SOURCE.replace(
        "ret " + TY + " %q", f"%r = fadd {TY} %y, %q\n  ret {TY} %r"
    )
    result = body(apply(HEADER + shared))
    if f"fadd {TY} %y, %asif.fixed" not in result or result.count("@llvm.sqrt.") != 1:
        raise ValueError("other root consumer lost")
    print("up-inverse selection, operand order and IR mutations passed")


if __name__ == "__main__":
    main()
