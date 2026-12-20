"""Check as-if-bfpack and InstCombine on little-endian pairs of lanes.

In the vector body each i32 represents one pair, and each i16 represents
one selected half of it. Only the two checked bitcast shapes change the
number of lanes. The expression for the selected lane is checked in Lean
for arbitrary pairs, both lane indices and both FMA NaN choices.
"""

import argparse
import re
import subprocess
from pathlib import Path

import bfone
from odd import FEATURES, fixture

WIDTHS = (8, 16, 32, 64)


def packed(raw, length, defined, optimized=False):
    if length not in WIDTHS:
        return bfone.reflect(raw, length, defined, optimized)
    half = length // 2
    elem = "i16" if optimized else "bfloat"
    env = {f"%{v}": (elem, v) for v in "abc"}
    lines, flags, uses, frozen = [], [], set(), {}
    fmas = iter(("false", "true"))

    def use(ty, value, *, pair=False, freezing=False):
        if value.startswith("%"):
            if value not in env or env[value][0] != ty:
                raise ValueError((ty, value))
            uses.add(value)
            x = env[value][1]
            if ty == "i16" and x in ("a", "b", "c"):
                if not defined and not freezing and frozen.get(x) != value:
                    raise ValueError("unfrozen halfword")
                return x if pair or freezing else f"(get t {x})"
            if pair or freezing:
                raise ValueError("only pairs of original inputs may be joined")
            return x
        if ty in ("i16", "i32"):
            if value == "zeroinitializer":
                return "0"
            m = re.fullmatch(rf"splat \({ty} (-?\d+)\)", value)
            width = int(ty[1:])
            if m and -(1 << (width - 1)) <= int(m[1]) < 1 << width:
                return str(int(m[1]) % (1 << width))
        raise ValueError((ty, value))

    def parse(var, op):
        if m := re.fullmatch(r"freeze i16 (%\w+)", op):
            x = use("i16", m[1], freezing=True)
            if defined or x in frozen:
                raise ValueError(op)
            frozen[x] = var
            return "i16", x
        if m := re.fullmatch(r"bitcast (\w+) (%\w+) to (\w+)", op):
            ty, v, dst = m.groups()
            if {ty, dst} in ({"i16", "bfloat"}, {"i32", "float"}):
                return dst, use(ty, v)
            if (ty, dst) == ("i16", "i32"):
                return dst, use(ty, v, pair=True)
            if (ty, dst) == ("i32", "i16"):
                return dst, f"get t {use(ty, v)}"
        if m := re.fullmatch(
            rf"call float @llvm\.fma\.v{half}f32"
            r"\(float (%\w+), float (%\w+), float (%\w+)\)",
            op,
        ):
            args = " ".join(
                f"(read .binary32 {use('float', v)}.toNat)" for v in m.groups()
            )
            return (
                "float",
                f"BitVec.ofNat 32 (fma .binary32 .nearest (n {next(fmas)}).toNat {args})",
            )
        if m := re.fullmatch(r"zext i1 (%\w+) to i16", op):
            return "i16", f"(BitVec.ofBool {use('i1', m[1])}).setWidth 16"
        if m := re.fullmatch(r"select i1 (%\w+), i16 (%\w+), i16 (%\w+)", op):
            return (
                "i16",
                f"if {use('i1', m[1])} then {use('i16', m[2])} else {use('i16', m[3])}",
            )
        if m := re.fullmatch(
            r"(shl|lshr|ashr|and|or|or disjoint|xor|add|sub|sub nsw|"
            r"icmp ne|icmp sgt|icmp slt) (i1|i16|i32) (%\w+), (.+)",
            op,
        ):
            kind, ty, left, right = m.groups()
            x, y = use(ty, left), use(ty, right)
            if ty == "i1":
                if kind != "and":
                    raise ValueError(op)
                return ty, f"{x} && {y}"
            if kind.startswith("icmp "):
                if ty != "i16":
                    raise ValueError(op)
                if kind == "icmp ne":
                    return "i1", f"{x} != {y}"
                if kind == "icmp sgt":
                    return "i1", f"({y} : Word).slt {x}"
                return "i1", f"({x} : Word).slt {y}"
            if kind in ("shl", "lshr", "ashr") and (
                not y.isdigit() or int(y) >= int(ty[1:])
            ):
                raise ValueError(op)
            if kind == "ashr":
                return ty, f"BitVec.sshiftRight {x} {y}"
            if kind == "or disjoint":
                flags.append(f"{x} &&& {y} = 0")
            if kind == "sub nsw":
                flags.append(f"¬BitVec.ssubOverflow {x} {y}")
            sign = {
                "shl": "<<<",
                "lshr": ">>>",
                "and": "&&&",
                "or": "|||",
                "xor": "^^^",
                "add": "+",
                "sub": "-",
            }[kind.split()[0]]
            return ty, f"{x} {sign} {y}"
        raise ValueError(op)

    def scalar(m):
        if int(m[1]) != (half if m[2] in ("float", "i32") else length):
            raise ValueError("wrong width")
        return m[2]

    vty = r"<(\d+) x (bfloat|float|i32|i16|i1)>"
    other = re.sub(vty + r"|splat \(i(?:16|32) -?\d+\)", "", raw)
    if (
        re.search(r"\b(?:float|bfloat|i1|i16|i32)\b", other)
        or raw.count("@llvm.fma.") != 2
    ):
        raise ValueError("scalar or FMA count")
    *body, ret = re.sub(vty, scalar, raw).strip().splitlines()
    for line in body:
        var, op = line.strip().split(" = ")
        if not re.fullmatch(r"%\d+", var) or var in env:
            raise ValueError(line)
        ty, expr = parse(var, op)
        if not expr.isidentifier():
            name = f"w{len(lines)}"
            lines.append(f"    let {name} := {expr}")
            expr = name
        env[var] = ty, expr
    kind, ty, arg = ret.split()
    if (kind, ty) != ("ret", elem) or len(frozen) != (0 if defined else 3):
        raise ValueError(ret)
    ans = use(ty, arg)
    if uses != set(env) or len(flags) != (3 if optimized else 0):
        raise ValueError("dead instruction or wrong flag count")
    return "\n".join([*lines, *[f"    {g} ∧" for g in flags], f"    {ans}"])


def pair_statement(expr, optimized):
    proof = "combined_correct" if optimized else "pair_correct"
    return f"""example (n : Bool → DWord) (a b c : DWord) (t : Bool)
    (hn : permitted (get t a) (get t b) (get t c) (n t)) :
    allowed .bfloat16 (get t a).toNat (get t b).toNat (get t c).toNat ((n t).toNat/65536) ∧
    (
{expr}.toNat = fma .bfloat16 .nearest ((n t).toNat/65536)
      (read .bfloat16 (get t a).toNat) (read .bfloat16 (get t b).toNat)
      (read .bfloat16 (get t c).toNat)) :=
  {proof} n a b c t hn"""


def check(name, direct, optimized=(), negatives=()):
    lean = [
        "import AsIf.Optimizations.BFOne.Vector\nimport AsIf.Optimizations.BFOne.Packed",
        "open AsIf AsIf.BFOne AsIf.BFOne.Packed AsIf.Fused AsIf.X86",
    ]
    for post, rows in ((False, direct), (True, optimized)):
        if not rows:
            continue
        for interleave in (True, False):
            (expr,) = {e for n, e in rows if (n in WIDTHS) == interleave}
            lean.append((pair_statement if interleave else bfone.statement)(expr, post))
    file = Path(f"build/{name}.lean")
    file.write_text("\n\n".join([*lean, *negatives]) + "\n")
    subprocess.run(
        [
            "lake",
            "env",
            "lean",
            "-j1",
            "-DwarningAsError=true",
            "--root=build",
            "-o",
            file.with_suffix(".olean"),
            file,
        ],
        check=True,
    )


def witness(raw, src, dst, a, b, c, odd):
    if raw.count(src) != 1:
        raise ValueError(src)
    expr = packed(raw.replace(src, dst), 16, False)

    # The other lane is independent, here a different exact FMA.
    def arg(v):
        return (v << 16 | 0x3F80) if odd else (0x3F80 << 16 | v)

    return f"""example :
    let n : Bool → DWord := fun _ => 0x7fc00000
    let t := {str(odd).lower()}
    let a : DWord := {arg(a)}
    let b : DWord := {arg(b)}
    let c : DWord := {arg(c)}
    (
{expr}).toNat ≠ fma .bfloat16 .nearest 0x7fc0 (read .bfloat16 {a})
      (read .bfloat16 {b}) (read .bfloat16 {c}) :=
  by decide +kernel"""


def opt(src):
    return bfone.opt(src, "as-if-bfpack")


def layout(ir):
    layouts = re.findall('^target datalayout = "([^"]*)"$', ir, re.MULTILINE)
    if (
        len(layouts) != 1
        or layouts[0].split("-")[0] != "e"
        or ir.count(bfone.TRIPLE) != 1
    ):
        raise ValueError("expected little-endian x86-64")
    return layouts[0]


def fixtures():
    specs, fs = {}, [bfone.TRIPLE]
    for length in bfone.SHAPES:
        for defined in (False, True):
            name, src = fixture("bfloat", length, defined)
            specs[name] = length, defined
            fs.append(src)
    src = "\n".join(fs) + "\n"
    out = opt(src)
    soft = opt(src.replace(FEATURES, "+avx2,+fma"))
    layout(out)
    if f'attributes #0 = {{ "target-features"="{FEATURES}" }}' not in out:
        raise ValueError("fixture features")
    big = opt('target datalayout = "E"\n' + src)
    if "bitcast " in big or big.count(" = call ") != len(specs):
        raise ValueError("big-endian fixture changed")
    if (
        soft != out.replace(FEATURES, "+avx2,+fma")
        or opt(out).splitlines()[1:] != out.splitlines()[1:]
    ):
        raise ValueError("feature-dependent or non-idempotent pass")
    Path("build/bfpack-fixture.ll").write_text(src)
    Path("build/bfpack-fixture.after.ll").write_text(out)
    Path("build/bfpack-v3-fixture.after.ll").write_text(soft)
    rows, negatives = [], []
    for func in bfone.FUNCTION.finditer(out):
        name, params, raw = func.groups()
        length, defined = specs.pop(name)
        ty = f"<{length} x bfloat>" if length else "bfloat"
        suffix = " noundef" if defined else ""
        if (
            not func[0].startswith(f"define {ty} @")
            or not func[0].splitlines()[0].endswith("#0 {")
            or params != ", ".join(f"{ty}{suffix} %{arg}" for arg in "abc")
        ):
            raise ValueError(name)
        rows.append((length, packed(raw, length, defined)))
        if length == 16 and not defined:
            negatives = [
                witness(raw, "(i16 2047)", "(i16 1919)", 0x3F81, 0x3FFF, 0x3880, False),
                witness(raw, "(i16 -1)", "(i16 0)", 0x7F60, 0x3F92, 0x8001, True),
                witness(raw, "icmp slt", "icmp sgt", 0x3F80, 0x3F80, 0, False),
                witness(raw, "(i16 -32768)", "(i16 1)", 0x3F80, 0x3F80, 0, True),
            ]
    if specs or out.count("\ndefine ") != len(rows):
        raise ValueError("missing functions")
    check("CheckBFPack", rows, negatives=negatives)
    print(
        f"bfpack: {len(rows)} functions, {sum(n or 1 for n, _ in rows)} lanes, "
        f"2 checked expressions, {len(negatives)} counterexamples, {bfone.refusals(opt)} refusals"
        f" and {len(rows)} unchanged big-endian fixtures"
    )


def row_proof():
    direct, final, rejected = [], [], 0
    bfone.reproduce(
        "bfone-v3-init",
        "bfone-v3-force",
        "default<O3>,instnamer",
        "-force-vector-width=16",
    )
    bfone.reproduce("bfone-v3-force", "bfone-v3-vec", "as-if-bfone")
    for arch, width, suffix in (("zen", 32, "stock"), ("v3", 16, "force")):
        stem = f"bfone-{arch}-"

        def read(variant, stem=stem):
            return Path(f"build/{stem}{variant}.ll").read_text()

        bfone.reproduce(stem + suffix, stem + "words", "as-if-bfpack")
        bfone.reproduce(stem + "words", stem + "clean", "instcombine")
        expected = [32, 4, 0] if width == 32 else [16, 0]
        before, after, clean = read(suffix), read("words"), read("clean")
        original = layout(before)
        if width == 16:
            # This control still has the original elementwise arithmetic.
            control = bfone.check_row(before, read("vec"), expected)
            if {e for _, e in control} != {e for n, e in direct if n not in WIDTHS}:
                raise ValueError("control mismatch")

        def plain(ir, original=original, before=before, expected=expected):
            if layout(ir) != original:
                raise ValueError("direct layout changed")
            return bfone.check_row(before, ir, expected, packed)

        def combine(ir, original=original, width=width):
            if layout(ir) != original:
                raise ValueError("combined layout changed")
            return bfone.vectorized(ir, width, packed, short=width == 32, extra_fmas=1)

        direct.extend(plain(after))
        final.extend(combine(clean))
        for run, ir, src, dst in (
            (plain, after, "datalayout", "E"),
            (combine, clean, "datalayout", "E"),
            (plain, after, " = freeze ", " = fneg "),
            (
                plain,
                after,
                f" = bitcast <{width} x i16> %1 to",
                f" = bitcast <{width} x i16> %0 to",
            ),
            (plain, after, " = shl ", " = shl nuw "),
            (plain, after, f"to <{width // 2} x i32>", f"to <{width} x i32>"),
            (plain, after, f"@llvm.fma.v{width // 2}f32", "@llvm.fma.v3f32"),
            (plain, after, " = or ", " = or disjoint "),
            (combine, clean, " = or disjoint ", " = or "),
            (combine, clean, " = sub nsw ", " = sub nuw "),
            (combine, clean, " = ashr ", " = ashr exact "),
            (combine, clean, "ptr %arg15, i64 %index", "ptr %arg16, i64 %index"),
            (combine, clean, " = lshr ", " = lshr exact "),
        ):
            bad = (
                ir.replace(original, dst, 1)
                if src == "datalayout"
                else bfone.mutate(ir, src, dst)
            )
            try:
                run(bad)
            except (KeyError, ValueError):
                rejected += 1
                continue
            raise ValueError(f"unnoticed mutation: {src}")
    check("CheckBFPackRow", direct, final)
    print(
        f"bfpack: {len(direct)} direct + {len(final)} combined sites, "
        f"{sum(n or 1 for n, _ in direct + final)} lanes, 4 checked expressions, "
        f"{len(control)} control sites, {rejected} rejected mutations"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--row", action="store_true")
    row_proof() if parser.parse_args().row else fixtures()
