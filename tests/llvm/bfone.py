"""Reflect as-if-bfone on defined lanes, including the vectorized C row.

Only elementwise instructions are admitted. Each instruction must have
the same lane count, so all lanes instantiate the same scalar term.
For each direct application of the pass, compare the function bodies
after renaming replacement results back to the original SSA names.
"""

import argparse
import re
import subprocess
from pathlib import Path

from odd import FEATURES, declined, fixture
from roots import PLUGIN

TRIPLE = 'target triple = "x86_64-unknown-linux-gnu"\n'
SHAPES = (0, *range(1, 17), 32, 64)
FUNCTION = re.compile(
    r"^define [^\n]*?@(\w+)\(([^\n]*)\)(?: local_unnamed_addr)? #\d+ \{\n(.*?)^}",
    re.MULTILINE | re.DOTALL,
)
CALL = re.compile(
    r"  (%[\w.]+) = (?:tail )?call (<(\d+) x bfloat>|bfloat) "
    r"@llvm\.fma\.(?:v\d+)?bf16\(\2 (%[\w.]+), \2 (%[\w.]+), \2 (%[\w.]+)\)"
)


def opt(ir, name="as-if-bfone"):
    return subprocess.check_output(
        [
            "opt",
            f"-load-pass-plugin={PLUGIN}",
            f"-passes={name}",
            "-verify-each",
            "-S",
            "-o",
            "-",
            "-",
        ],
        text=True,
        input=ir,
    )


def reflect(raw, length, defined, optimized=False):
    """Construct an explicit Lean expression for a checked LLVM instruction list."""
    elem = "i16" if optimized else "bfloat"
    env = {f"%{v}": (elem, v) for v in "abc"}
    frozen, uses, lines, flags = {}, set(), [], []

    def typed(ty, arg):
        if arg.startswith("%"):
            if arg not in env or env[arg][0] != ty:
                raise ValueError((ty, arg))
            uses.add(arg)
            return env[arg][1]
        if ty == "i32":
            if arg == "zeroinitializer" and length:
                return "0"
            m = re.fullmatch(r"splat \(i32 (-?\d+)\)" if length else r"(-?\d+)", arg)
            if m and -(1 << 31) <= int(m[1]) < 1 << 32:
                return str(int(m[1]) & 0xFFFFFFFF)
        raise ValueError((ty, arg))

    def parse(var, op):
        if m := re.fullmatch(r"freeze i16 (%\w+)", op):
            x = typed("i16", m[1])
            if defined or x not in ("a", "b", "c") or x in frozen:
                raise ValueError(op)
            frozen[x] = var
            return "i16", x
        if m := re.fullmatch(
            r"(zext|trunc|trunc nuw|bitcast) (\w+) (%\w+) to (\w+)", op
        ):
            kind, src, arg, dst = m.groups()
            x = typed(src, arg)
            if kind == "bitcast" and {src, dst} in (
                {"bfloat", "i16"},
                {"float", "i32"},
            ):
                return dst, x
            if (kind, src, dst) == ("zext", "i1", "i32"):
                return dst, f"(BitVec.ofBool {x}).setWidth 32"
            if (kind, src, dst) == ("zext", "i16", "i32"):
                if not defined and frozen.get(x) != arg:
                    raise ValueError("unfrozen operand")
                return dst, f"{x}.setWidth 32"
            if (kind, src, dst) == ("trunc nuw", "i32", "i16") and optimized:
                flags.append(f"truncOK {x}")
                return dst, f"{x}.setWidth 16"
            if (kind, src, dst) == ("trunc", "i32", "i16"):
                return dst, f"{x}.setWidth 16"
        if m := re.fullmatch(
            r"(?:tail )?call float @llvm\.fma\.(v\d+)?f32"
            r"\(float (%\w+), float (%\w+), float (%\w+)\)",
            op,
        ):
            if (m[1] or "") != (f"v{length}" if length else ""):
                raise ValueError(op)
            args = " ".join(
                f"(read .binary32 {typed('float', arg)}.toNat)"
                for arg in m.group(2, 3, 4)
            )
            return "float", f"BitVec.ofNat 32 (fma .binary32 .nearest n.toNat {args})"
        if m := re.fullmatch(
            r"(?:tail )?call float @llvm\.fabs\.(v\d+)?f32\(float (%\w+)\)", op
        ):
            if not optimized or (m[1] or "") != (f"v{length}" if length else ""):
                raise ValueError(op)
            return "float", f"{typed('float', m[2])} &&& 0x7fffffff"
        if m := re.fullmatch(r"select i1 (%\w+), i32 (%\w+), i32 (%\w+)", op):
            return "i32", (
                f"if {typed('i1', m[1])} then {typed('i32', m[2])}"
                f" else {typed('i32', m[3])}"
            )
        if m := re.fullmatch(
            r"(shl|shl nuw|lshr|add|add nuw|and|xor|icmp ne|icmp ule|icmp ult|icmp sgt) (i1|i32)"
            r" (%\w+), (.+)",
            op,
        ):
            kind, ty, lhs, rhs = m.groups()
            x, y = typed(ty, lhs), typed(ty, rhs)
            if ty == "i1":
                if kind != "and":
                    raise ValueError(op)
                return "i1", f"{x} && {y}"
            if kind == "icmp ne":
                return "i1", f"{x} != {y}"
            if kind == "icmp sgt":
                return "i1", f"({y} : DWord).slt {x}"
            if kind in ("icmp ule", "icmp ult"):
                sign = "≤" if kind == "icmp ule" else "<"
                return "i1", f"decide ({x} {sign} {y})"
            if kind in ("shl", "shl nuw", "lshr") and (not y.isdigit() or int(y) >= 32):
                raise ValueError(op)
            if kind.endswith(" nuw"):
                if not optimized:
                    raise ValueError(op)
                kind = kind.removesuffix(" nuw")
                flags.append(f"{'shiftOK' if kind == 'shl' else 'addOK'} {x} {y}")
            sign = {
                "shl": "<<<",
                "lshr": ">>>",
                "and": "&&&",
                "xor": "^^^",
                "add": "+",
            }[kind]
            return ty, f"{x} {sign} {y}"
        raise ValueError(op)

    def scalar(match):
        if int(match[1]) != length:
            raise ValueError("mixed vector widths")
        return match[2]

    vty = r"<(\d+) x (\w+)>"
    if length:
        other = re.sub(vty + r"|splat \(i32 -?\d+\)", "", raw)
        if re.search(r"\b(?:float|bfloat|i1|i16|i32)\b", other):
            raise ValueError("scalar type in vector expression")
    text = re.sub(vty, scalar, raw)
    *body, ret = text.strip().splitlines()
    for line in body:
        var, op = line.strip().split(" = ")
        ty, expr = parse(var, op)
        if var in env or not re.fullmatch(r"%\w+", var):
            raise ValueError(line)
        if not expr.isidentifier():
            v = f"v{len(lines)}"
            lines.append(f"    let {v} := {expr}")
            expr = v
        env[var] = ty, expr
    kind, t, v = ret.split()
    if (kind, t) != ("ret", elem) or len(frozen) != (0 if defined else 3):
        raise ValueError(ret)
    ans = typed(t, v)
    if uses != set(env) or raw.count("@llvm.fma.") != 1:
        raise ValueError("missing inputs, dead instructions or FMA count")
    if len(flags) != (5 if optimized else 0):
        raise ValueError("unexpected no-wrap obligations")
    return "\n".join([*lines, *[f"    {g} ∧" for g in flags], f"    {ans}"])


def statement(expr, optimized=False):
    result = f"(\n{expr}.toNat" if optimized else f"(\n{expr}).toNat"
    proof = "optimized_correct" if optimized else "ir_correct"
    name = "optimized_lane" if optimized else "direct_lane"
    return f"""theorem {name} (n : DWord) (a b c : Word) (hn : permitted a b c n) :
    allowed .bfloat16 a.toNat b.toNat c.toNat (n.toNat/65536) ∧
    {result} = fma .bfloat16 .nearest (n.toNat/65536) (read .bfloat16 a.toNat)
        (read .bfloat16 b.toNat) (read .bfloat16 c.toNat){")" if optimized else ""} :=
  {proof} hn"""


def counterexample(raw, name, before, after, a, b, c):
    if raw.count(before) != 1:
        raise ValueError((before, raw))
    mutated = reflect(raw.replace(before, after), 0, False)
    return f"""theorem {name} :
    let a : Word := {a}
    let b : Word := {b}
    let c : Word := {c}
    let n : DWord := 0x7fc00000
    (
{mutated}).toNat ≠ fma .bfloat16 .nearest 0x7fc0 (read .bfloat16 a.toNat)
        (read .bfloat16 b.toNat) (read .bfloat16 c.toNat) :=
  by decide +kernel"""


def environment(text):
    """The lane contract requires ordinary x86 FP and a specific row ABI."""
    if (
        text.count(TRIPLE) != 1
        or text.count("\ndefine ") != 2
        or any(
            word in text
            for word in ("strictfp", "denormal", "unsafe-fp-math", "no-nans-fp-math")
        )
    ):
        raise ValueError("unexpected module or floating-point environment")
    (attrs,) = re.findall(r"^attributes #0 = \{ (.+) \}$", text, re.MULTILINE)
    (features,) = re.findall(r'"target-features"="([^"]+)"', attrs)
    if "+fma" not in features.split(",") or "-fma" in features.split(","):
        raise ValueError("missing FMA")
    # opt may print predecessor comments in a different order after re-reading IR.
    funcs = list(FUNCTION.finditer(re.sub(r" +; preds = [^\n]*", "", text)))
    if [f[1] for f in funcs] != ["half_fma", "bfloat_fma"]:
        raise ValueError("unexpected functions")
    for func in funcs:
        if not func[0].startswith("define void @") or not func[0].splitlines()[
            0
        ].endswith("#0 {"):
            raise ValueError("unexpected function type")
        args = func[2].split(", ")
        if (
            len(args) != 5
            or not all(a.startswith("ptr noalias ") for a in args[:4])
            or not args[-1].startswith("i64 noundef ")
        ):
            raise ValueError("unexpected parameters")
    return attrs, funcs


def check_row(before, after, expected, reflection=reflect):
    """Admit exactly the expected rewrites of the instnamer-labelled input."""
    attrs, source = environment(before)
    changed, out = environment(after)
    if (
        attrs != changed
        or source[0][0] != out[0][0]
        or source[1][0].splitlines()[0] != out[1][0].splitlines()[0]
    ):
        raise ValueError("unexpected row functions")
    body = source[1][3].splitlines()
    result = out[1][3].splitlines()
    i, names, rows = 0, {}, []
    for line in body:
        if m := CALL.fullmatch(line):
            last = re.compile(r"  %\d+ = bitcast .+ to " + re.escape(m[2]))
            end = next(
                (k + 1 for k in range(i, len(result)) if last.fullmatch(result[k])),
                None,
            )
            if end is None:
                raise ValueError(line)
            block = result[i:end]
            ret = block[-1].split(" = ")[0].strip()
            params = dict(zip(m.group(4, 5, 6), ("%a", "%b", "%c"), strict=True))
            raw = "\n".join(block + [f"  ret {m[2]} {ret}"])
            raw = re.sub(
                r"%[a-zA-Z_.][\w.]*", lambda q, params=params: params[q[0]], raw
            )
            n = int(m[3] or "0")
            if ret in names:
                raise ValueError(line)
            rows.append((n, reflection(raw, n, False)))
            names[ret] = m[1]
            i = end
        else:
            restored = re.sub(r"%\d+\b", lambda q: names[q[0]], result[i])
            if restored != line:
                raise ValueError((line, restored))
            i += 1
    if i != len(result) or [n for n, _ in rows] != expected:
        raise ValueError("row coverage")
    return rows


def vectorized(ir, width, reflection=reflect, *, short=True, extra_fmas=0):
    """Check the arithmetic blocks after O3, from the loaded i16s
    to the actual stored i16s. The loop bounds remain outside this check."""
    _, (_, func) = environment(ir)
    args = [arg.split()[-1] for arg in func[2].split(", ")]
    if args != ["%arg", "%arg14", "%arg15", "%arg16", "%arg17"]:
        raise ValueError("unexpected post-O3 arguments")
    body = func[3]
    expected = [width, 4, 0] if short else [width, 0]
    count = len(expected)
    if (
        body.count("@llvm.fma.") != count + extra_fmas
        or body.count("  store ") != count
        or body.count(" = load ") != count * 3
    ):
        raise ValueError("unexpected load/store/FMA count")
    found = []
    for block in body.split("\n\n"):
        if "@llvm.fma." not in block:
            continue
        lines = block.splitlines()
        loads = [i for i, line in enumerate(lines) if " = load " in line]
        (stop,) = [i for i, line in enumerate(lines) if "  store " in line]
        store = re.fullmatch(
            r"  store (<(\d+) x i16>|i16) (%\d+), ptr (%\w+), align 2, !tbaa !11",
            lines[stop],
        )
        if loads != [3, 5, 7] or not store or len(lines) != stop + 4:
            raise ValueError(block)
        n = int(store[2] or "0")
        ty = store[1]
        # Require the three loads and the store to use the same index
        # and distinct argument bases in source order.
        params, indices = {}, set()
        for j, slot in enumerate([*loads, stop]):
            addr = re.fullmatch(
                r"  (%\w+) = getelementptr inbounds nuw \[2 x i8\], ptr (%\w+), i64 (%[\w.]+)",
                lines[slot - 1],
            )
            if not addr or addr[2] != args[j]:
                raise ValueError(lines[slot - 1])
            indices.add(addr[3])
            if j == 3:
                if store[4] != addr[1]:
                    raise ValueError(lines[slot])
                continue
            m = re.fullmatch(
                r"  (%[\w.]+) = load "
                + re.escape(ty)
                + r", ptr (%\w+), align 2, !tbaa !10",
                lines[slot],
            )
            if not m or m[2] != addr[1]:
                raise ValueError(lines[slot])
            params[m[1]] = "%" + "abc"[j]
        if len(indices) != 1:
            raise ValueError(indices)
        raw = "\n".join(lines[loads[-1] + 1 : stop - 1] + [f"  ret {ty} {store[3]}"])
        raw = re.sub(r"%[a-zA-Z_.][\w.]*", lambda q, params=params: params[q[0]], raw)
        found.append((n, reflection(raw, n, False, optimized=True)))
    if [n for n, _ in found] != expected:
        raise ValueError("vectorized row coverage")
    return found


def refusals(run=opt):
    base = fixture("bfloat", 0, False)[1]
    cases = [
        fixture("half", 0, True)[1],
        base.replace("bfloat", "float").replace("bf16(", "f32("),
        base.replace("+fma,", ""),
        base.replace(FEATURES, FEATURES + ",-fma"),
        base.replace(f' "target-features"="{FEATURES}"', ""),
        base.replace("call bfloat", "call afn bfloat"),
        base.replace(' "target-features"', ' strictfp "target-features"'),
        base.replace("bfloat %c)\n", "bfloat %c) strictfp\n"),
        base.replace(
            ' "target-features"', ' denormal_fpenv(preservesign) "target-features"'
        ),
        base.replace(
            ' "target-features"',
            ' denormal_fpenv(ieee, float: preservesign) "target-features"',
        ),
        base.replace(
            ' "target-features"',
            ' denormal_fpenv(preservesign, float: ieee) "target-features"',
        ),
        base.replace("bfloat %c)\n", "bfloat %c), !fpmath !0\n")
        + "\n!0 = !{float 1.0}",
        base.replace("bfloat %c)\n", 'bfloat %c) [ "deopt"(i32 1) ]\n'),
        base.replace("call bfloat", "musttail call bfloat"),
        fixture("bfloat", 17, False)[1],
        fixture("bfloat", 128, True)[1],
        fixture("bfloat", 1, False)[1],
        fixture("bfloat", 4, False)[1]
        .replace("<4 x", "<vscale x 4 x")
        .replace("llvm.fma.v4bf16", "llvm.fma.nxv4bf16"),
    ]
    for ir in [TRIPLE + c for c in cases] + [
        TRIPLE.replace("x86_64", "aarch64") + base
    ]:
        out = run(ir)
        if out.count("call ") != 1 or "bitcast " in out or "freeze " in out:
            raise ValueError(ir)
    return len(cases) + 1


def certify(module, declarations, *, packed=False):
    # Lean discards anonymous examples after elaboration. Each certificate must
    # survive in its own module so AuditBFOne can inspect it before replay.
    file = Path(f"build/{module}.lean")
    lean = ["import AsIf.Optimizations.BFOne.Vector"]
    namespaces = "AsIf AsIf.BFOne"
    if packed:
        lean.append("import AsIf.Optimizations.BFOne.Packed")
        namespaces += " AsIf.BFOne.Packed"
    lean += [
        f"namespace {module}",
        f"open {namespaces} AsIf.Fused AsIf.X86",
        *declarations,
        f"end {module}",
    ]
    file.write_text("\n\n".join(lean) + "\n")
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


def fixtures():
    fs, specs = [TRIPLE], {}
    for length in SHAPES:
        for defined in (False, True):
            if declined("bfloat", length, defined):
                continue
            name, s = fixture("bfloat", length, defined)
            specs[name] = length, defined
            fs.append(s)
    src = "\n".join(fs) + "\n"
    out = opt(src)
    soft = opt(src.replace(FEATURES, "+avx2,+fma"))
    if soft != out.replace(FEATURES, "+avx2,+fma"):
        raise ValueError("feature-dependent arithmetic")
    Path("build/bfone-v3-fixture.after.ll").write_text(soft)
    Path("build/bfone-fixture.ll").write_text(src)
    Path("build/bfone-fixture.after.ll").write_text(out)
    if opt(out).splitlines()[1:] != out.splitlines()[1:]:
        raise ValueError("second application changed the fixtures")
    seen, terms, negatives = set(), {}, []
    for func in FUNCTION.finditer(out):
        name, params, raw = func.groups()
        if name in seen or name not in specs:
            raise ValueError(name)
        seen.add(name)
        length, defined = specs[name]
        ty = f"<{length} x bfloat>" if length else "bfloat"
        suffix = " noundef" if defined else ""
        if params != ", ".join(f"{ty}{suffix} %{arg}" for arg in "abc"):
            raise ValueError(params)
        expr = reflect(raw, length, defined)
        terms[expr] = terms.get(expr, 0) + (length or 1)
        if length == 0 and not defined:
            cases = (
                ("bad_gap", ", 134217728", ", 125829120", 0x3F81, 0x3FFF, 0x3880),
                ("bad_bias", ", 32767", ", 32768", 0x3FC0, 0x3F83, 0),
                ("bad_nonzero", "icmp ne", "icmp ult", 0x42E8, 0x62D0, 0x010A),
                ("bad_sign", ", -2147483648", ", 0", 0x3FC0, 0x3F83, 1),
            )
            # A changed pass can remove the very literal a negative control
            # edits. Check the reflected lane first in that case. Use a
            # separate module so a partial certificate cannot enter the audit.
            if any(raw.count(case[1]) != 1 for case in cases):
                certify("CheckBFOnePositive", [statement(expr)])
            negatives = [counterexample(raw, *case) for case in cases]
    if seen != set(specs) or len(terms) != 1 or out.count("\ndefine ") != len(seen):
        raise ValueError("missing function or unexpected expression")
    if len(negatives) != 4:
        raise ValueError("missing bfone mutation witnesses")
    (expr,) = terms
    certify("CheckBFOne", [statement(expr), *negatives])
    print(
        f"bfone: {len(specs)} functions, {sum(terms.values())} lanes;"
        f" {len(terms)} kernel-checked expression, {len(negatives)} counterexamples,"
        f" {refusals()} refusals"
    )


def reproduce(source, stem, passes, *flags):
    cmd = ["opt", "-S", "-verify-each", f"-passes={passes}", *flags]
    if "as-if-bf" in passes:
        cmd.append(f"-load-pass-plugin={PLUGIN}")
    raw = subprocess.check_output([*cmd, f"build/{source}.ll", "-o", "-"])
    if raw != Path(f"build/{stem}.ll").read_bytes():
        raise ValueError(f"cannot reproduce {stem} from {source}")


def mutate(ir, src, dst):
    head, sep, tail = ir.partition("define void @bfloat_fma(")
    if not sep or src not in tail:
        raise ValueError(f"mutation target missing: {src}")
    return head + sep + tail.replace(src, dst, 1)


def row_proof(cross=False):
    prefix = "bfone-cross" if cross else "bfone"
    stock = "bfone-cross-stock" if cross else "odd-stock"
    reproduce(stock, f"{prefix}-before", "instnamer")
    reproduce(f"{prefix}-before", f"{prefix}-opt", "as-if-bfone")
    before = Path(f"build/{prefix}-before.ll").read_text()
    after = Path(f"build/{prefix}-opt.ll").read_text()
    rows = check_row(before, after, [32, 4, 0])
    for src, dst in (
        ("store bfloat", "store i16"),
        (" = lshr ", " = ashr "),
        (" = freeze ", " = fneg "),
        (" = shl ", " = shl nuw "),
    ):
        bad = mutate(after, src, dst)
        try:
            check_row(before, bad, [32, 4, 0])
        except (KeyError, ValueError):
            continue
        raise ValueError(f"unnoticed damage: {src}")
    vectors = []
    for arch, width in (("v3", 16), ("zen", 32)):

        def read(suffix, arch=arch):
            return Path(f"build/bfone-{arch}-{suffix}.ll").read_text()

        for src, dst, passes in (
            ("front", "init", "function(sroa,instnamer)"),
            ("init", "pass", "as-if-bfone"),
            ("pass", "opt", "default<O3>"),
            ("init", "stock", "default<O3>,instnamer"),
            ("stock", "late", "as-if-bfone"),
        ):
            reproduce(f"bfone-{arch}-{src}", f"bfone-{arch}-{dst}", passes)
        rows += check_row(read("init"), read("pass"), [0])
        rows += check_row(
            read("stock"), read("late"), [0] * 5 if arch == "v3" else [32, 4, 0]
        )
        post = read("opt")
        vectors += vectorized(post, width)
        for src, dst in (
            ("ptr %arg15, i64 %index", "ptr %arg16, i64 %index"),
            (" %arg15, ptr", " %wrong, ptr"),
            ("+fma,", "-fma,"),
            (" = trunc nuw ", " = trunc "),
            (" = lshr ", " = lshr exact "),
            (" = add nuw <", " = add nsw <"),
        ):
            bad = mutate(post, src, dst)
            try:
                vectorized(bad, width)
            except (KeyError, ValueError):
                continue
            raise ValueError(f"unnoticed damage: {src}")
    terms = {e for _, e in rows}
    final = {e for _, e in vectors}
    if len(terms) != 1 or len(final) != 1:
        raise ValueError("different C row expressions")
    (expr,) = terms
    (optimized,) = final
    certify("CheckBFOneRow", [statement(expr), statement(optimized, True)])
    print(
        f"bfone: {len(rows)} direct C row sites, {len(vectors)} post-O3 sites,"
        f" {sum(n or 1 for n, _ in rows + vectors)} lanes, 2 kernel-checked expressions,"
        " 16 rejected row mutations"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    kind = parser.add_mutually_exclusive_group()
    kind.add_argument("--row", action="store_true")
    kind.add_argument("--cross-row", action="store_true")
    args = parser.parse_args()
    row_proof(args.cross_row) if args.row or args.cross_row else fixtures()
