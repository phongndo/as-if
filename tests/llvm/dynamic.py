"""Check a reflected lane of each scalar dynamic filter from opt.

The grammar accepts only the instructions in this experiment. Variables
represent defined input words, so a freeze is the identity. Floating data
are words except for the exact FMA addend. See RootBits.lean.
"""

import re
import subprocess
from pathlib import Path

import comparison
from roots import FORMATS, PLUGIN, PREDS, frozen


def emit(f, body, *, split=False):
    w, t, ty = f.width, f.ty, f"i{f.width}"
    env = {"%x": (t, "x"), "%y": (t, "y")}
    if split:
        # A second independent freeze in a negative control (frozen.py).
        env["%second"] = t, "z"
    lines = []

    def val(v, expected):
        if v in env:
            kind, name = env[v]
            if kind != expected:
                raise ValueError((kind, expected, v))
            return name
        if expected == ty and re.fullmatch("-?[0-9]+", v):
            return f"(BitVec.ofNat {w} {int(v) % (1 << w)})"
        raise ValueError((expected, v))

    def operation(op):
        if (m := re.fullmatch(r"freeze (\w+) (%[xy])", op)) and m[1] == t:
            return t, val(m[2], t)
        if (m := re.fullmatch(r"bitcast (\w+) (%[\w.]+) to (\w+)", op)) and {
            m[1],
            m[3],
        } == {ty, t}:
            return m[3], val(m[2], m[1])
        if (m := re.fullmatch(r"(add|sub) (\w+) (%[\w.]+), (-?\d+)", op)) and m[
            2
        ] == ty:
            return (
                ty,
                f"{val(m[3], ty)} {'+' if m[1] == 'add' else '-'} {val(m[4], ty)}",
            )
        if (
            m := re.fullmatch(
                r"call (\w+) @llvm\.(smax|umin)\.\1\(\1 (%[\w.]+), \1 (-?\d+)\)", op
            )
        ) and m[1] == ty:
            a, b = val(m[3], ty), val(m[4], ty)
            if m[2] == "smax":
                return ty, f"if {a}.slt {b} then {b} else {a}"
            return ty, f"if {a} ≤ {b} then {a} else {b}"
        if (m := re.fullmatch(r"fneg (\w+) (%[\w.]+)", op)) and m[1] == t:
            return "addend", f"(Fused.read f {val(m[2], t)}.toNat).neg"
        if (m := re.fullmatch(r"fsub (\w+) 0\.000000e\+00, (%[\w.]+)", op)) and m[
            1
        ] == t:
            return "addend", f"operand f nan.toNat true {val(m[2], t)}.toNat"
        if (
            (
                m := re.fullmatch(
                    r"call (\w+) @llvm\.fma\.(\w+)\(\1 (%[\w.]+), \1 (%[\w.]+), \1 (%[\w.]+)\)",
                    op,
                )
            )
            and m[1] == t
            and m[2] == f.suffix
        ):
            return t, (
                f"BitVec.ofNat {w} (Fused.fma f .nearest nan.toNat "
                f"(Fused.read f {val(m[3], t)}.toNat) "
                f"(Fused.read f {val(m[4], t)}.toNat) {val(m[5], 'addend')})"
            )
        if (m := re.fullmatch(r"icmp ule (\w+) (%[\w.]+), (-?\d+)", op)) and m[1] == ty:
            return "i1", f"{val(m[2], ty)}.ule {val(m[3], ty)}"
        if (
            m := re.fullmatch(r"fcmp (ord|oge) (\w+) (%[\w.]+), 0\.000000e\+00", op)
        ) and m[2] == t:
            a = val(m[3], t)
            return "i1", (
                f"valid f {a}.toNat"
                if m[1] == "oge"
                else f"f.classify {a}.toNat != .nan"
            )
        if m := re.fullmatch(r"and i1 (%[\w.]+), (%[\w.]+)", op):
            return "i1", f"{val(m[1], 'i1')} && {val(m[2], 'i1')}"
        if m := re.fullmatch(r"xor i1 (%[\w.]+), true", op):
            return "i1", f"!{val(m[1], 'i1')}"
        raise ValueError(op)

    raw = body.strip().splitlines()
    for i, line in enumerate(raw[:-1]):
        var, op = line.strip().split(" = ")
        if var in env or not re.fullmatch(r"%[\w.]+", var):
            raise ValueError(line)
        kind, rhs = operation(op)
        env[var] = kind, f"v{i}"
        lines.append(f"    let v{i} := {rhs}")
    ret, kind, result = raw[-1].split()
    if (ret, kind) != ("ret", "i1"):
        raise ValueError(raw[-1])
    lines.append(f"    {val(result, 'i1')}")
    return "\n".join(lines)


def check_inputs(t, params, body, *, defined):
    arg = t + (" noundef" if defined else "")
    if params != f"{arg} %x, {arg} %y":
        raise ValueError("changed filter parameters")
    if body.count(" = freeze ") != (0 if defined else 2) or frozen(body) == defined:
        raise ValueError("unexpected filter input reads")


def statement(f, p, gt, inclusive, inv, body, *, name=None):
    args = " ".join(str(x).lower() for x in (gt, inclusive, inv))
    return comparison.statement(
        f.width,
        f"(nan : BitVec {f.width}) (hn : {f.inf} < nan.toNat % {f.sign})",
        f"    let f := Format.{f.lean}\n{emit(f, body)}",
        f"Relation.test {p} (RootCompare.source Format.{f.lean} x.toNat y.toNat)",
        f"  exact filter_correct (f := Format.{f.lean}) (by decide) {args} x y nan hn",
        name=name,
    )


def main():
    specs, ir = {}, []
    for f in FORMATS[2:]:
        t = f.ty
        ir.append(f"declare {t} @llvm.sqrt.{f.suffix}({t})")
        for gt in (False, True):
            for inclusive in (False, True):
                for inv in (False, True):
                    base = (5 if inclusive else 2) if gt else (3 if inclusive else 4)
                    p = base ^ (15 if inv else 0)
                    for swap in (False, True):
                        name = f"dyn_{f.suffix}_{p}_{int(swap)}"
                        q = (p & 9) | ((p & 2) << 1) | ((p & 4) >> 1) if swap else p
                        attr, operands = (
                            (" noundef", "%y, %s") if swap else ("", "%s, %y")
                        )
                        ir.append(f"""define i1 @{name}({t}{attr} %x, {t}{attr} %y) {{
  %s = call {t} @llvm.sqrt.{f.suffix}({t} %x)
  %r = fcmp {PREDS[q]} {t} {operands}
  ret i1 %r
}}""")
                        specs[name] = f, p, gt, inclusive, inv, swap
    raw = Path("build/dynamic.ll")
    raw.write_text("\n".join(ir) + "\n")
    out = subprocess.check_output(
        [
            "opt",
            f"-load-pass-plugin={PLUGIN}",
            "-passes=as-if-fma",
            "-verify-each",
            "-S",
            raw,
            "-o",
            "-",
        ],
        text=True,
    )
    Path("build/dynamic.after.ll").write_text(out)
    funcs = re.findall(
        r"^define i1 @(\w+)\((.*?)\) \{([^}]*)}",
        out,
        re.MULTILINE,
    )
    if len(funcs) != len(specs) or {t[0] for t in funcs} != set(specs):
        raise ValueError("unexpected function set")
    header = ["import AsIf.Optimizations.RootBits", "open AsIf AsIf.RootFMA"]
    lean = list(header)
    corrupt = 0
    for name, params, body in funcs:
        f, p, gt, inclusive, inv, defined = specs[name]
        check_inputs(f.ty, params, body, defined=defined)
        lean.append(f"-- {name}\n{statement(f, p, gt, inclusive, inv, body)}")

        wrong = None
        if name == "dyn_f32_2_1":
            # At (+0, -0) this computes -0 + -0 instead of -0 + +0.
            wrong = body.replace("fsub float 0.000000e+00, %x", "fneg float %x")
            y = f.sign
        if name == "dyn_f32_4_1":
            # Reject +infinity, giving the wrong result at (+0, +infinity).
            wrong = body.replace("2139095040", "2139095039")
            y = f.inf
        if wrong is not None:
            if wrong == body:
                raise ValueError(f"missing control: {name}")
            corrupt += 1
            lean.append(f"""-- Counterexample to a corrupted {name}
example :
  let x := (0 : BitVec 32)
  let y := ({y} : BitVec 32)
  let nan := (0x7fc00000 : BitVec 32)
  (let f := Format.binary32
{emit(f, wrong)}) ≠
    Relation.test {p} (RootCompare.source Format.binary32 x.toNat y.toNat) := by decide +kernel""")
    file = Path("build/CheckDynamic.lean")
    file.write_text("\n".join(lean) + "\n")
    subprocess.run(
        ["lake", "env", "lean", "-j1", "-DwarningAsError=true", file], check=True
    )
    if corrupt != 2:
        raise ValueError("missing negative controls")
    print(
        f"opt: {len(funcs)} dynamic root filters checked by the kernel; 2 counterexamples"
    )


if __name__ == "__main__":
    main()
