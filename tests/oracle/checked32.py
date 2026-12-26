"""Keep the source conditions lost by the bit-vector translation of cube root.

Clang supplies the types *after* promotions. Lower its expressions to
Checked32.lean before erasing any conversion. Use the existing frontend
for checking the header grammar, scopes, literal parsing and call targets.
This smaller lowering accepts only pure expressions, early returns and
branches with one or two live outputs. It rejects a read without definite
assignment. It deliberately has no fallback to the total word operations.

For the historical comparison we also regenerate the entire word module
from each header. The source of the current header and the byte-exact
reconstruction of its predecessor must give the same module.
"""

import argparse
import difflib
import sys
import tempfile
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tests.oracle import lean_core as c
from tests.oracle.lean_core import ctype, fail, indent, kids, strip
from tools.math32_history import SCALAR, before_shift

OUTPUT = ROOT / "real/AsIfReal/CbrtSource.lean"
ENTRY = "as_if_cbrtf_cr"
TYPES = {"int": "I", "unsigned int": "U", "float": "F"}
CALLS = {
    # Argument kinds, result kind, checked primitive.
    "asif_mc_f2u": ("F", "U", "bits"),
    "asif_mc_u2f": ("U", "F", "fromBits"),
    "__builtin_clz": ("U", "I", "zeros"),
    "fmaf": ("FFF", "F", "fused"),
}
OPS = {
    "I": {"+": "addI", "-": "subI", "*": "mulI", "<<": "shlI", ">>": "shrI"},
    "U": {
        "+": "addU",
        "-": "subU",
        "&": "andU",
        "|": "orU",
        "<<": "shlU",
        ">>": "shrU",
    },
    "F": {"+": "addF", "-": "subF", "*": "mulF", "/": "divF"},
}
TESTS = {
    "U": {"==": "eqU", "<": "ltU", ">=": "leU"},
    "I": {"==": "eqI", ">=": "leI"},
}


def kind(node):
    return TYPES.get(ctype(node)) or fail(node, "checked scalar type")


def var(name):
    # A C variable can never shadow an operation or the branch result.
    return f"v_{name}"


def group(lines):
    return (
        ["(" + lines[0], *[" " + line for line in lines[1:-1]], " " + lines[-1] + ")"]
        if len(lines) > 1
        else ["(" + lines[0] + ")"]
    )


class Lower:
    def __init__(self, function, *, factor=False):
        self.f = function
        self.sites = Counter()
        self.factor = factor
        self.adjustment = None

    def op(self, name, *args):
        self.sites[name] += 1
        return f"({name} {' '.join(args)})"

    def test(self, node, ready):
        n = strip(node)
        if n["kind"] != "BinaryOperator" or kind(n) != "I":
            fail(n, "checked condition")
        a, b = kids(n)
        op = n["opcode"]
        fn = TESTS.get(kind(a), {}).get(op)
        if fn is None or kind(a) != kind(b):
            fail(n, "checked comparison")
        left, right = self.expr(a, ready), self.expr(b, ready)
        if op == ">=":
            left, right = right, left
        return self.op(fn, left, right)

    def expr(self, node, ready):
        n = strip(node)
        k, t, args = n["kind"], kind(n), kids(n)
        if t != kind(node):
            fail(node, "implicit change of type")
        if k == "DeclRefExpr":
            v = n["referencedDecl"]["name"]
            if v not in ready:
                fail(n, f"read without initialization of {v}")
            return var(v)
        if k == "IntegerLiteral" and t in ("I", "U"):
            return f"({'int' if t == 'I' else 'uint'} {c.literal(int(n['value']), 32)})"
        if k == "FloatingLiteral" and t == "F":
            return f"(fp 0x{c.float_word(n['value']):08x}#32)"
        if k == "UnaryOperator" and n["opcode"] == "-" and t in ("I", "F"):
            return self.op("neg" + t, self.expr(args[0], ready))
        if k == "CallExpr":
            name = self.f.callee(n)
            types = "".join(kind(arg) for arg in args[1:])
            if name not in CALLS or CALLS[name][:2] != (types, t):
                fail(n, "checked call")
            return self.op(CALLS[name][2], *(self.expr(arg, ready) for arg in args[1:]))
        if k in ("CStyleCastExpr", "ImplicitCastExpr"):
            if n["castKind"] != "IntegralCast" or {t, kind(args[0])} != {"U", "I"}:
                fail(n, "checked cast")
            return self.op("to" + t, self.expr(args[0], ready))
        if k == "ConditionalOperator":
            test, left, right = args
            if kind(left) != t or kind(right) != t:
                fail(n, "conditional type")
            return self.op(
                "branch",
                self.test(test, ready),
                self.expr(left, ready),
                self.expr(right, ready),
            )
        if k == "BinaryOperator":
            op = n["opcode"]
            a, b = args
            if (
                op not in OPS[t]
                or kind(a) != t
                or kind(b) != ("I" if op in (">>", "<<") else t)
            ):
                fail(n, "checked arithmetic")
            return self.op(OPS[t][op], self.expr(a, ready), self.expr(b, ready))
        fail(n, "checked expression")

    def initializer(self, name, rhs, ready):
        if name != "out_u" or not self.factor:
            return self.expr(rhs, ready)
        # Share precisely the common program. The second addend is a
        # function of q alone and must be present in both source files.
        n = strip(rhs)
        if self.adjustment is not None or n.get("opcode") != "+" or kind(n) != "U":
            fail(n, "exponent adjustment")
        a, b = kids(n)
        if kind(a) != "U" or kind(b) != "U" or c.read(b) != {"q"} or "q" not in ready:
            fail(n, "exponent adjustment arguments")
        self.adjustment = self.expr(b, {"q"})
        return self.op("addU", self.expr(a, ready), "(adjust v_q)")

    def block(self, stmts, ready, outputs=()):
        lines = []
        ready = set(ready)
        for i, n in enumerate(stmts):
            k = n["kind"]
            if k == "ReturnStmt":
                if outputs or i + 1 != len(stmts):
                    fail(n, "nonterminal return")
                return [*lines, self.expr(kids(n)[0], ready)]
            if k == "IfStmt":
                cond, yes, *otherwise = kids(n)
                pred = self.test(cond, ready)
                if self.f.returns(n)[0]:
                    if otherwise or yes["kind"] != "ReturnStmt" or outputs:
                        fail(n, "conditional return")
                    lines.append(f"branch {pred} {self.expr(kids(yes)[0], ready)} <|")
                    continue
                changed = tuple(self.f.writes(n))
                if len(changed) not in (1, 2):
                    fail(n, "branch outputs")
                y = self.block(self.f.body(yes), ready, changed)
                z = self.block(
                    self.f.body(otherwise[0]) if otherwise else [], ready, changed
                )
                lines += [
                    "bind",
                    f"  (branch {pred}",
                    *indent(group(y), 2),
                    *indent(group(z), 2),
                ]
                lines[-1] += ") fun joined =>"
                if len(changed) == 1:
                    lines.append(f"let {var(changed[0])} := joined")
                else:
                    lines += [
                        f"let {var(changed[0])} := first joined",
                        f"let {var(changed[1])} := second joined",
                    ]
                ready.update(changed)
                continue
            if k == "DeclStmt" and len(kids(n)) == 1:
                (decl,) = kids(n)
                if decl["kind"] != "VarDecl" or decl.get("storageClass"):
                    fail(decl, "checked local")
                name, t = decl["name"], kind(decl)
                if not kids(decl):
                    ready.discard(name)
                    continue
                (rhs,) = kids(decl)
            elif k == "BinaryOperator" and n["opcode"] == "=":
                v, rhs = kids(n)
                name, t = c.variable(v), kind(v)
                if not name:
                    fail(v, "checked write")
            else:
                fail(n, "checked statement")
            if t != kind(rhs):
                fail(rhs, "unconverted assignment")
            expr = self.initializer(name, rhs, ready)
            lines.append(f"bind {expr} fun {var(name)} =>")
            ready.add(name)
        if not outputs:
            raise c.Unsupported("missing final result")
        if missing := set(outputs) - ready:
            raise c.Unsupported(f"branch without initialization of {sorted(missing)}")
        end = (
            var(outputs[0])
            if len(outputs) == 1
            else "pair " + " ".join(map(var, outputs))
        )
        return [*lines, end]

    def body(self):
        if (
            self.f.result != "float"
            or [(v["name"], kind(v)) for v in self.f.params] != [("x", "F")]
            or any(c.name(d["name"]) != d["name"] for d in self.f.variables())
        ):
            fail(self.f.node, "checked signature or variable")
        (stmt,) = (n for n in kids(self.f.node) if n["kind"] == "CompoundStmt")
        self.sites.clear()
        self.adjustment = None
        lines = self.block(kids(stmt), {"x"})
        if self.factor and self.adjustment is None:
            fail(stmt, "missing adjustment")
        return indent(lines)


def read(header, *, compare=False):
    core = c.Core(c.parse(str(header)), header)
    f = core.functions[ENTRY]
    if compare:
        if core.text() != c.OUTPUT.read_text():
            raise ValueError("different total word module for " + header.name)
    else:
        f.text()  # Apply the existing frontend checks also to test variants.
    return f


def render():
    current = ROOT / SCALAR
    now = Lower(read(current, compare=True), factor=True)
    with tempfile.TemporaryDirectory() as tmp:
        old = Path(tmp) / SCALAR.name
        old.write_bytes(before_shift(SCALAR, current.read_bytes()))
        past = Lower(read(old, compare=True), factor=True)
    body = now.body()
    if past.body() != body:
        raise ValueError("checked programs differ outside the exponent adjustment")
    return (
        "\n".join(
            [
                "import AsIfReal.Checked32",
                "",
                "/-! Generated by `tests/oracle/checked32.py` from the current and historical headers. -/",
                "",
                "namespace AsIfReal.Checked32.Cbrt",
                "",
                "open AsIf.MathCore",
                "",
                f"def current (v_q : I) : U := {now.adjustment}",
                f"def former (v_q : I) : U := {past.adjustment}",
                "",
                "def program (adjust : I → U) (v_x : F) : F :=",
                *body,
                "",
                "end AsIfReal.Checked32.Cbrt",
                "",
            ]
        ),
        now.sites,
        past.sites,
    )


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    text, now, past = render()
    if args.write:
        OUTPUT.write_text(text)
    present = OUTPUT.read_text()
    if present != text:
        diff = difflib.unified_diff(
            present.splitlines(), text.splitlines(), "tracked", "checked C", n=2
        )
        sys.exit("\n".join(diff) + "\nDifferent checked translation")
    print(
        f"Cube root typed operations={sum(now.values())} current={now['shlI']} former={past['shlI']} signed left shifts"
    )


if __name__ == "__main__":
    main()
