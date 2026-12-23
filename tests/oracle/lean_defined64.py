"""Write, for functions of kernels/math64, when C defines every operation that they execute.

`lean_core64.py` gives a value to each operation. This program walks the same syntax tree and
writes `f_defined`, which is true if on the path that `f` takes for its arguments

- `__builtin_clzll` and `__builtin_ctzll` have an argument other than 0,
- a shift is by less than the width, and `<<` of a signed number is of one from 0 and does not
  overflow,
- signed `+`, `-`, `*` and negation do not overflow,
- a divisor is not 0,
- an index is inside of its table,
- and the same holds in each function that `f` calls.

The values in between are the text of `lean_core64.py`. A condition that holds by the program text,
such as a shift by a literal, is checked here and not written. A function without any condition is
named in the comment of its module, and `f_defined` is `true` for a public one. Everything else
stops this program: conversions from floating point to integers, arithmetic on sizes, limbs, and
loops without a bound.

A `double` outside the range of `float` has no condition. C11 6.3.1.5 leaves that conversion
undefined, but Annex F (IEC 60559) defines it as a rounding that can give an infinity. The same
holds for a quotient by the floating-point number 0. So the compiler must follow Annex F here.

  python3 -B tests/oracle/lean_defined64.py [--write]
"""

import argparse
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tests.oracle import lean_core as base
from tests.oracle import lean_core64 as core64
from tests.oracle.lean_core import Unsupported, ctype, fail, kids, strip

OUTPUT = ROOT / "AsIf/Math64/Defined"
STEMS = ["wide", "cbrt", "rsqrt", "fmaf", "hypotf", "fmodf"]
OVERFLOW = {"+": "saddOverflow", "-": "ssubOverflow", "*": "smulOverflow"}
NONZERO = {"__builtin_clz", "__builtin_clzll", "__builtin_ctzll"}
COMPARE = ("==", "!=", "<", "<=", ">", ">=")


def both(needs, tail):
    """The conditions, and then the lines of `tail`. No lines stand for `true`."""
    if not tail:
        return [f"{n}{' &&' if i + 1 < len(needs) else ''}" for i, n in enumerate(needs)]
    return [*(f"{n} &&" for n in needs), *tail]


def value(node):
    """The value of a literal, which no cast changes: `lean_core64.py` refuses one that does."""
    node = strip(node)
    if node["kind"] == "ImplicitCastExpr" and node["castKind"] == "IntegralCast":
        return value(kids(node)[0])
    return int(node["value"]) if node["kind"] == "IntegerLiteral" else None


class Defined:
    """The conditions of one function."""

    def __init__(self, function, all_defined):
        self.f, self.all = function, all_defined

    def refuse(self, node, what):
        fail(node, what)

    def text_of(self, write, node):
        pre = []
        text = write(node, pre)
        if pre:
            fail(node, "a call that writes inside an expression")
        return text

    def term(self, node):
        return self.text_of(self.f.expr, node)

    def when(self, c, yes, no):
        if not yes and not no:
            return []
        a, b = (f"({' && '.join(x)})" if x else "true" for x in (yes, no))
        return [f"(cond {self.text_of(self.f.cond, c)} {a} {b})"]

    # Expressions

    def needs(self, node):
        node = strip(node)
        kind = node["kind"]
        inside = lambda: [n for c in kids(node) for n in self.needs(c)]
        if kind in ("IntegerLiteral", "FloatingLiteral", "DeclRefExpr"):
            return []
        if kind in ("MemberExpr", "CompoundLiteralExpr", "InitListExpr"):
            return inside()
        if kind == "ArraySubscriptExpr":
            table, index = kids(node)
            sized = self.f.sized(index)
            i = self.text_of(self.f.size, index) if sized else f"{self.term(index)}.toNat"
            return [*inside(), f"(Nat.blt {i} {self.term(table)}.length)"]
        if kind == "CallExpr":
            return self.call(node)
        if kind == "ConditionalOperator":
            c, a, b = kids(node)
            return [*self.needs(c), *self.when(c, self.needs(a), self.needs(b))]
        if kind in ("ImplicitCastExpr", "CStyleCastExpr"):
            if node["castKind"] not in ("IntegralCast", "IntegralToFloating", "FloatingCast"):
                self.refuse(node, f"cast {node['castKind']}")
            if node["castKind"] == "FloatingCast" and ctype(node) == "float":
                self.all.annex = True
            return inside()
        if kind == "UnaryOperator" and node["opcode"] in ("-", "~", "!"):
            a = kids(node)[0]
            if node["opcode"] == "-" and ctype(node) in core64.SIGNED:
                return [*inside(), f"(!(BitVec.negOverflow {self.term(a)}))"]
            return inside()
        if kind == "BinaryOperator":
            return self.binary(node["opcode"], node, *kids(node))
        self.refuse(node, "expression")
        return inside()

    def call(self, node):
        fn, args = self.f.callee(node), kids(node)[1:]
        if fn == "__builtin_expect":
            return self.needs(args[0])
        needs = [n for a in args for n in self.needs(a)]
        if fn in NONZERO:
            a = args[0]
            return [*needs, f"({self.term(a)} != 0#{core64.WIDTH[ctype(a)]})"]
        if fn in core64.SAME or fn.removeprefix("__builtin_") in core64.LIBRARY:
            return needs
        if fn not in self.f.core.functions or self.f.is_partial(node):
            self.refuse(node, f"call of {fn}")
            return needs
        if not self.all.lines(self.f.core.functions[fn]):
            return needs
        term, _ = self.f.call(node, [])
        return [*needs, term.replace(f"({fn} ", f"({fn}_defined ", 1)]

    def binary(self, op, node, a, b):
        """Also for `a op= b`, where `node` is the assignment."""
        if op in ("&&", "||"):
            later = self.needs(b)
            yes, no = (later, []) if op == "&&" else ([], later)
            return [*self.needs(a), *self.when(a, yes, no)]
        needs = [*self.needs(a), *self.needs(b)]
        if op in COMPARE:
            return needs
        if self.f.sized(node) or self.f.sized(a) or self.f.sized(b):
            self.refuse(node, "arithmetic on sizes")
            return needs
        t = ctype(node)
        if t in ("float", "double"):
            return needs
        width, signed = core64.WIDTH[t], t in core64.SIGNED
        literal = value(b)
        if op in ("<<", ">>"):
            if literal is None:
                n = f"{self.term(b)}.toNat"
                needs.append(f"(Nat.blt {n} {width})")
            elif literal < width:
                n = str(literal)
            else:
                fail(node, "shift by the width or more")
            if op == "<<" and signed:
                needs.append(f"(Nat.blt ({self.term(a)}.toNat <<< {n}) (2^{width - 1}))")
            return needs
        if op in ("/", "%"):
            if signed:
                self.refuse(node, "signed division")
            if literal == 0:
                fail(node, "division by zero")
            return needs if literal else [*needs, f"({self.term(b)} != 0#{width})"]
        if op in OVERFLOW:
            if signed:
                needs.append(f"(!(BitVec.{OVERFLOW[op]} {self.term(a)} {self.term(b)}))")
            return needs
        if op not in ("&", "|", "^"):
            self.refuse(node, f"operator {op}")
        return needs

    # Statements

    def simple(self, node):
        """The conditions of a statement without control flow, or None."""
        kind = node["kind"]
        if kind == "NullStmt":
            return []
        if kind == "DeclStmt":
            return [n for d in kids(node) for c in kids(d) for n in self.needs(c)]
        if kind == "BinaryOperator" and node["opcode"] == "=":
            return [n for c in kids(node) for n in self.needs(c)]
        if kind == "CompoundAssignOperator":
            return self.binary(node["opcode"][:-1], node, *kids(node))
        if kind == "UnaryOperator" and node["opcode"] in ("++", "--"):
            a = kids(node)[0]
            if self.f.sized(a):
                self.refuse(node, "arithmetic on sizes")
            elif ctype(a) in core64.SIGNED:
                fn = OVERFLOW[node["opcode"][0]]
                one = f"1#{core64.WIDTH[ctype(a)]}"
                return [*self.needs(a), f"(!(BitVec.{fn} {self.term(a)} {one}))"]
            return self.needs(a)
        if kind == "CallExpr":
            return self.call(node)
        return None

    def block(self, stmts, rest):
        if not stmts:
            return rest()
        node, tail = stmts[0], stmts[1:]
        kind = node["kind"]
        if kind == "DeclStmt" and len(kids(node)) > 1:
            parts = [{**node, "inner": [d]} for d in kids(node)]
            return self.block([*parts, *tail], rest)
        simple = self.simple(node)
        if simple is not None:
            after = self.block(tail, rest)
            return both(simple, [*self.f.block([node], lambda: []), *after] if after else [])
        if kind == "ReturnStmt":
            return both([n for c in kids(node) for n in self.needs(c)], [])
        if kind == "CompoundStmt":
            return self.block([*kids(node), *tail], rest)
        if kind == "IfStmt":
            return self.branch(node, tail, rest)
        if kind == "ForStmt" and not self.f.endless(node):
            return self.repeat(node, tail, rest)
        self.refuse(node, "statement")
        return self.block(tail, rest)

    def branch(self, node, tail, rest):
        parts = kids(node)
        c = self.text_of(self.f.cond, parts[0])
        yes, no = self.f.body(parts[1]), self.f.body(parts[2]) if len(parts) > 2 else []
        after = lambda: self.block(tail, rest)
        leaves = self.f.returns(node)[0]
        inner = after if leaves else lambda: []
        a, b = self.block(yes, inner), self.block(no, inner)
        lines = [f"cond {c}", *base.paren(a or ["true"]), *base.paren(b or ["true"])]
        if not a and not b:
            lines = []
        if not leaves:
            follow = after()
            if follow:
                follow = [*self.f.block([node], lambda: []), *follow]
            if lines and follow:
                lines = ["(" + lines[0], *lines[1:-1], lines[-1] + ") &&"]
            lines += follow
        return both(self.needs(parts[0]), lines)

    def repeat(self, node, tail, rest):
        """The conditions of step `k` for the state before it, for every `k`."""
        if self.f.returns(node)[0]:
            self.refuse(node, "loop that returns")
            return self.block(tail, rest)
        _, test, step, body = kids(node)
        # The counter stays between its bounds, so moving it does not overflow.
        if test["opcode"] not in ("<", ">"):
            self.refuse(node, "loop with an inclusive end")
        written = self.f.block([node], lambda: [])
        state = base.pack(self.f.writes(body, [kids(kids(node)[0])[0]["name"]]))
        if written[0] != f"let {state} := loop (fun k {state} =>" or not (
            written[-1].startswith("  ) ") and written[-1].endswith(f" {state}")
        ):
            fail(node, "loop")
        count = written[-1][4 : -len(state) - 1]
        index = written[1].strip()
        lines = both([*self.needs(kids(kids(kids(node)[0])[0])[0]), *self.needs(kids(test)[1])], [])
        each = self.block(self.f.body(body), lambda: [])
        if each:
            lines = both(lines, [
                f"((List.range {count}).all fun k =>",
                *base.indent([*written[:-1], f"  ) k {state}", index, *each], 2),
            ])  # fmt: skip
            lines[-1] += ")"
        after = self.block(tail, rest)
        if after and lines:
            lines[-1] += " &&"
        return [*lines, *written, *after] if after else lines


class All:
    """The conditions of all functions of one header, with those that they call."""

    def __init__(self, core, kind=Defined):
        self.core, self.kind, self.known, self.annex = core, kind, {}, False

    def lines(self, f):
        if f.name not in self.known:
            code = next(c for c in kids(f.node) if c["kind"] == "CompoundStmt")
            self.known[f.name] = self.kind(f, self).block(kids(code), lambda: [])
        return self.known[f.name]

    def text(self):
        header, functions, plain = self.core.header, [], []
        for node in self.core.order:
            if node["kind"] != "FunctionDecl":
                continue
            f = self.core.functions[node["name"]]
            lines = self.lines(f)
            if not lines:
                plain.append(f.name)
                if not f.name.startswith("as_if_"):
                    continue
                lines = ["true"]
            given = [f"({base.name(p['name'])} : {f.lean_type(p['type']['qualType'])})"
                     for p in f.params]  # fmt: skip
            functions += [f"def {f.name}_defined {' '.join(given)} : Bool :=",
                          *base.indent(lines), ""]  # fmt: skip
        note = base.wrap(f"No operation of these functions needs a condition: {', '.join(plain)}.")
        return "\n".join([
            f"import AsIf.Math64.Source.{header.module}",
            *(f"import AsIf.Math64.Defined.{core64.Header(core64.HEADERS / f'{u}.h').module}"
              for u in header.uses if u in STEMS),
            "",
            "/-! Written by `tests/oracle/lean_defined64.py` from "
            f"`kernels/math64/{header.stem}.h`. Do not edit.",
            *([""] + [line.strip() for line in note] if plain else []),
            *(["", "A `double` outside the range of `float` rounds as in Annex F of C11."]
              if self.annex else []),
            "-/",
            "",
            "set_option linter.unusedVariables false",
            "",
            "namespace AsIf.Math64",
            "",
            *functions,
            "end AsIf.Math64",
            "",
        ])  # fmt: skip


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--write", action="store_true")
    write = parser.parse_args().write
    texts = {}
    for stem in STEMS:
        header = core64.Header(core64.HEADERS / f"{stem}.h")
        try:
            tree = base.parse(str(header.path.relative_to(ROOT)))
            texts[OUTPUT / f"{header.module}.lean"] = All(core64.Core(header, tree)).text()
        except Unsupported as error:
            sys.exit(f"lean_defined64: {header.path.name}: {error}")
    tracked = set(OUTPUT.glob("*.lean"))
    if write:
        OUTPUT.mkdir(exist_ok=True)
        for path, text in texts.items():
            path.write_text(text)
    for path, text in texts.items():
        if not path.is_file() or path.read_text() != text:
            sys.exit(f"{path.name}: the conditions are not those of the C source.")
    if tracked - set(texts):
        sys.exit(f"modules without a header: {sorted(p.name for p in tracked - set(texts))}")
    print(f"conditions of {len(texts)} headers")


if __name__ == "__main__":
    main()
