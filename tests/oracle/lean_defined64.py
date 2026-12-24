"""Write, for functions of kernels/math64, when C defines every operation that they execute.

`lean_core64.py` gives a value to each operation. This program walks the same syntax tree and writes
`f_defined`, with the arguments of `f`. It is true if on the path that `f` takes for its arguments

- `__builtin_clz`, `__builtin_clzll` and `__builtin_ctzll` have an argument other than 0,
- a shift is by less than the width, and `<<` of a signed number is of one from 0 and does not
  overflow,
- signed `+`, `-`, `*`, negation, `++` and `--` do not overflow,
- a divisor is not 0,
- the integer part of a `double` that is converted to an integer is a value of that type,
- an index is inside of its array, for each read and each write: a table and its rows, whose length
  is in the C type, or limbs, whose length is that of the list in the model,
- a sum or product of sizes is below 2^64, and a difference of sizes is not negative,
- and the same holds in each function that `f` calls, for the arguments of that call.

Meaning
-------

The theorem about a function `f` of C is

    theorem f_is_defined (fuel : Nat) (x : ...) : f_defined fuel x = true

without a hypothesis, and without `fuel` if `f` has only counted loops. If C executes an operation
that violates a condition above, then `f_defined fuel x` is false for that `x` and every large
`fuel`. For:

- A condition is asked in the state before its statement, with the values of `lean_core64.py`. Until
  the first violation they are the values that C computes. That includes sizes, which are natural
  numbers in the model and `size_t` in C: the conditions on them make both the same.
- It is asked only on the path that is taken: for one arm of `if` and `?:`, and for the right side
  of `&&` and `||` only if C evaluates it.
- `loopD` asks for the conditions of each step of a counted loop, in the state of that step.
- A loop without such a bound (`whileD`, `searchD`), and each function that calls one, has `fuel`.
  The conditions are those of the steps that run within `fuel`. Step `n` is among them for every
  `fuel` above `n`, so "for all `fuel`" reaches every step that C executes, also if the loop would
  never end. That it ends is part of the theorem on the result of the function. If a called function
  needs more fuel, nothing after the call runs within this `fuel`, so no more is asked.
- `m = asif_m64_more(n)` stops the program for `n` above SIZE_MAX/1024. C defines that. `stops n`
  is this case, and nothing after it is asked. If the called function stopped, the conditions after
  the call are still asked, which is more than needed.

`AsIf/Math64/DefinedC.lean` defines these words and proves what they say.

What the theorem does not say
-----------------------------

- That the list above is complete is not a theorem. The program stops at every operation that it
  does not know: signed division, loops with an inclusive end, loops that return, `do`, `switch`.
- `lean_core64.py` checks for the text of the program, not for each path: memory comes only from
  `asif_m64_limbs`, which gives zeros or stops the program. It is freed exactly once and not used
  afterwards, it has one name, and each variable has a value before it is read. So no read is of
  memory without a value, and no pointer is null. `test_lean_core64.py` tests these checks.
- A condition that holds by the program text, such as a shift by a literal, is checked here and not
  written. A function without any condition is named in the comment of its module, and `f_defined`
  is `true` for a public one.
- Conversions between signed and unsigned integers and `>>` of negative numbers are defined by the
  implementation. The `_Static_assert`s in `base.h` check them.
- A `double` outside the range of `float` has no condition. C11 6.3.1.5 leaves that conversion
  undefined, but Annex F (IEC 60559) defines it as a rounding that can give an infinity. The same
  holds for a quotient by the floating-point number 0. So the compiler must follow Annex F here.

How to prove the conditions of a new header
-------------------------------------------

1. Run `lean_core64.py --write` and then this program with `--write`. It takes every header, and
   writes `AsIf/Math64/Defined/NAME.lean`. If it stops, change the C code or teach it the operation,
   with a function in `CASES` and a wrong generator in `WRONG` of `test_lean_defined64.py`.
2. Write `AsIf/Math64/DefinedNAME.lean`, or `real/AsIfReal/Math64/DefinedNAME.lean` if a fact about
   real numbers is needed, such as the size of a `double` before its conversion. Import
   `Defined.NAME` and the modules `Defined...` of the headers that it includes. For each function
   prove `g_defined ... = true`, from hypotheses on its arguments that every caller can meet.
3. Limbs: `AsIf/Math64/DefinedLimbs.lean`. First prove with `simp [f]` that each new function keeps
   the length of the array that it writes, for any arguments, and mark this lemma `@[simp]`. Then
   `unfold f_defined` and `defined`. This tactic splits the goal, applies the lemmas about the
   called functions and leaves what it cannot prove. Add the new lemmas to it with `macro_rules`.
4. Loops: `loopD_true` for a counted loop, `whileD_true` and `searchD_true` for the others. Each
   takes an invariant, which is mostly about lengths. `DefinedLnSide.lean` has an example of each
   but `while`. The number of limbs in a search stays below 2^55, since `asif_m64_more` stops the
   program for a larger one.
5. Numbers: `normalize` and `positive` in `Definedness.lean` for `asif_m64_normalize`, `fitsI32_iff`
   and `fitsI64_iff` for conversions.
6. End with the theorem on the public function, without hypotheses.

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
STEMS = sorted(p.stem for p in core64.HEADERS.glob("*.h"))
OVERFLOW = {"+": "saddOverflow", "-": "ssubOverflow", "*": "smulOverflow"}
NONZERO = {"__builtin_clz", "__builtin_clzll", "__builtin_ctzll"}
COMPARE = ("==", "!=", "<", "<=", ">", ">=")
FITS = {"d2i32": "fitsI32", "d2i64": "fitsI64"}


def both(needs, tail):
    """The conditions, and then the lines of `tail`. No lines stand for `true`."""
    needs = list(dict.fromkeys(needs))
    if not tail:
        return [f"{n}{' &&' if i + 1 < len(needs) else ''}" for i, n in enumerate(needs)]
    return [*(f"{n} &&" for n in needs), *tail]


def followed(lines, tail):
    """The same for conditions that are more than one line."""
    return [*lines[:-1], f"{lines[-1]} &&", *tail] if lines and tail else [*lines, *tail]


def length(node):
    """The number of elements of an array whose type has it, as for tables and their rows."""
    while node["kind"] == "ParenExpr" or (
        node["kind"] == "ImplicitCastExpr" and node["castKind"] == "ArrayToPointerDecay"
    ):
        node = kids(node)[0]
    t = node["type"]["qualType"]
    return None if "*" in t else (base.sizes(t) or [None])[0]


def value(node):
    """The value of a literal, which no cast changes: `lean_core64.py` refuses one that does."""
    node = strip(node)
    if node["kind"] in ("ImplicitCastExpr", "CStyleCastExpr") and node["castKind"] == "IntegralCast":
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
            return [*inside(), *self.index(*kids(node))]
        if kind == "CallExpr":
            return self.call(node)
        if kind == "ConditionalOperator":
            c, a, b = kids(node)
            return [*self.needs(c), *self.when(c, self.needs(a), self.needs(b))]
        if kind in ("ImplicitCastExpr", "CStyleCastExpr"):
            if node["castKind"] == "FloatingToIntegral":
                # The term is `(d2i32 x)` or `(d2i64 x)`.
                fn, x = self.term(node)[1:-1].split(" ", 1)
                return [*inside(), f"({FITS[fn]} {x})"]
            if node["castKind"] not in ("IntegralCast", "IntegralToFloating", "FloatingCast"):
                self.refuse(node, f"cast {node['castKind']}")
            if node["castKind"] == "FloatingCast" and ctype(node) == "float":
                self.all.annex = True
            return inside()
        if kind == "UnaryOperator" and node["opcode"] in ("-", "~", "!"):
            a = kids(node)[0]
            if node["opcode"] == "-" and ctype(node) in core64.SIGNED and value(a) is None:
                return [*inside(), f"(!(BitVec.negOverflow {self.term(a)}))"]
            return inside()
        if kind == "BinaryOperator":
            return self.binary(node["opcode"], node, *kids(node))
        self.refuse(node, "expression")
        return inside()

    def index(self, table, index):
        """An index into an array, whose length is in its type or that of the list in the model."""
        n, i = length(table), value(index)
        if n is not None and i is not None:
            if i >= n:
                fail(index, "index outside of the array")
            return []
        if i is None:
            sized = self.f.sized(index)
            i = self.text_of(self.f.size, index) if sized else f"{self.term(index)}.toNat"
        return [f"(Nat.blt {i} {f'{self.term(table)}.length' if n is None else n})"]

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
        if fn in (core64.MEMORY, core64.FREE):
            return needs
        if fn == core64.BY_SIZE:
            r, n, d = self.term(args[0]), *(self.text_of(self.f.size, a) for a in args[1:])
            return [*needs, f"(asif_m64_div_limb_defined {r} {n} (BitVec.ofNat 64 {d}))"]
        if fn not in self.f.core.functions:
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
        if self.f.sized(a) or self.f.sized(b):
            return [*needs, *self.sizes(op, a, b)]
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
                x = f"{self.term(a)}.toNat" if value(a) is None else value(a)
                needs.append(f"(Nat.blt ({x} <<< {n}) (2^{width - 1}))")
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

    def sizes(self, op, a, b):
        """The model has natural numbers, which agree with `size_t` under these conditions."""
        x, y = (self.text_of(self.f.size, c) for c in (a, b))
        if op in ("+", "*"):
            return [f"(inSize ({x} {op} {y}))"]
        if op == "-":
            return [f"(Nat.ble {y} {x})"]
        if value(b) == 0:
            fail(b, "division by zero")
        return [] if value(b) else [f"({y} != 0)"]

    # Statements

    def doubled(self, node):
        """The size `n` of a statement `m = asif_m64_more(n)`, which can stop the program."""
        kind, found = node["kind"], None
        if kind == "DeclStmt" and len(kids(node)) == 1 and kids(kids(node)[0]):
            found = strip(kids(kids(node)[0])[0])
        if kind == "BinaryOperator" and node["opcode"] == "=":
            found = strip(kids(node)[1])
        if found and found["kind"] == "CallExpr" and self.f.callee(found) == core64.MORE:
            return kids(found)[1]
        return None

    def simple(self, node):
        """The conditions of a statement without control flow, or None."""
        kind = node["kind"]
        if kind == "NullStmt":
            return []
        if (n := self.doubled(node)) is not None:
            return self.needs(n)
        if kind == "DeclStmt":
            return [n for d in kids(node) for c in kids(d) for n in self.needs(c)]
        if kind == "BinaryOperator" and node["opcode"] == "=":
            return [n for c in kids(node) for n in self.needs(c)]
        if kind == "CompoundAssignOperator":
            return self.binary(node["opcode"][:-1], node, *kids(node))
        if kind == "UnaryOperator" and node["opcode"] in ("++", "--"):
            a = kids(node)[0]
            if self.f.sized(a):
                v = self.text_of(self.f.size, a)
                return [f"(inSize ({v} + 1))" if node["opcode"] == "++" else f"(Nat.ble 1 {v})"]
            if ctype(a) in core64.SIGNED:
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
        bound = self.f.binding(node) if kind != "ReturnStmt" else None
        if bound:
            return self.bind(*bound, self.block(tail, rest))
        simple = self.simple(node)
        if simple is not None:
            after = self.block(tail, rest)
            lines = [*self.f.block([node], lambda: []), *after] if after else []
            if lines and (n := self.doubled(node)) is not None:
                stop = f"cond (stops {self.text_of(self.f.size, n)})"
                lines = [stop, *base.paren(["true"]), *base.paren(lines)]
            return both(simple, lines)
        if kind == "ReturnStmt":
            return both([n for c in kids(node) for n in self.needs(c)], [])
        if kind == "CompoundStmt":
            return self.block([*kids(node), *tail], rest)
        if kind == "IfStmt":
            return self.branch(node, tail, rest)
        if kind == "ForStmt" and self.f.endless(node):
            return self.forever(node)
        if kind == "ForStmt":
            return self.repeat(node, tail, rest)
        if kind == "WhileStmt":
            return self.while_loop(node, tail, rest)
        self.refuse(node, "statement")
        return self.block(tail, rest)

    def bind(self, v, call, after):
        """`v = f(...)` for a function with a loop without bound. No result: nothing runs later."""
        needs = self.call(call)
        if not after:
            return both(needs, [])
        term, outs = self.f.call(call, [])
        names = base.pack([*([v] if v else []), *outs])
        return both(needs, [
            f"match {term} with", "| none => true", f"| some {names} =>", *base.indent(after)
        ])  # fmt: skip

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

    def steady(self, node):
        """The program must not stop inside of a loop that the model goes on with."""
        for n in self.f.nodes(node):
            if n["kind"] == "CallExpr" and self.f.callee(n) == core64.MORE:
                fail(n, "asif_m64_more inside of a loop")

    def repeat(self, node, tail, rest):
        """The conditions of step `k` for the state before it, for every `k`."""
        if self.f.returns(node)[0]:
            self.refuse(node, "loop that returns")
            return self.block(tail, rest)
        init, test, _, body = kids(node)
        self.steady(node)
        # The counter stays between its bounds, so moving it does not overflow.
        if test["opcode"] not in ("<", ">"):
            self.refuse(node, "loop with an inclusive end")
        written = self.f.block([node], lambda: [])
        state = base.pack(self.f.writes(body, [kids(init)[0]["name"]]))
        if written[0] != f"let {state} := loop (fun k {state} =>" or not (
            written[-1].startswith("  ) ") and written[-1].endswith(f" {state}")
        ):
            fail(node, "loop")
        lines = both([*self.needs(kids(kids(init)[0])[0]), *self.needs(kids(test)[1])], [])
        each = self.block(self.f.body(body), lambda: [])
        after = self.block(tail, rest)
        if each:
            lines = both(lines, [
                f"loopD (fun k {state} =>",
                *written[1:-1],
                f"  ) (fun k {state} =>",
                *base.indent([written[1].strip(), *each], 2),
                written[-1],
            ])  # fmt: skip
        return followed(lines, [*written, *after] if after else [])

    def while_loop(self, node, tail, rest):
        """The conditions of the test and of the body, for the steps that run within `fuel`."""
        test, body = kids(node)
        self.steady(node)
        written = self.f.while_loop(node, [], lambda: [])
        end = written.index("| none => none")
        state = base.pack(self.f.writes(body))
        given = f"(fun {state} =>"
        head = f"match whileM {given} "
        if not written[0].startswith(head) or written[end - 1] != f"  ) fuel {state} with":
            fail(node, "loop")
        test_d, each = both(self.needs(test), []), self.block(self.f.body(body), lambda: [])
        after = self.block(tail, rest)
        lines = []
        if test_d or each:
            lines = [
                f"whileD {given} {written[0][len(head):].removesuffix(f' {given}')} {given}",
                *base.indent(test_d or ["true"], 2),
                f"  ) {given}",
                *written[1 : end - 1],
                f"  ) {given}",
                *base.indent(each or ["true"], 2),
                f"  ) fuel {state}",
            ]
        go = [*written[:end], "| none => true", f"| some {state} =>", *base.indent(after)]
        return followed(lines, go if after else [])

    def forever(self, node):
        """The conditions of the steps of `for (T v = a;; v = b)` that run within `fuel`."""
        init, _, _, step, body = node["inner"]
        self.steady(body)
        written = self.f.forever(node, [])
        end = next(i for i, line in enumerate(written) if line.startswith("  ) "))
        given = written[0].removeprefix("searchM ")
        v = base.name(kids(init)[0]["name"])
        if self.f.mentions(self.f.node, "go"):
            fail(node, "variable with the name go")
        each = self.block(self.f.body(body), lambda: [])
        # `go` stands for the steps after this one.
        move = self.block([step], lambda: [f"go {v}"])
        lines = [
            f"searchD {given}",
            *written[1:end],
            f"  ) {given}",
            *base.indent(each or ["true"], 2),
            f"  ) (fun go {given.removeprefix('(fun ')}",
            *base.indent(move, 2),
            written[-1],
        ]
        return both(self.needs(kids(kids(init)[0])[0]), lines if each or self.simple(step) else [])


class All:
    """The conditions of all functions of one header, with those that they call."""

    def __init__(self, core, kind=Defined):
        self.core, self.kind, self.known, self.annex = core, kind, {}, False

    def lines(self, f):
        if f.name not in self.known:
            # Refuses what `lean_core64.py` does not translate, and wrong uses of memory.
            f.text()
            f.fresh = 0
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
            if f.partial:
                given = ["(fuel : Nat)", *given]
            functions += [f"def {f.name}_defined {' '.join(given)} : Bool :=",
                          *base.indent(lines), ""]  # fmt: skip
        note = base.wrap(f"No operation of these functions needs a condition: {', '.join(plain)}.")
        return "\n".join([
            "import AsIf.Math64.DefinedC",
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
