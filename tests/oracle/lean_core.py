"""Translate the binary32 math core from C to Lean.

Clang parses kernels/x86_64/math_core_cr.h, so every implicit conversion and every
type is explicit in the tree that this program reads. Each C function becomes one Lean
definition over the operations in AsIf/MathCore/C.lean. A construct that is not listed
here stops the translation.

  python3 -B tests/oracle/lean_core.py            compare with the tracked file
  python3 -B tests/oracle/lean_core.py --write    replace it

The translation is trusted. `lean_core_run.py` compares both programs on real inputs.
"""

import argparse
import difflib
import json
import re
import struct
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HEADER = "kernels/x86_64/math_core_cr.h"
OUTPUT = ROOT / "AsIf/MathCore/Source.lean"

FLOAT = {"float"}
UNSIGNED = {"unsigned int": 32, "uint32_t": 32, "uint64_t": 64}
UNSIGNED |= {"unsigned long long": 64, "unsigned long": 64}
SIGNED = {"int": 32, "long": 64}
WIDTH = UNSIGNED | SIGNED
# A cast between a float and its encoding does nothing to a word.
SAME = {"asif_mc_f2u", "asif_mc_u2f"}
LIBRARY = {"fmaf", "rintf", "floorf", "fabsf", "sqrtf"}
KEYWORDS = {"at", "by", "end", "from", "fun", "have", "in", "open", "show", "then"}
KEYWORDS |= {"where", "with", "local", "mut", "do", "loop", "search", "bit", "put"}


class Unsupported(Exception):
    pass


def fail(node, why="construct"):
    where = node.get("range", {}).get("begin", {})
    raise Unsupported(
        f"{why}: {node.get('kind')} near line {where.get('line')} {where}"
    )


def float_word(text):
    """The nearest binary32 word to a decimal literal, computed exactly."""
    value = Fraction(text)
    if value == 0:
        return 0
    if value < 0:
        raise Unsupported("negative literal")
    e = -149
    while value / Fraction(2) ** e >= 1 << 24:
        e += 1
    scaled = value / Fraction(2) ** e
    m = scaled.numerator // scaled.denominator
    rest = scaled - m
    m += rest > Fraction(1, 2) or (rest == Fraction(1, 2) and m & 1)
    word = m if e == -149 else ((e + 150) << 23) + (m - (1 << 23))
    if struct.unpack("<f", struct.pack("<I", word))[0] != m * 2.0**e:
        raise Unsupported(f"literal {text}")
    return word


def kids(node):
    return [c for c in node.get("inner", []) if c]


def sizes(t):
    return [int(n) for n in re.findall(r"\[(\d+)\]", t)]


def ctype(node):
    t = node["type"].get("desugaredQualType", node["type"]["qualType"])
    t = node["type"]["qualType"] if "AsIfDF" in node["type"]["qualType"] else t
    return re.sub(r"\bconst\b\s*", "", t).strip()


def literal(value, bits):
    return f"0x{value:x}#{bits}" if value >= 1024 else f"{value}#{bits}"


def canonical(t):
    return t.get("desugaredQualType", t["qualType"])


def strip(node):
    """Skip parentheses and the casts that change nothing."""
    while node["kind"] == "ParenExpr" or (
        node["kind"] in ("ImplicitCastExpr", "CStyleCastExpr")
        and node["castKind"]
        in ("LValueToRValue", "NoOp", "FunctionToPointerDecay", "BuiltinFnToFnPtr",
            "ArrayToPointerDecay")
    ):  # fmt: skip
        node = kids(node)[0]
    return node


def name(text):
    return f"«{text}»" if text in KEYWORDS else text


def pack(items):
    items = list(items)
    return items[0] if len(items) == 1 else "(" + ", ".join(items) + ")"


class Function:
    """One C function. Variables are rebound, so a name always has its latest value."""

    def __init__(self, node, core):
        self.node, self.core = node, core
        self.name = node["name"]
        self.params = [c for c in kids(node) if c["kind"] == "ParmVarDecl"]
        self.outs = [p["name"] for p in self.params if self.is_out(p)]
        self.result = node["type"]["qualType"].split("(")[0].strip()
        self.fresh = 0

    @staticmethod
    def is_out(p):
        return (
            p["type"]["qualType"].endswith("*") and "const" not in p["type"]["qualType"]
        )

    def new(self, stem):
        self.fresh += 1
        return f"{stem}{self.fresh}"

    # Types

    def lean_type(self, c):
        c = re.sub(r"\bconst\b\s*", "", c).strip()
        if c in FLOAT or c in WIDTH:
            return "W" if WIDTH.get(c, 32) == 32 else "W64"
        if c == "AsIfDF":
            return "DF"
        if re.fullmatch(r"uint32_t \(\*\)\[\d+\]", c):
            return "List (List W)"
        if re.fullmatch(r"uint32_t ?(\*|\[\d+\])", c):
            return "List W"
        raise Unsupported(f"type {c}")

    # Expressions. `pre` collects the calls that also write through a pointer.

    def cond(self, node, pre):
        node = strip(node)
        kind = node["kind"]
        if (
            kind in ("ImplicitCastExpr", "CStyleCastExpr")
            and node["castKind"] == "IntegralCast"
        ):
            return self.cond(kids(node)[0], pre)
        if kind == "CallExpr" and self.callee(node) == "__builtin_expect":
            return self.cond(kids(node)[1], pre)
        if kind == "UnaryOperator" and node["opcode"] == "!":
            return f"(!{self.cond(kids(node)[0], pre)})"
        if kind == "BinaryOperator":
            op = node["opcode"]
            a, b = kids(node)
            if op in ("&&", "||"):
                return f"({self.cond(a, pre)} {op} {self.cond(b, pre)})"
            if op in ("==", "!=", "<", "<=", ">", ">="):
                return self.compare(op, a, b, pre)
        t = ctype(node)
        if t not in WIDTH:
            fail(node, "condition")
        return f"({self.expr(node, pre)} != 0)"

    def compare(self, op, a, b, pre):
        t = ctype(a)
        if t != ctype(b):
            fail(a, f"comparison of {t} and {ctype(b)}")
        logical = {"BinaryOperator", "UnaryOperator"}
        if op == "==" and all(
            strip(c)["kind"] in logical
            and strip(c).get("opcode") in ("<", ">", "<=", ">=")
            for c in (a, b)
        ):
            return f"({self.cond(a, pre)} == {self.cond(b, pre)})"
        x, y = self.expr(a, pre), self.expr(b, pre)
        if op in (">", ">="):
            x, y, op = y, x, {">": "<", ">=": "<="}[op]
        if t in FLOAT:
            fn = {"<": "flt", "<=": "fle", "==": "feq"}.get(op)
            return f"({fn} {x} {y})" if fn else f"(!(feq {x} {y}))"
        if op in ("==", "!="):
            return f"({x} {op} {y})"
        fn = ("s" if t in SIGNED else "u") + {"<": "lt", "<=": "le"}[op]
        return f"(BitVec.{fn} {x} {y})"

    def callee(self, node):
        return strip(kids(node)[0])["referencedDecl"]["name"]

    def call(self, node, pre):
        """The call as a term, and the variables that it writes through pointers."""
        fn, args = self.callee(node), kids(node)[1:]
        if fn in SAME:
            return self.expr(args[0], pre), []
        if fn in ("__builtin_clz", "__builtin_clzll"):
            return f"({fn[10:]} {self.expr(args[0], pre)})", []
        if fn in LIBRARY:
            return f"({fn} {' '.join(self.expr(a, pre) for a in args)})", []
        if fn not in self.core.functions:
            fail(node, f"call of {fn}")
        target = self.core.functions[fn]
        given, outs = [], []
        for p, a in zip(target.params, args, strict=True):
            if target.is_out(p):
                a = strip(a)
                if a["kind"] == "UnaryOperator" and a["opcode"] == "&":
                    a = strip(kids(a)[0])
                if a["kind"] != "DeclRefExpr":
                    fail(a, "pointer argument")
                outs.append(name(a["referencedDecl"]["name"]))
            else:
                given.append(self.expr(a, pre))
        return f"({fn} {' '.join(given)})", outs

    def expr(self, node, pre):
        node = strip(node)
        kind = node["kind"]
        if kind == "IntegerLiteral":
            return literal(int(node["value"]), WIDTH[ctype(node)])
        if kind == "FloatingLiteral":
            if ctype(node) not in FLOAT:
                fail(node, "literal type")
            return f"0x{float_word(node['value']):08x}#32"
        if kind == "DeclRefExpr":
            ref = node["referencedDecl"]
            if ref["kind"] == "EnumConstantDecl":
                return f"{self.core.enums[ref['name']]}#32"
            return name(ref["name"])
        if kind == "MemberExpr":
            return f"{self.expr(kids(node)[0], pre)}.{node['name']}"
        if kind == "ArraySubscriptExpr":
            table, index = kids(node)
            t = ctype(node)
            fn = "at2" if "[" in t else "at64" if WIDTH.get(t) == 64 else "at1"
            return f"({fn} {self.expr(table, pre)} {self.expr(index, pre)})"
        if kind == "CompoundLiteralExpr":
            return self.expr(kids(node)[0], pre)
        if kind == "InitListExpr":
            t = ctype(node)
            items = [self.expr(c, pre) for c in kids(node)]
            if t == "AsIfDF" and len(items) == 2:
                return f"(DF.mk {items[0]} {items[1]})"
            if self.lean_type(t) == "List W" and [len(items)] == sizes(t):
                return "[" + ", ".join(items) + "]"
            fail(node, "initializer")
        if kind == "CallExpr":
            if self.callee(node) == "__builtin_expect":
                return self.expr(kids(node)[1], pre)
            term, outs = self.call(node, pre)
            if not outs:
                return term
            v = self.new("r")
            pre.append(f"let ({', '.join([v, *outs])}) := {term}")
            return v
        if kind == "ConditionalOperator":
            c, a, b = kids(node)
            return f"(cond {self.cond(c, pre)} {self.expr(a, pre)} {self.expr(b, pre)})"
        if kind in ("ImplicitCastExpr", "CStyleCastExpr"):
            return self.cast(node, pre)
        if kind == "UnaryOperator":
            return self.unary(node, pre)
        if kind == "BinaryOperator":
            return self.binary(node["opcode"], node, *kids(node), pre)
        fail(node, "expression")

    def cast(self, node, pre):
        inner = kids(node)[0]
        to, of = ctype(node), ctype(inner)
        x = self.expr(inner, pre)
        if node["castKind"] == "IntegralCast":
            if WIDTH[to] == WIDTH[of]:
                return x
            fn = "setWidth" if WIDTH[to] < WIDTH[of] or of in UNSIGNED else "signExtend"
            return f"(BitVec.{fn} {WIDTH[to]} {x})"
        if node["castKind"] == "IntegralToFloating" and WIDTH[of] == 32 and to in FLOAT:
            return f"({'ofInt' if of in SIGNED else 'ofUInt'} {x})"
        if node["castKind"] == "FloatingToIntegral" and to == "int":
            return f"(toInt {x})"
        fail(node, f"cast {node['castKind']}")

    def unary(self, node, pre):
        op, a = node["opcode"], kids(node)[0]
        if op == "*":
            return self.expr(a, pre)
        if op == "!":
            return f"(bit {self.cond(node, pre)})"
        x = self.expr(a, pre)
        if op == "-":
            return f"(fneg {x})" if ctype(node) in FLOAT else f"(-{x})"
        if op == "~":
            return f"(~~~{x})"
        fail(node, f"operator {op}")

    def binary(self, op, node, a, b, pre):
        t = ctype(node)
        if op in ("&&", "||", "==", "!=", "<", "<=", ">", ">="):
            return f"(bit {self.cond(node, pre)})"
        x = self.expr(a, pre)
        if op in ("<<", ">>"):
            shift = strip(b)
            n = (
                str(int(shift["value"]))
                if shift["kind"] == "IntegerLiteral"
                else f"{self.expr(b, pre)}.toNat"
            )
            if op == "<<":
                return f"({x} <<< {n})"
            return f"({x}.sshiftRight {n})" if t in SIGNED else f"({x} >>> {n})"
        y = self.expr(b, pre)
        if t in FLOAT:
            fn = {"+": "fadd", "-": "fsub", "*": "fmul", "/": "fdiv"}.get(op)
            if not fn or ctype(a) not in FLOAT or ctype(b) not in FLOAT:
                fail(node, f"operator {op}")
            return f"({fn} {x} {y})"
        lean = {"+": "+", "-": "-", "*": "*", "&": "&&&", "|": "|||", "^": "^^^"}.get(
            op
        )
        if not lean or WIDTH[ctype(a)] != WIDTH[t] or WIDTH[ctype(b)] != WIDTH[t]:
            fail(node, f"operator {op}")
        return f"({x} {lean} {y})"

    # Statements. `rest` yields the text that follows, in the current environment.

    def assign(self, target, value, node):
        """`target = value` as one binding."""
        target = strip(target)
        if target["kind"] == "DeclRefExpr":
            return f"let {name(target['referencedDecl']['name'])} := {value}"
        if target["kind"] == "UnaryOperator" and target["opcode"] == "*":
            return self.assign(kids(target)[0], value, node)
        if target["kind"] == "MemberExpr":
            s = strip(kids(target)[0])
            if s["kind"] == "DeclRefExpr":
                v = name(s["referencedDecl"]["name"])
                return f"let {v} := {{ {v} with {target['name']} := {value} }}"
        if target["kind"] == "ArraySubscriptExpr":
            table, index = map(strip, kids(target))
            if table["kind"] == "DeclRefExpr":
                v = name(table["referencedDecl"]["name"])
                return f"let {v} := put {v} {self.expr(index, [])} {value}"
        fail(node, "assignment")

    def simple(self, node):
        """The bindings of a statement without control flow, or None."""
        kind, pre = node["kind"], []
        if kind == "NullStmt":
            return []
        if kind == "DeclStmt":
            lines = []
            for d in kids(node):
                if d["kind"] != "VarDecl":
                    fail(d, "declaration")
                init, pre = kids(d), []
                t = self.lean_type(d["type"]["qualType"])
                if init:
                    value = self.expr(init[0], pre)
                else:
                    # Every path assigns the variable before it is read.
                    size = sizes(d["type"]["qualType"])
                    value = f"List.replicate {size[0]} 0" if size else "default"
                lines += [*pre, f"let {name(d['name'])} : {t} := {value}"]
            return lines
        if kind == "BinaryOperator" and node["opcode"] == "=":
            target, value = kids(node)
            value = self.expr(value, pre)
            return [*pre, self.assign(target, value, node)]
        if kind == "CompoundAssignOperator":
            target, value = kids(node)
            if canonical(node["computeLHSType"]) != canonical(node["type"]):
                fail(node, "compound assignment")
            value = self.binary(node["opcode"][:-1], node, target, value, pre)
            return [*pre, self.assign(target, value, node)]
        if kind == "UnaryOperator" and node["opcode"] in ("++", "--"):
            x = self.expr(kids(node)[0], pre)
            return [
                *pre,
                self.assign(kids(node)[0], f"({x} {node['opcode'][0]} 1#32)", node),
            ]
        if kind == "CallExpr":
            term, outs = self.call(node, pre)
            if self.core.functions[self.callee(node)].result != "void":
                fail(node, "unused result")
            return [*pre, f"let {pack(outs)} := {term}"]
        return None

    def returns(self, node):
        """Whether control can leave the function here, and whether it always does."""
        kind = node["kind"]
        if kind == "ReturnStmt":
            return True, True
        if kind == "CompoundStmt":
            some = False
            for c in kids(node):
                s, always = self.returns(c)
                some |= s
                if always:
                    return True, True
            return some, False
        if kind == "IfStmt":
            parts = [self.returns(c) for c in kids(node)[1:]]
            return any(s for s, _ in parts), len(parts) == 2 and all(
                a for _, a in parts
            )
        if kind in ("ForStmt", "WhileStmt"):
            return self.returns(kids(node)[-1])[0], False
        return False, False

    def writes(self, node, local=()):
        """Variables of the surrounding block that a statement changes, in order."""
        found, local = {}, {*local}

        def target(n):
            n = strip(n)
            while n["kind"] in ("MemberExpr", "ArraySubscriptExpr") or (
                n["kind"] == "UnaryOperator" and n["opcode"] in ("*", "&")
            ):
                n = strip(kids(n)[0])
            v = n["referencedDecl"]["name"]
            if v not in local:
                found[v] = True

        def walk(n):
            kind = n["kind"]
            if kind in ("CompoundStmt", "ForStmt"):
                saved = {*local}
                for c in kids(n):
                    walk(c)
                local.intersection_update(saved)
                return
            for c in kids(n):
                walk(c)
            if kind == "VarDecl":
                local.add(n["name"])
            elif kind == "CompoundAssignOperator" or (
                kind == "BinaryOperator" and n["opcode"] == "="
            ) or (kind == "UnaryOperator" and n["opcode"] in ("++", "--")):  # fmt: skip
                target(kids(n)[0])
            elif kind == "CallExpr":
                fn = self.callee(n)
                if fn in self.core.functions:
                    callee = self.core.functions[fn]
                    for p, a in zip(callee.params, kids(n)[1:], strict=True):
                        if callee.is_out(p):
                            target(a)

        walk(node)
        return [name(v) for v in found]

    def body(self, node):
        return kids(node) if node["kind"] == "CompoundStmt" else [node]

    def block(self, stmts, rest):
        """Lines for the statements, followed by `rest()` where control falls through."""
        if not stmts:
            return rest()
        node, tail = stmts[0], stmts[1:]
        simple = self.simple(node)
        if simple is not None:
            return simple + self.block(tail, rest)
        kind = node["kind"]
        if kind == "ReturnStmt":
            pre = []
            value = [self.expr(c, pre) for c in kids(node)]
            return [*pre, pack([*value, *(name(o) for o in self.outs)])]
        if kind == "CompoundStmt":
            return self.block([*kids(node), *tail], rest)
        if kind == "IfStmt":
            return self.branch(node, tail, rest)
        if kind == "ForStmt":
            return self.repeat(node, tail, rest)
        if kind == "WhileStmt":
            return self.while_loop(node, tail, rest)
        fail(node, "statement")

    def branch(self, node, tail, rest):
        pre = []
        parts = kids(node)
        c = self.cond(parts[0], pre)
        yes = self.body(parts[1])
        no = self.body(parts[2]) if len(parts) > 2 else []
        some, _ = self.returns(node)
        after = lambda: self.block(tail, rest)
        if not some:
            changed = self.writes(node)
            if not changed:
                fail(node, "branch without effect")
            end = lambda: [pack(changed)]
            return [
                *pre,
                f"let {pack(changed)} :=",
                f"  cond {c}",
                *paren(self.block(yes, end)),
                *paren(self.block(no, end)),
                *after(),
            ]
        always = [
            self.returns(parts[1])[1],
            len(parts) > 2 and self.returns(parts[2])[1],
        ]
        if any(always):
            # At most one side goes on, so what follows is written once.
            a = self.block(yes, after)
            b = self.block(no, after)
            return [*pre, f"cond {c}", *paren(a), *b_last(b)]
        changed = self.writes(node)
        join = self.new("next")
        args = pack(changed) if changed else "_"
        go = lambda: [f"{join} {pack(changed) if changed else '()'}"]
        return [
            *pre,
            f"let {join} := fun {args} =>",
            *indent(after()),
            f"cond {c}",
            *paren(self.block(yes, go)),
            *b_last(self.block(no, go)),
        ]

    def bounds(self, node):
        """The counter, its value at step k and the number of steps."""
        init, test, step, body = kids(node)
        if init["kind"] != "DeclStmt" or test["kind"] != "BinaryOperator":
            fail(node, "loop")
        var = kids(init)[0]
        first = self.expr(kids(var)[0], [])
        a, b = kids(test)
        if (
            strip(a)["kind"] != "DeclRefExpr"
            or strip(a)["referencedDecl"]["name"] != var["name"]
        ):
            fail(test, "loop condition")
        last, op, move = self.expr(b, []), test["opcode"], step.get("opcode")
        if (
            ctype(var) != "int"
            or strip(kids(step)[0])["referencedDecl"]["name"] != var["name"]
        ):
            fail(node, "loop counter")
        if var["name"] in self.writes(body):
            fail(node, "loop that moves its counter")
        if (move, op[0]) not in (("++", "<"), ("--", ">")):
            fail(test, "loop direction")
        lo, hi = (first, last) if move == "++" else (last, first)
        count = f"({'steps' if len(op) == 1 else 'stepsTo'} {lo} {hi})"
        if all(re.fullmatch(r"\d+#32", x) for x in (lo, hi)):
            count = str(int(hi[:-3]) - int(lo[:-3]) + len(op) - 1)
        value = f"{first} {move[0]} BitVec.ofNat 32 k"
        return (
            name(var["name"]),
            "BitVec.ofNat 32 k" if value.startswith("0#32 +") else value,
            count,
            body,
        )

    def repeat(self, node, tail, rest):
        var, value, count, body = self.bounds(node)
        changed = self.writes(body, [var])
        some, always = self.returns(body)
        head = f"let {var} : W := {value}"
        if not some:
            end = lambda: [pack(changed)]
            return [
                f"let {pack(changed)} := loop (fun k {pack(changed)} =>",
                *indent([head, *self.block(self.body(body), end)], 2),
                f"  ) {count} {pack(changed)}",
                *self.block(tail, rest),
            ]
        if changed or always or self.outs:
            fail(node, "loop that returns")
        # Only a search of a table returns from inside a loop.
        inner = strip(self.body(body)[0])
        if (
            len(self.body(body)) != 1
            or inner["kind"] != "IfStmt"
            or len(kids(inner)) != 2
        ):
            fail(node, "loop that returns")
        pre = []
        c = self.cond(kids(inner)[0], pre)
        found = self.body(kids(inner)[1])
        if pre or len(found) != 1 or found[0]["kind"] != "ReturnStmt":
            fail(node, "loop that returns")
        result = self.expr(kids(found[0])[0], pre)
        r = self.new("found")
        return [
            f"let {r} := search (fun k =>",
            f"    let {var} : W := {value}",
            f"    cond {c} (some {result}) none) {count}",
            f"match {r} with",
            "| some r => r",
            "| none =>",
            *indent(self.block(tail, rest)),
        ]

    def while_loop(self, node, tail, rest):
        test, body = kids(node)
        changed = self.writes(body)
        if self.returns(body)[0]:
            fail(node, "loop that returns")
        pre = []
        c = self.cond(test, pre)
        if pre:
            fail(node, "loop condition")
        end = lambda: [pack(changed)]
        # Lean needs a bound. Reaching it would give the default value.
        return [
            f"let {pack(changed)} := (whileLoop (fun {pack(changed)} => {c}) (fun {pack(changed)} =>",
            *indent(self.block(self.body(body), end), 2),
            f"  ) 64 {pack(changed)}).getD default",
            *self.block(tail, rest),
        ]

    def shadows(self, node, outer):
        """Refuse a name that hides another one, because scopes are not kept."""
        now = set(outer)
        for c in kids(node):
            self.shadows(c, now)
            if c["kind"] == "DeclStmt":
                for d in kids(c):
                    if d["name"] in now:
                        fail(d, f"second {d['name']}")
                    now.add(d["name"])

    def text(self):
        code = next(c for c in kids(self.node) if c["kind"] == "CompoundStmt")
        self.shadows(code, {p["name"] for p in self.params})
        given = " ".join(
            f"({name(p['name'])} : {self.lean_type(p['type']['qualType'])})"
            for p in self.params
            if not self.is_out(p)
        )
        outs = [p for p in self.params if self.is_out(p)]
        types = [self.lean_type(p["type"]["qualType"].rstrip(" *")) for p in outs]
        if self.result != "void":
            types.insert(0, self.lean_type(self.result))
        # A structure behind a pointer may be written one field at a time.
        start = [
            f"let {name(p['name'])} : {self.lean_type(p['type']['qualType'].rstrip(' *'))} := default"
            for p in outs
        ]
        end = lambda: [pack(name(o) for o in self.outs)]
        lines = [*start, *self.block(kids(code), end)]
        return [f"def {self.name} {given} : {' × '.join(types)} :=", *indent(lines), ""]


def indent(lines, n=1):
    return ["  " * n + x for x in lines]


def paren(lines):
    lines = indent(lines, 2)
    lines[0] = "    (" + lines[0].lstrip()
    lines[-1] += ")"
    return lines


def b_last(lines):
    """The last argument of `cond`."""
    return ["  <|", *lines]


class Core:
    def __init__(self, tree):
        self.functions, self.enums, self.tables = {}, {}, []
        self.order = []
        for node in tree["inner"]:
            text = node.get("name", "")
            if node["kind"] == "EnumDecl":
                for c in kids(node):
                    found = re.search(r'"value": "(\d+)"', json.dumps(kids(c)))
                    if not c["name"].startswith("ASIF"):
                        continue
                    if not found:
                        raise Unsupported(f"enumerator {c['name']}")
                    self.enums[c["name"]] = int(found[1])
            elif node["kind"] == "VarDecl" and text.startswith("ASIF"):
                self.tables.append(node)
                self.order.append(node)
            elif node["kind"] == "FunctionDecl" and text.startswith(
                ("as_if_", "asif_")
            ):
                if text in SAME or not any(
                    c["kind"] == "CompoundStmt" for c in kids(node)
                ):
                    continue
                self.functions[text] = Function(node, self)
                self.order.append(node)

    def table(self, node):
        def values(n):
            n = strip(n)
            if n["kind"] == "InitListExpr":
                return [values(c) for c in kids(n)]
            while n["kind"] in ("ImplicitCastExpr", "CStyleCastExpr"):
                n = strip(kids(n)[0])
            if n["kind"] != "IntegerLiteral":
                fail(n, "table entry")
            return int(n["value"])

        t = node["type"]["qualType"]
        shape = sizes(t)
        data = values(kids(node)[0]) if kids(node) else fail(node, "table")
        wide = "uint64_t" in t
        digits, bits = (16, 64) if wide else (8, 32)

        def show(v, shape):
            if not shape:
                return f"0x{v:0{digits}x}#{bits}"
            if len(v) != shape[0]:
                fail(node, "table size")
            return "[" + ", ".join(show(x, shape[1:]) for x in v) + "]"

        ty = "W64" if wide else "W"
        for _ in shape:
            ty = f"List {ty}" if " " not in ty else f"List ({ty})"
        return [*wrap(f"def {node['name']} : {ty} := {show(data, shape)}"), ""]

    def text(self):
        lines = [
            "import AsIf.MathCore.C",
            "",
            "/-! Written by `tests/oracle/lean_core.py` from `kernels/x86_64/math_core_cr.h`.",
            "Do not edit. -/",
            "",
            "set_option linter.unusedVariables false",
            "",
            "namespace AsIf.MathCore",
            "",
        ]
        for node in self.order:
            if node["kind"] == "VarDecl":
                lines += self.table(node)
            else:
                lines += self.functions[node["name"]].text()
        unary = [
            f
            for f in self.functions.values()
            if f.name.startswith("as_if_") and not f.outs
        ]
        rows = ", ".join(f'("{f.name[6:-3]}", {f.name})' for f in unary)
        lines += ["/-- The functions from `float` to `float`. -/"]
        lines += [*wrap(f"def unary : List (String × (W → W)) := [{rows}]"), ""]
        return "\n".join([*lines, "end AsIf.MathCore", ""])


def wrap(line, width=100):
    """Break a long table after commas."""
    out, now = [], ""
    for word in line.split(" "):
        if now and len(now) + 1 + len(word) > width:
            out.append(now)
            now = "  " + word
        else:
            now = f"{now} {word}" if now else word
    return [*out, now]


def parse(header):
    run = subprocess.run(
        ["clang", "-std=c11", "-fsyntax-only", "-Xclang", "-ast-dump=json", "-x", "c", header],
        cwd=ROOT, capture_output=True, text=True, check=False,
    )  # fmt: skip
    if run.returncode:
        raise Unsupported(run.stderr[-2000:])
    return json.loads(run.stdout)


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    core = Core(parse(HEADER))
    text = core.text()
    public = sum(f.startswith("as_if_") for f in core.functions)
    if args.write:
        OUTPUT.write_text(text)
    elif (old := OUTPUT.read_text()) != text:
        diff = difflib.unified_diff(
            old.split("\n"), text.split("\n"), "tracked", "C source", n=1
        )
        sys.exit(
            "\n".join(list(diff)[:30]) + "\nThe Lean model is not that of the C source."
        )
    print(
        f"{public} functions, {len(core.functions) - public} helpers and {len(core.tables)} tables"
    )


if __name__ == "__main__":
    try:
        main()
    except Unsupported as error:
        sys.exit(f"lean_core: {error}")
