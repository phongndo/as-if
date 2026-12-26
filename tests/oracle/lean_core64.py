"""Translate the headers in kernels/math64 from C to Lean.

This is `lean_core.py` with `double`, 64-bit and 128-bit integers, limb arrays, structures and
loops without a fixed number of steps. Each header becomes one module in AsIf/Math64/Source, over
the operations in AsIf/Math64/C.lean. A construct that is not listed here stops the translation.

  python3 -B tests/oracle/lean_core64.py            compare with the tracked files
  python3 -B tests/oracle/lean_core64.py --write    replace them

Rules for the C code, which the translation checks, beside those in `lean_core.py`:
- Helpers start with `asif_m64_`, public functions with `as_if_`, tables with `ASIF_M64_`. Nothing
  else is declared, and each name once: in a function too, but for the counters of its loops, which
  share a name only with each other.
- `uint64_t *` is an array of limbs. Without `const` it is read and written, and a call passes a
  variable that no other argument of the call names. `const uint64_t *` is the only other pointer. A
  local pointer holds fresh limbs or a row of a table, never a second name of an array.
- A declaration gives its variable a value, so nothing is read before it is written.
- A call that writes limbs is a statement, or the whole right side of one. Inside of an expression C
  leaves its order open, or skips it in `?:`, `&&` and `||`, which the Lean term would not show.
- The step of an endless loop moves only the variable of that loop.
- The only conditional of the preprocessor is the guard of the header, because Clang shows one side.
- The functions and assertions in `PINNED` are not translated. Their C text is compared instead.
- `asif_m64_limbs(n)` returns `n` zero limbs. The function that asks for them frees them once, on its
  only path from there, and does not name them afterwards.
- `asif_m64_size` counts limbs and steps. It is `size_t` in C and a natural number in Lean, so the
  model has unbounded memory. `asif_m64_more(n)` is `2*n`, and stops the program in C before a size
  can overflow. A difference of sizes is never negative. `asif_m64_div_size` divides limbs by a size.
  Its C code is `asif_m64_div_limb`, and a theorem says that both agree for a size below 2^64.
- `while` and `for (T s = a;; s = b)` have no bound. The function that holds one, and each that calls
  such a function, takes `fuel` and returns an `Option`. Such a call must be a whole right side,
  a whole initializer or a whole `return` value.

The translation is trusted. `lean_core64_run.py` compares both programs on real inputs.
"""

import argparse
import difflib
import functools
import re
import struct
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tests.oracle import lean_core as base
from tests.oracle.lean_core import (
    Unsupported,
    ctype,
    fail,
    kids,
    name,
    pack,
    strip,
    walk,
)

HEADERS = ROOT / "kernels/math64"
OUTPUT = ROOT / "AsIf/Math64/Source"
TABLE = OUTPUT / "Table.lean"

base.SIGNED |= {"int64_t": 64, "int32_t": 32, "long long": 64}
base.UNSIGNED |= {"unsigned __int128": 128, "size_t": 64, "uint32_t": 32}
base.WIDTH |= base.UNSIGNED | base.SIGNED
WIDTH, SIGNED = base.WIDTH, base.SIGNED
SAME = {"asif_m64_d2u", "asif_m64_u2d", "asif_m64_f2u", "asif_m64_u2f"}
MEMORY, FREE = "asif_m64_limbs", "asif_m64_free"
SIZE, MORE, BY_SIZE = "asif_m64_size", "asif_m64_more", "asif_m64_div_size"
# What the Lean model of a function here stands for, and what C leaves to the implementation. The
# model does not follow this text: read `AsIf/Math64/C.lean` again before a change to it.
PINNED = {
    "base": [
        '_Static_assert(FLT_EVAL_METHOD == 0, "operations must round to their own type");',
        '_Static_assert(SIZE_MAX == UINT64_MAX, "sizes must have 64 bits");',
        (
            "_Static_assert((-3 >> 1) == -2 && (int)0xfffffffeu == -2,"
            ' "signed integers must wrap");'
        ),
        (
            "static inline uint64_t asif_m64_d2u(double x)"
            " { uint64_t u; memcpy(&u, &x, 8); return u; }"
        ),
        (
            "static inline double asif_m64_u2d(uint64_t u)"
            " { double x; memcpy(&x, &u, 8); return x; }"
        ),
        (
            "static inline uint32_t asif_m64_f2u(float x)"
            " { uint32_t u; memcpy(&u, &x, 4); return u; }"
        ),
        (
            "static inline float asif_m64_u2f(uint32_t u)"
            " { float x; memcpy(&x, &u, 4); return x; }"
        ),
        "typedef size_t asif_m64_size;",
        (
            "static inline asif_m64_size asif_m64_more(asif_m64_size n)"
            " { if (n > SIZE_MAX / 1024) abort(); return 2 * n; }"
        ),
        (
            "static inline uint64_t *asif_m64_limbs(asif_m64_size n)"
            " { uint64_t *p = (uint64_t *)calloc(n, sizeof *p); if (!p) abort(); return p; }"
        ),
        "static inline void asif_m64_free(uint64_t *p) { free(p); }",
    ],
    "limbs": [
        (
            "static inline void asif_m64_div_size(uint64_t *r, asif_m64_size n, asif_m64_size d)"
            " { asif_m64_div_limb(r, n, (uint64_t)d); }"
        ),
    ],
}
# The header of each of these functions
PRIMITIVE = {
    m[1]: stem for stem, texts in PINNED.items() for text in texts
    if (m := re.match(r"static inline [^(]*?(\w+)\(", text))
}  # fmt: skip
LIBRARY = {
    "fma": "dfma", "sqrt": "dsqrt", "fabs": "dabs", "rint": "drint", "nearbyint": "drint",
    "floor": "dfloor", "trunc": "dtrunc", "fmaf": "fmaf", "sqrtf": "sqrtf", "fabsf": "fabsf",
    "rintf": "rintf", "floorf": "floorf", "clz": "clz", "clzll": "clzll", "ctzll": "ctzll",
}  # fmt: skip
WORD = {32: "W", 64: "W64", 128: "W128"}
# These have the name of a Lean function, and a function of C could have it too.
BUILTIN = {"clz", "clzll", "ctzll"}
POINTERS = {"uint64_t *", "const uint64_t *"}
base.KEYWORDS |= {
    "class",
    "def",
    "if",
    "else",
    "structure",
    "instance",
    "theorem",
    "example",
}
base.WRITTEN |= {
    "fuel",
    "go",
    "limbs",
    "get",
    "set",
    "nth",
    "setNth",
    "divSize",
    "Nat",
    "Option",
}
base.WRITTEN |= {
    "whileM",
    "searchM",
    "loopD",
    "whileD",
    "searchD",
    "stops",
    "inSize",
    "W128",
}
base.WRITTEN |= {
    "dadd",
    "dsub",
    "dmul",
    "ddiv",
    "dneg",
    "dlt",
    "dle",
    "deq",
    "udiv",
    "urem",
}
base.WRITTEN |= {
    "f2d",
    "d2f",
    "i32d",
    "u32d",
    "i64d",
    "u64d",
    "d2i32",
    "d2i64",
    "true",
    "false",
}
base.WRITTEN |= {"fitsI32", "fitsI64", *LIBRARY.values()}


def double_word(text):
    """Python reads a decimal literal with correct rounding, and Clang prints enough digits."""
    return struct.unpack("<Q", struct.pack("<d", float(text)))[0]


def plain(t):
    return re.sub(r"\b(const|restrict|struct)\b\s*", "", t).strip()


def is_size(node):
    """A literal has the type `int` before the cast that this looks through."""
    return plain(node["type"]["qualType"]) == SIZE


def is_limbs(t):
    return bool(re.fullmatch(r"(uint64_t|unsigned long) ?(\*|\[\d*\])", plain(t)))


class Function(base.Function):
    def __init__(self, node, core):
        super().__init__(node, core)
        self.loop_depth = 0
        self._partial = None
        for v in self.variables():
            t = v["type"]["qualType"]
            if "*" in t and t not in POINTERS:
                fail(v, "pointer to something else than limbs")

    @property
    def partial(self):
        if self._partial is None:
            self._partial = False
            self._partial = self.unbounded(self.node)
        return self._partial

    def check(self, code):
        super().check(code)
        counters = {v["id"] for n in walk(code) if n["kind"] == "ForStmt"
                    for v in kids(n["inner"][0])}  # fmt: skip
        names = {}
        for v in self.variables():
            counts = v["id"] in counters
            if v["name"] in names and not (counts and names[v["name"]]):
                fail(v, f"second {v['name']}")
            names[v["name"]] = counts
            if "storageClass" in v:
                fail(v, "static variable")
        for n in walk(code):
            if n["kind"] == "UnaryOperator" and n["opcode"] in ("*", "&"):
                fail(n, "pointer to a variable")

    def memory(self, code):
        """Refuse limbs that are not freed exactly once, or that are used after that."""
        held, freed = {}, set()
        for statement in kids(code):
            inside = list(walk(statement))
            for n in inside:
                if n["kind"] == "DeclRefExpr" and n["referencedDecl"]["name"] in freed:
                    fail(n, "limbs used after they are free")
            if held and any(n["kind"] == "ReturnStmt" for n in inside):
                fail(statement, "return with limbs that are not free")
            calls = [n for n in inside if n["kind"] == "CallExpr"]
            free = [n for n in calls if self.callee(n) == FREE]
            made = [n for n in calls if self.callee(n) == MEMORY]
            if free:
                v = strip(kids(free[0])[1])
                if statement is not free[0] or v["kind"] != "DeclRefExpr":
                    fail(statement, "limbs that are not always free")
                v = v["referencedDecl"]["name"]
                if v not in held:
                    fail(statement, "free of something else than limbs")
                del held[v]
                freed.add(v)
            for d in kids(statement) if statement["kind"] == "DeclStmt" else []:
                if made and kids(d) and strip(kids(d)[0]) is made[0]:
                    held[d["name"]] = made.pop(0)
            if made:
                fail(statement, "limbs without a variable")
        if held:
            fail(next(iter(held.values())), "limbs that are not free at the end")

    def expected(self, node):
        value = super().expected(node)
        given = strip(value)
        if given["kind"] == "ImplicitCastExpr":
            given = kids(given)[0]
        # The argument is a `long`.
        if WIDTH[ctype(given)] > 32:
            fail(node, "__builtin_expect of more than 32 bits")
        return value

    def alias(self, node, value):
        """Refuse a second name of an array: in the model it would be a copy."""
        value = strip(value)
        if value["kind"] == "CallExpr" and self.callee(value) == MEMORY:
            return
        while value["kind"] == "ArraySubscriptExpr":
            value = strip(kids(value)[0])
        of = value.get("referencedDecl", {}).get("name")
        if of not in {t["name"] for t in self.core.tables}:
            fail(node, "second name of an array")

    def unbounded(self, node):
        kind = node["kind"]
        if kind == "WhileStmt" or (kind == "ForStmt" and self.endless(node)):
            return True
        if kind == "CallExpr" and self.is_partial(node):
            return True
        return any(self.unbounded(c) for c in kids(node))

    @staticmethod
    def endless(node):
        # An absent condition is an empty object, which `kids` drops.
        inner = node["inner"]
        return len(inner) == 5 and not inner[2]

    def is_partial(self, node):
        fn = strip(kids(node)[0]).get("referencedDecl", {}).get("name")
        return fn in self.core.functions and self.core.functions[fn].partial

    # Types

    def lean_type(self, c):
        c = plain(c)
        if c == "float":
            return "W"
        if c == "double":
            return "W64"
        if c in WIDTH:
            return WORD[WIDTH[c]]
        if c == SIZE:
            return "Nat"
        if c in self.core.structs:
            return self.core.structs[c]
        found = re.fullmatch(r"(.*?) ?(?:\*|\[\d*\])", c)
        if found:
            of = self.lean_type(found[1])
            return f"List {of}" if " " not in of else f"List ({of})"
        found = re.fullmatch(r"(.*?) \(\*\)\[\d+\]", c)
        if found:
            return f"List (List {self.lean_type(found[1])})"
        raise Unsupported(f"type {c}")

    # Expressions

    def size(self, node, pre):
        """A natural number."""
        while node["kind"] == "ParenExpr" or (
            node["kind"] == "ImplicitCastExpr"
            and node["castKind"] in ("LValueToRValue", "NoOp")
        ):
            node = kids(node)[0]
        kind = node["kind"]
        # A cast from `uint64_t` changes nothing where that is the same type as `size_t`.
        if kind in ("ImplicitCastExpr", "CStyleCastExpr") and node["castKind"] in (
            "IntegralCast", "NoOp"
        ):  # fmt: skip
            inner = kids(node)[0]
            if self.sized(inner):
                return self.size(inner, pre)
            if strip(inner)["kind"] == "IntegerLiteral":
                return str(int(strip(inner)["value"]))
            if ctype(inner) not in base.UNSIGNED:
                fail(node, "signed number as a size")
            if WIDTH[ctype(inner)] > 64 or WIDTH[ctype(node)] < 64:
                fail(node, "a size of another width")
            return base.field(self.expr(inner, pre), "toNat")
        if kind == "IntegerLiteral":
            return str(int(node["value"]))
        if kind == "DeclRefExpr" and is_size(node):
            return name(node["referencedDecl"]["name"])
        if kind == "CallExpr" and self.callee(node) == MORE:
            return f"(2 * {self.size(kids(node)[1], pre)})"
        if kind == "BinaryOperator" and node["opcode"] in ("+", "-", "*", "/", "%"):
            a, b = (self.size(c, pre) for c in kids(node))
            return f"({a} {node['opcode']} {b})"
        fail(node, "size")

    def sized(self, node):
        """Whether an expression is a size: it reads one, outside of any index or argument."""
        kind = node["kind"]
        if kind == "DeclRefExpr":
            return is_size(node)
        if kind == "CallExpr":
            return self.callee(node) == MORE
        if kind == "CStyleCastExpr":
            return is_size(node)
        if kind in ("ParenExpr", "ImplicitCastExpr"):
            return self.sized(kids(node)[0])
        if kind == "BinaryOperator" and node["opcode"] in ("+", "-", "*", "/", "%"):
            return any(self.sized(c) for c in kids(node))
        return False

    def compare(self, op, a, b, pre):
        if self.sized(a) or self.sized(b):
            x, y = self.size(a, pre), self.size(b, pre)
            if op in ("==", "!="):
                return f"({x} {op} {y})"
            if op in (">", ">="):
                x, y, op = y, x, {">": "<", ">=": "<="}[op]
            return f"(Nat.{'blt' if op == '<' else 'ble'} {x} {y})"
        t = ctype(a)
        if t == "double" and ctype(b) == "double":
            x, y = self.expr(a, pre), self.expr(b, pre)
            if op in (">", ">="):
                x, y, op = y, x, {">": "<", ">=": "<="}[op]
            fn = {"<": "dlt", "<=": "dle", "==": "deq"}.get(op)
            return f"({fn} {x} {y})" if fn else f"(!(deq {x} {y}))"
        return super().compare(op, a, b, pre)

    def call(self, node, pre):
        fn, args = self.callee(node), kids(node)[1:]
        if fn in SAME:
            return self.expr(args[0], pre), []
        if fn == MEMORY:
            return f"(limbs {self.size(args[0], pre)})", []
        if fn == BY_SIZE:
            r = strip(args[0])
            if r["kind"] != "DeclRefExpr":
                fail(r, "pointer argument")
            v = name(r["referencedDecl"]["name"])
            return (
                f"(divSize {v} {self.size(args[1], pre)} {self.size(args[2], pre)})",
                [v],
            )
        short = fn.removeprefix("__builtin_")
        if short in LIBRARY and (short != fn or fn not in BUILTIN):
            return f"({LIBRARY[short]} {' '.join(self.expr(a, pre) for a in args)})", []
        if fn not in self.core.functions or fn == self.name:
            fail(node, f"call of {fn}")
        target = self.core.functions[fn]
        given, outs, seen = [], [], []
        if target.partial:
            given.append("fuel")
        for p, a in zip(target.params, args, strict=True):
            t = p["type"]["qualType"]
            if target.is_out(p):
                a = strip(a)
                if a["kind"] != "DeclRefExpr":
                    fail(a, "pointer argument")
                v = a["referencedDecl"]["name"]
                outs.append(name(v))
                seen.append(v)
                given.append(name(v))
            else:
                if "*" in t or "[" in t:
                    s = strip(a)
                    while s["kind"] == "ArraySubscriptExpr":
                        s = strip(kids(s)[0])
                    if s["kind"] != "DeclRefExpr":
                        fail(a, "array argument")
                    if s["referencedDecl"]["name"] not in {
                        q["name"] for q in self.core.tables
                    }:
                        seen.append(("in", s["referencedDecl"]["name"]))
                given.append(
                    self.size(a, pre) if plain(t) == SIZE else self.expr(a, pre)
                )
        written = [v for v in seen if isinstance(v, str)]
        only_read = {v[1] for v in seen if not isinstance(v, str)}
        if len(set(written)) != len(written) or only_read & set(written):
            fail(node, "two pointers to one array")
        return f"({fn} {' '.join(given)})", outs

    def expr(self, node, pre):
        node = strip(node)
        kind = node["kind"]
        if kind == "FloatingLiteral" and ctype(node) == "double":
            return f"0x{double_word(node['value']):016x}#64"
        if kind == "CallExpr" and self.is_partial(node):
            fail(node, "a call without a bound inside an expression")
        if (
            kind == "CallExpr"
            and node is not self.whole
            and self.callee(node) in self.core.functions
            and self.core.functions[self.callee(node)].outs
        ):
            fail(node, "a call that writes inside an expression")
        if self.sized(node):
            fail(node, "size among machine integers")
        if kind == "ArraySubscriptExpr":
            table, index = kids(node)
            if self.sized(index):
                return f"(nth {self.expr(table, pre)} {self.size(index, pre)})"
            return f"(get {self.expr(table, pre)} {self.expr(index, pre)})"
        if kind == "InitListExpr":
            t = plain(node["type"]["qualType"])
            items = [self.expr(c, pre) for c in kids(node)]
            if t in self.core.structs:
                return f"({self.core.structs[t]}.mk {' '.join(items)})"
            if base.sizes(t)[:1] == [len(items)]:
                return "[" + ", ".join(items) + "]"
            fail(node, "initializer")
        return super().expr(node, pre)

    def cast(self, node, pre):
        inner = kids(node)[0]
        to, of, kind = ctype(node), ctype(inner), node["castKind"]
        if self.sized(node):
            fail(node, "size as a machine integer")
        if kind == "IntegralCast" and strip(inner)["kind"] == "IntegerLiteral":
            # A literal is not negative, so any wider type keeps its value.
            v = int(strip(inner)["value"])
            if v >> WIDTH[to]:
                fail(node, "literal")
            return base.literal(v, WIDTH[to])
        if kind == "FloatingCast":
            fn = {("double", "float"): "f2d", ("float", "double"): "d2f"}.get((to, of))
            if not fn:
                fail(node, "cast")
            return f"({fn} {self.expr(inner, pre)})"
        if kind == "IntegralToFloating" and to == "double":
            fn = {
                (32, True): "i32d",
                (32, False): "u32d",
                (64, True): "i64d",
                (64, False): "u64d",
            }
            return f"({fn[WIDTH[of], of in SIGNED]} {self.expr(inner, pre)})"
        if kind == "FloatingToIntegral" and of == "double":
            fn = {32: "d2i32", 64: "d2i64"}[SIGNED[to]] if to in SIGNED else None
            if not fn:
                fail(node, "cast")
            return f"({fn} {self.expr(inner, pre)})"
        if kind in ("IntegralToFloating", "FloatingToIntegral"):
            fail(node, f"cast {kind}")
        return super().cast(node, pre)

    def unary(self, node, pre):
        if node["opcode"] == "-" and ctype(node) == "double":
            return f"(dneg {self.expr(kids(node)[0], pre)})"
        return super().unary(node, pre)

    def binary(self, op, node, a, b, pre):
        t = ctype(node)
        if t == "double" and op in ("+", "-", "*", "/"):
            if ctype(a) != "double" or ctype(b) != "double":
                fail(node, f"operator {op}")
            fn = {"+": "dadd", "-": "dsub", "*": "dmul", "/": "ddiv"}[op]
            return f"({fn} {self.expr(a, pre)} {self.expr(b, pre)})"
        if op in ("/", "%") and t in base.UNSIGNED:
            if WIDTH[ctype(a)] != WIDTH[t] or WIDTH[ctype(b)] != WIDTH[t]:
                fail(node, f"operator {op}")
            fn = "udiv" if op == "/" else "urem"
            return f"({fn} {self.expr(a, pre)} {self.expr(b, pre)})"
        return super().binary(op, node, a, b, pre)

    # Statements

    def assign(self, target, value, node):
        target = strip(target)
        if target["kind"] == "ArraySubscriptExpr":
            table, index = map(strip, kids(target))
            if table["kind"] == "DeclRefExpr":
                v, pre = name(table["referencedDecl"]["name"]), []
                if self.sized(index):
                    return f"let {v} := setNth {v} {self.size(index, pre)} {value}"
                i = self.expr(index, pre)
                if pre:
                    fail(node, "index")
                return f"let {v} := set {v} {i} {value}"
            fail(node, "assignment")
        return super().assign(target, value, node)

    def simple(self, node):
        kind = node["kind"]
        if kind == "CallExpr" and self.callee(node) == FREE:
            return []
        if kind == "CallExpr" and self.callee(node) == BY_SIZE:
            pre = []
            term, outs = self.call(node, pre)
            return [*pre, f"let {outs[0]} := {term}"]
        if kind == "DeclStmt" and any(is_size(d) for d in kids(node)):
            if len(kids(node)) != 1 or not kids(kids(node)[0]):
                fail(node, "declaration of a size")
            d, pre = kids(node)[0], []
            value = self.size(kids(d)[0], pre)
            return [*pre, f"let {name(d['name'])} : Nat := {value}"]
        if kind in ("BinaryOperator", "CompoundAssignOperator", "UnaryOperator") and (
            node["opcode"].endswith("=") or node["opcode"] in ("++", "--")
        ) and is_size(strip(kids(node)[0])):  # fmt: skip
            v, pre = self.size(kids(node)[0], []), []
            if node["opcode"] == "=":
                return [*pre, f"let {v} := {self.size(kids(node)[1], pre)}"]
            other = "1" if kind == "UnaryOperator" else self.size(kids(node)[1], pre)
            return [*pre, f"let {v} := ({v} {node['opcode'][0]} {other})"]
        if self.binding(node):
            return None
        if (
            kind == "CallExpr"
            and self.callee(node) in self.core.functions
            and self.core.functions[self.callee(node)].result != "void"
        ):
            pre = []
            term, outs = self.call(node, pre)
            if not outs:
                fail(node, "call without effect")
            return [*pre, f"let {pack(['_', *outs])} := {term}"]
        if kind == "DeclStmt":
            lines = []
            for d in kids(node):
                if d["kind"] != "VarDecl":
                    fail(d, "declaration")
                t = d["type"]["qualType"]
                init, pre = kids(d), []
                if not init:
                    fail(d, "variable without a value")
                if "*" in t:
                    self.alias(d, init[0])
                value = self.right_side(init[0], pre)
                size = base.sizes(t)
                if (
                    size
                    and strip(init[0])["kind"] == "InitListExpr"
                    and value.count(",") + 1 != size[0]
                ):
                    fail(d, "short initializer")
                lines += [
                    *pre,
                    f"let {name(d['name'])} : {self.lean_type(t)} := {value}",
                ]
            return lines
        if kind == "UnaryOperator" and node["opcode"] in ("++", "--"):
            one = f"1#{WIDTH[ctype(kids(node)[0])]}"
            x = self.expr(kids(node)[0], [])
            return [
                self.assign(kids(node)[0], f"({x} {node['opcode'][0]} {one})", node)
            ]
        if kind == "BinaryOperator" and node["opcode"] == "=":
            target, value = kids(node)
            if strip(target)["kind"] == "DeclRefExpr":
                if "*" in target["type"]["qualType"]:
                    fail(node, "assignment of a pointer")
                pre = []
                term = self.right_side(value, pre)
                return [*pre, self.assign(target, term, node)]
        return super().simple(node)

    def binding(self, node):
        """The variable, the type and the call of a statement `v = f(...)` without a bound."""
        kind = node["kind"]
        if kind == "CallExpr" and self.is_partial(node):
            return None, node
        if kind == "DeclStmt" and len(kids(node)) == 1 and kids(kids(node)[0]):
            d = kids(node)[0]
            value = strip(kids(d)[0])
            if value["kind"] == "CallExpr" and self.is_partial(value):
                return name(d["name"]), value
        if kind == "BinaryOperator" and node["opcode"] == "=":
            target, value = strip(kids(node)[0]), strip(kids(node)[1])
            if value["kind"] == "CallExpr" and self.is_partial(value):
                if target["kind"] != "DeclRefExpr":
                    fail(node, "assignment")
                return name(target["referencedDecl"]["name"]), value
        return None

    def finish(self, value):
        """The text for a returned value."""
        if self.loop_depth:
            return f"some (some {value})"
        return f"some {value}" if self.partial else value

    def block(self, stmts, rest):
        if not stmts:
            return rest()
        node, tail = stmts[0], stmts[1:]
        kind = node["kind"]
        bound = self.binding(node) if kind != "ReturnStmt" else None
        if bound:
            v, call = bound
            pre = []
            term, outs = self.call(call, pre)
            names = [*([v] if v else []), *outs]
            return [
                *pre,
                f"match {term} with",
                "| none => none",
                f"| some {pack(names)} =>",
                *base.indent(self.block(tail, rest)),
            ]
        if kind == "ReturnStmt":
            pre = []
            value = kids(node)
            if (
                value
                and strip(value[0])["kind"] == "CallExpr"
                and self.is_partial(strip(value[0]))
            ):
                term, outs = self.call(strip(value[0]), pre)
                if outs or self.outs:
                    fail(node, "returned call that writes")
                if self.loop_depth:
                    return [*pre, f"{term}.map some"]
                return [*pre, term]
            items = [self.expr(c, pre) for c in value]
            return [*pre, self.finish(pack([*items, *(name(o) for o in self.outs)]))]
        if kind == "ForStmt" and self.endless(node):
            return self.forever(node, tail)
        return super().block(stmts, rest)

    def forever(self, node, tail):
        if tail:
            fail(node, "code after an endless loop")
        if self.loop_depth or self.outs:
            fail(node, "endless loop")
        _, _, _, step, body = node["inner"]
        var = self.counter(node)
        v = name(var["name"])
        if self.writes(body):
            fail(node, "endless loop that writes")
        if not step or self.writes(step) != [v]:
            fail(node, "endless loop that does not move its variable")
        first = (self.size if is_size(var) else self.expr)(kids(var)[0], [])
        moved = self.simple(step)
        self.loop_depth += 1
        lines = self.block(self.body(body), lambda: ["some none"])
        self.loop_depth -= 1
        t = self.lean_type(var["type"]["qualType"])
        return [
            f"searchM (fun ({v} : {t}) =>",
            *base.indent(lines, 2),
            f"  ) (fun ({v} : {t}) =>",
            *base.indent([*moved, v], 2),
            f"  ) fuel {first}",
        ]

    def repeat(self, node, tail, rest):
        if self.unbounded(kids(node)[-1]):
            fail(node, "unbounded loop inside a loop")
        var = self.counter(node)
        self.hides(node)
        if not is_size(var):
            return super().repeat(node, tail, rest)
        # `for (asif_m64_size i = a; i < b; i++)`
        _, test, step, body = kids(node)
        a, b = kids(test)
        counts = (
            test["opcode"] == "<" and is_size(strip(a)) and step.get("opcode") == "++"
            and base.variable(a) == var["name"] and base.variable(kids(step)[0]) == var["name"]
        )  # fmt: skip
        changed = self.writes(body, [var["name"]])
        if (
            not counts
            or self.returns(body)[0]
            or name(var["name"]) in self.writes(body)
        ):
            fail(node, "loop")
        self.fixed(node, b, "end")
        first, last = self.size(kids(var)[0], []), self.size(b, [])
        i, end = name(var["name"]), lambda: [pack(changed)]
        return [
            f"let {pack(changed)} := loop (fun k {pack(changed)} =>",
            *base.indent([f"let {i} : Nat := {'k' if first == '0' else f'({first} + k)'}",
                          *self.block(self.body(body), end)], 2),
            f"  ) {last if first == '0' else f'({last} - {first})'} {pack(changed)}",
            *self.block(tail, rest),
        ]  # fmt: skip

    def while_loop(self, node, tail, rest):
        if self.loop_depth:
            fail(node, "loop inside an endless loop")
        test, body = kids(node)
        changed = self.writes(body)
        if self.returns(body)[0] or self.unbounded(body):
            fail(node, "loop that returns")
        pre = []
        c = self.cond(test, pre)
        if pre:
            fail(node, "loop condition")
        types = pack(changed)
        return [
            f"match whileM (fun {types} => {c}) (fun {types} =>",
            *base.indent(self.block(self.body(body), lambda: [pack(changed)]), 2),
            f"  ) fuel {types} with",
            "| none => none",
            f"| some {types} =>",
            *base.indent(self.block(tail, rest)),
        ]

    def branch(self, node, tail, rest):
        if not self.returns(node)[0] and self.unbounded(node):
            fail(node, "unbounded loop in a branch")
        return super().branch(node, tail, rest)

    def written(self, node):
        return (
            [kids(node)[1]] if self.callee(node) == BY_SIZE else super().written(node)
        )

    def ends(self, code):
        # `forever` refuses what follows an endless loop.
        return super().ends(code) or any(
            n["kind"] == "ForStmt" and self.endless(n) for n in kids(code)
        )

    def text(self):
        code = next(c for c in kids(self.node) if c["kind"] == "CompoundStmt")
        self.check(code)
        self.ends(code) or fail(self.node, "end of a function without a result")
        self.shadows(code, {p["name"] for p in self.params})
        self.memory(code)
        given = ["(fuel : Nat)"] if self.partial else []
        types = []
        if self.result != "void":
            types.append(self.lean_type(self.result))
        for p in self.params:
            t = p["type"]["qualType"]
            v = name(p["name"])
            given.append(f"({v} : {self.lean_type(t)})")
            if self.is_out(p):
                types.append(self.lean_type(t))
        end = lambda: [self.finish(pack(name(o) for o in self.outs))]
        lines = self.words(self.block(kids(code), end))
        result = " × ".join(types)
        if self.partial:
            result = f"Option ({result})"
        return [
            f"def {self.name} {' '.join(given)} : {result} :=",
            *base.indent(lines),
            "",
        ]


def module(stem):
    return "".join(p.capitalize() for p in stem.split("_"))


@functools.cache
def header_text(path, text):
    """The headers that a header includes, its other code, and the header of each named number.

    The syntax tree shows the text outside of `PINNED`, whatever is in the other headers here. But a
    macro that a C file defines in front of the include can still change it."""
    text = base.without(base.uncommented(text), PINNED.get(path.stem, []), path.name)
    system = (
        [r"#include <(?:float|math|stdint|stdlib|string)\.h>"]
        if path.stem == "base"
        else []
    )
    number = r"-?(?:0x[\da-f]*\.?[\da-f]*(?:p[-+]\d+)?|\d+(?:\.\d*)?)"
    lines, code = base.directives(text, f"ASIF_MATH64_{path.stem.upper()}_H", [
        r'#include "(?P<use>\w+)\.h"', rf"#define (?P<number>ASIF_M64_\w+) {number}", *system,
    ])  # fmt: skip
    found = [m.groupdict() for m in lines]
    uses = [f["use"] for f in found if "use" in f]
    names = [(f["number"], path.stem) for f in found if "number" in f]
    names += {n for u in uses for n in Header(path.with_name(f"{u}.h")).numbers.items()}
    numbers = dict(names)
    if len(names) != len(numbers) or len({*uses}) != len(uses):
        raise Unsupported(f"{path.name}: a number or a header twice")
    return uses, code, numbers


class Header:
    """One header and the module for it."""

    def __init__(self, path):
        self.path = path.resolve()
        self.stem = path.stem
        self.module = module(path.stem)
        if not path.is_file():
            raise Unsupported(f"no header {path.name} here")
        self.uses, self.code, self.numbers = header_text(self.path, path.read_text())


class Core(base.Core):
    """The definitions of one header, translated in the presence of those that it includes."""

    def __init__(self, header, tree):
        self.header = header
        self.functions, self.enums, self.tables = {}, {}, []
        self.structs, self.records, self.order = {}, {}, []
        here = header.path.parent
        nodes = [(n, path) for n, path in base.owned(tree)
                 if path and path.parent == here and not n.get("isImplicit")]  # fmt: skip
        base.spelled(
            header.code, [n for n, path in nodes if path == header.path], header.numbers
        )
        for node, path in nodes:
            if self.declare(node, path) and path == header.path:
                self.order.append(node)

    def declare(self, node, path):
        """Read one declaration. Returns whether the module of its header has a definition of it."""
        text, kind = node.get("name", ""), node["kind"]
        if kind == "TypedefDecl":
            struct = (
                text in self.structs and node["type"]["qualType"] == f"struct {text}"
            )
            if not struct and (text, path.stem) != (SIZE, "base"):
                fail(node, "type")
            return False
        if kind == "StaticAssertDecl" and path.stem == "base":
            return False
        if text in PRIMITIVE and path.stem == PRIMITIVE[text]:
            return False
        if text in {*self.names(), *PRIMITIVE}:
            fail(node, f"second {text}")
        if kind == "RecordDecl" and text.startswith("asif_m64_"):
            self.structs[text] = "S" + text.removeprefix("asif_m64_")
            self.records[text] = node
        elif kind == "VarDecl" and text.startswith("ASIF_M64_"):
            base.constant_data(node, "uint32_t|uint64_t|double|float", ())
            self.tables.append(node)
        elif kind == "FunctionDecl" and text.startswith(("as_if_", "asif_m64_")):
            if not any(c["kind"] == "CompoundStmt" for c in kids(node)):
                fail(node, "function without a body")
            self.functions[text] = Function(node, self)
        else:
            fail(node, "declaration")
        return True

    def names(self):
        lean = {f"{f}_defined" for f in self.functions}
        return super().names() | {*self.structs, *self.structs.values(), *lean}

    def structure(self, node):
        any_function = Function.__new__(Function)
        any_function.core = self
        if node.get("tagUsed") != "struct" or not node.get("completeDefinition"):
            fail(node, "structure")
        for f in kids(node):
            t = f["type"]["qualType"] if f["kind"] == "FieldDecl" else "*"
            if f.get("isBitfield") or any(c in t for c in "*[(") or t == SIZE:
                fail(f, "field of a structure")
        fields = [
            f"  {name(f['name'])} : {any_function.lean_type(f['type']['qualType'])}"
            for f in kids(node)
            if f["kind"] == "FieldDecl"
        ]
        lean = self.structs[node["name"]]
        return [
            f"structure {lean} where",
            *fields,
            "  deriving DecidableEq, Repr, Inhabited",
            "",
        ]

    def table(self, node):
        t = plain(node["type"]["qualType"])
        shape = base.sizes(t)
        of = re.sub(r"\s*\[.*", "", t)
        bits = 64 if of == "double" else 32 if of == "float" else WIDTH[of]

        def value(n):
            if of in WIDTH:
                return base.entry(n, bits)
            n, sign = strip(n), 0
            if n["kind"] == "UnaryOperator" and n["opcode"] == "-":
                n, sign = strip(kids(n)[0]), 1
            if n["kind"] != "FloatingLiteral" or ctype(n) != of:
                fail(n, "table entry")
            w = double_word(n["value"]) if bits == 64 else base.float_word(n["value"])
            return w | sign << (bits - 1)

        def show(n, shape):
            if not shape:
                return f"0x{value(n):0{bits // 4}x}#{bits}"
            n = strip(n)
            items = kids(n)
            if n["kind"] != "InitListExpr" or len(items) != shape[0]:
                fail(node, "table size")
            return "[" + ", ".join(show(x, shape[1:]) for x in items) + "]"

        if not kids(node):
            fail(node, "table")
        ty = WORD[bits]
        for _ in shape:
            ty = f"List {ty}" if " " not in ty else f"List ({ty})"
        return [
            *base.wrap(f"def {node['name']} : {ty} := {show(kids(node)[0], shape)}"),
            "",
        ]

    def text(self):
        uses = [f"import AsIf.Math64.Source.{module(u)}" for u in self.header.uses]
        lines = [
            "import AsIf.Math64.C",
            *uses,
            "",
            f"/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/{self.header.stem}.h`.",
            "Do not edit. -/",
            "",
            "set_option linter.unusedVariables false",
            "",
            "namespace AsIf.Math64",
            "",
        ]
        for node in self.order:
            if node["kind"] == "VarDecl":
                lines += self.table(node)
            elif node["kind"] == "RecordDecl":
                lines += self.structure(node)
            else:
                lines += self.functions[node["name"]].text()
        return "\n".join([*lines, "end AsIf.Math64", ""])

    def public(self):
        for node in self.order:
            if node["kind"] == "FunctionDecl" and node["name"].startswith("as_if_"):
                yield self.functions[node["name"]]


def runner(cores):
    """The table of public functions that `core64-run` evaluates."""
    rows = []
    for core in cores:
        for f in core.public():
            args = [plain(p["type"]["qualType"]) for p in f.params]
            if {f.result, *args} - {"float", "double"}:
                continue
            given = [
                f"(w[{i}]!.setWidth 32)" if t == "float" else f"w[{i}]!"
                for i, t in enumerate(args)
            ]
            wide = "" if f.result == "double" else ".setWidth 64"
            term = f"{f.name} {'n ' if f.partial else ''}{' '.join(given)}"
            term = f"({term}).map (·{wide})" if f.partial else f"some (({term}){wide})"
            shape = "".join(t[0] for t in [*args, f.result])
            rows.append(
                f'  ("{f.name}", "{shape}", fun n w => {term.replace("(·)", "id")})'
            )
    return "\n".join([
        *(f"import AsIf.Math64.Source.{c.header.module}" for c in cores),
        "",
        "/-! Written by `tests/oracle/lean_core64.py`. Do not edit. -/",
        "",
        "set_option linter.unusedVariables false",
        "",
        "namespace AsIf.Math64",
        "",
        "/-- The name of each public function, its argument types and result type (`f` or `d`), and",
        "its value on words, with a number of steps for its loops. -/",
        "def table : List (String × String × (Nat → List W64 → Option W64)) := [",
        ",\n".join(rows) + "]",
        "",
        "end AsIf.Math64",
        "",
    ])  # fmt: skip


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--only", help="one header, by its stem, without the table")
    args = parser.parse_args()
    paths = sorted(HEADERS.glob("*.h"))
    if args.only:
        paths = [p for p in paths if p.stem == args.only]
    if not paths:
        sys.exit("lean_core64: no headers")
    cores, texts = [], {}
    for path in paths:
        try:
            header = Header(path)
            core = Core(header, base.parse(str(path.relative_to(ROOT))))
            texts[OUTPUT / f"{header.module}.lean"] = core.text()
        except Unsupported as error:
            sys.exit(f"lean_core64: {path.name}: {error}")
        cores.append(core)
    if not args.only:
        texts[TABLE] = runner(cores)
    tracked = set(OUTPUT.glob("*.lean")) if not args.only else set()
    if args.write:
        OUTPUT.mkdir(exist_ok=True)
        for path, text in texts.items():
            if not path.is_file() or path.read_text() != text:
                path.write_text(text)
        for path in tracked - set(texts):
            path.unlink()
    else:
        for path, text in texts.items():
            old = path.read_text() if path.is_file() else ""
            if old != text:
                diff = difflib.unified_diff(
                    old.split("\n"), text.split("\n"), "tracked", "C source", n=1
                )
                sys.exit(
                    "\n".join(list(diff)[:30])
                    + f"\n{path.name}: the Lean model is not that of the C source."
                )
        if tracked - set(texts):
            sys.exit(
                f"modules without a header: {sorted(p.name for p in tracked - set(texts))}"
            )
    count = sum(1 for c in cores for _ in c.public())
    print(f"{len(cores)} headers and {count} public functions")


if __name__ == "__main__":
    main()
