"""StableHLO text of the binary64 functions, in unsigned integer operations only.

A TPU has no binary64 arithmetic that rounds as IEEE 754 says, so words of 64 bits go in and out and
no operation here has a floating-point type. Each definition in `AsIf/Math64/Source` becomes one
function of the text, and each operation of the definition one operation or one call. The arithmetic
on `W64` numbers and on 128-bit words is in `SOFT` and `prelude` below.

This program is not trusted: the text is what gets proved and tested. `tools/hlo64.py` writes and
checks it, and docs/hlo.md describes the subset of StableHLO.

- A `cond` becomes two values and a `select`, so both branches run in every lane.
- `loop` becomes a `while` with a fixed number of steps.
- An `Option` becomes a value and a flag, which is false for `none`. `fuel` is a constant of the
  text. With `fuel = 0` the text is the fast path alone, and the flag tells which lanes it decides.
- An index outside a table gives 0, a division by 0 gives 0, and `clz 0` is 63, as in Lean.
"""

import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
LANES = 1 << 20

# ------------------------------------------------------------------ reading Lean

TOKEN = re.compile(
    r"""(?P<ws>[ ]+)|(?P<nl>\n)|(?P<cm>/-.*?-/|--[^\n]*)
    |(?P<bv>(?:0x[0-9a-f]+|[0-9]+)\#[0-9]+)|(?P<num>0x[0-9a-f]+|[0-9]+)
    |(?P<quoted>«[a-z]+»)|(?P<id>[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9]*)*)|(?P<dot>\.(?=[A-Za-z]))
    |(?P<op>>>>|<<<|~~~|&&&|\|\|\||\^\^\^|<\||=>|:=|==|!=|&&|\|\||[-+*/%!()\[\]{},:|×])""",
    re.VERBOSE | re.DOTALL,
)


@dataclass
class Tok:
    kind: str
    text: str
    col: int
    first: bool


def tokens(text):
    out, pos, line, first = [], 0, 0, True
    while pos < len(text):
        m = TOKEN.match(text, pos)
        if m is None:
            raise SyntaxError(f"unknown text {text[pos : pos + 40]!r}")
        kind = m.lastgroup
        if kind == "quoted":
            out.append(Tok("id", m[0][1:-1], pos - line, first))
            first = False
        elif kind == "nl":
            line, first = m.end(), True
        elif kind == "cm":
            line = m.end() if "\n" in m[0] else line
        elif kind != "ws":
            out.append(Tok(str(kind), m[0], pos - line, first))
            first = False
        pos = m.end()
    out.append(Tok("end", "", -1, True))
    return out


@dataclass
class Def:
    name: str
    params: list
    result: tuple
    body: tuple


BINARY = [
    ["||"],
    ["&&"],
    ["==", "!="],
    ["|||"],
    ["^^^"],
    ["&&&"],
    ["<<<", ">>>"],
    ["+", "-"],
    ["*", "/", "%"],
]


class Reader:
    """The subset of Lean that tests/oracle/lean_core64.py and lean_core.py write."""

    def __init__(self, text):
        self.t, self.i, self.limit = tokens(text), 0, -1

    def peek(self, *texts):
        t = self.t[self.i]
        return t.text in texts if texts else t

    def next(self, text=None):
        t = self.t[self.i]
        if text is not None and t.text != text:
            raise SyntaxError(
                f"expected {text!r}, found {t.text!r} near {[x.text for x in self.t[self.i - 8 : self.i + 4]]}"
            )
        self.i += 1
        return t

    def ended(self):
        t = self.t[self.i]
        return t.kind == "end" or (t.first and t.col <= self.limit)

    def type(self):
        if self.peek("("):
            self.next()
            r = self.type()
            self.next(")")
        else:
            name = self.next().text
            r = (name, self.type()) if name in ("List", "Option") else (name,)
        if self.peek("×"):
            self.next()
            rest = self.type()
            r = ("×", r, *(rest[1:] if rest[0] == "×" else (rest,)))
        return r

    def expr(self):
        """A term, with `let`, `match`, `fun` and `<|`."""
        t = self.peek()
        if t.text == "let":
            self.next()
            pattern = self.pattern()
            kind = None
            if self.peek(":"):
                self.next()
                kind = self.type()
            self.next(":=")
            old, self.limit = self.limit, t.col
            value = self.expr()
            self.limit = old
            return ("let", pattern, kind, value, self.expr())
        if t.text == "match":
            self.next()
            subject = self.binary(0)
            self.next("with")
            arms = {}
            while self.peek("|") and not self.ended():
                self.next()
                name = self.next().text
                var = self.next().text if name == "some" else None
                self.next("=>")
                arms[name] = (var, self.expr())
            return ("match", subject, arms)
        if t.text == "fun":
            self.next()
            params = []
            while not self.peek("=>"):
                if self.peek("(") and self.t[self.i + 2].text == ":":
                    self.next()
                    params.append(("var", self.next().text))
                    self.next(":")
                    self.type()
                    self.next(")")
                else:
                    params.append(self.pattern())
            self.next("=>")
            return ("fun", params, self.expr())
        value = self.binary(0)
        if self.peek("<|"):
            self.next()
            value = ("app", value, [self.expr()])
        return value

    def pattern(self):
        if self.peek("("):
            self.next()
            parts = [self.pattern()]
            while self.peek(","):
                self.next()
                parts.append(self.pattern())
            self.next(")")
            return ("tuple", parts)
        return ("var", self.next().text)

    def binary(self, level):
        if level == len(BINARY):
            return self.unary()
        left = self.binary(level + 1)
        while self.t[self.i].text in BINARY[level] and not self.ended():
            op = self.next().text
            left = ("bin", op, left, self.binary(level + 1))
        return left

    def unary(self):
        if self.peek("!", "-", "~~~"):
            op = self.next().text
            return ("un", op, self.unary())
        head = self.atom()
        args = []
        while (
            not self.ended()
            and (self.peek().kind in ("bv", "num", "id") or self.peek("(", "["))
            and not self.peek("with")
        ):
            args.append(self.atom())
        return ("app", head, args) if args else head

    def atom(self):
        t = self.next()
        if t.kind == "bv":
            v, w = t.text.split("#")
            r = ("bv", int(v, 0), int(w))
        elif t.kind == "num":
            r = ("num", int(t.text, 0))
        elif t.kind == "id":
            r = ("id", t.text)
        elif t.text == "(":
            old, self.limit = self.limit, -1
            if self.peek(")"):
                r = ("tuple", [])
            else:
                parts = [self.expr()]
                while self.peek(","):
                    self.next()
                    parts.append(self.expr())
                r = parts[0] if len(parts) == 1 else ("tuple", parts)
            self.next(")")
            self.limit = old
        elif t.text == "[":
            old, self.limit = self.limit, -1
            parts = []
            while not self.peek("]"):
                parts.append(self.expr())
                if self.peek(","):
                    self.next()
            self.next("]")
            self.limit = old
            r = ("list", parts)
        elif t.text == "{":
            base = self.expr()
            self.next("with")
            name = self.next().text
            self.next(":=")
            r = ("with", base, name, self.expr())
            self.next("}")
        else:
            raise SyntaxError(
                f"unexpected {t.text!r} near {[x.text for x in self.t[self.i - 8 : self.i + 4]]}"
            )
        while self.t[self.i].kind == "dot":
            self.next()
            r = ("field", r, self.next().text)
        return r


def read_module(text, defs, structs, tables):
    """Add the structures, tables and functions of one Lean file."""
    text = text[text.index("namespace") :]
    for block in re.split(r"\n(?=def |structure |end |theorem )", text):
        if block.startswith("structure "):
            r = Reader(block.split("deriving")[0])
            r.next()
            name = r.next().text
            r.next("where")
            fields = []
            while r.peek().kind == "id":
                f = r.next().text
                r.next(":")
                fields.append((f, r.type()))
            structs[name] = fields
        elif block.startswith("def ") and "→" not in block:
            r = Reader(block)
            r.next()
            name = r.next().text
            params = []
            while r.peek("("):
                r.next()
                p = r.next().text
                r.next(":")
                params.append((p, r.type()))
                r.next(")")
            r.next(":")
            result = r.type()
            r.next(":=")
            body = r.expr()
            if r.peek().kind != "end":
                raise SyntaxError(f"{name}: text after the body at {r.peek().text!r}")
            if not params and result[0] == "List":
                tables[name] = body
            else:
                defs[name] = Def(name, params, result, body)


# ------------------------------------------------------------------ writing StableHLO


@dataclass(eq=False)
class S:
    """One result of an operation, or an argument."""

    type: str
    name: str = ""
    shaped: bool = True


@dataclass(eq=False)
class Op:
    results: list
    form: str
    args: list
    regions: list = field(default_factory=list)


class Block:
    def __init__(self, parent=None):
        self.ops, self.parent, self.constants = [], parent, {}

    def find(self, key):
        b = self
        while b is not None:
            if key in b.constants:
                return b.constants[key]
            b = b.parent
        return None


# Values during the translation. A Python int is a natural number that the text does not contain.
@dataclass(eq=False)
class Bits:
    width: int
    parts: tuple  # one S, or (high, low) for 128 bits
    low64: bool = False  # the high word is the constant 0


@dataclass(eq=False)
class Bool:
    s: S


@dataclass(eq=False)
class Count:
    """A natural number that depends on the lane, below 2^width of its word."""

    s: S


@dataclass(eq=False)
class Struct:
    name: str
    fields: dict


@dataclass(eq=False)
class Opt:
    flag: Any  # Bool, True or False
    value: Any


@dataclass(eq=False)
class Row:
    table: str
    index: object


@dataclass(eq=False)
class Fixed:
    """A constant word that becomes part of the name of a function."""

    value: int
    width: int


@dataclass(eq=False)
class Fun:
    params: list
    body: tuple
    env: dict
    name: str = ""
    seen: tuple = ()


class Dynamic(Exception):
    """A place that needs a known natural number."""


W = {"W": 32, "W64": 64, "W128": 128}
# The names of the types with one element per lane.
LANE = {"i1": "!b", "ui32": "!w", "ui64": "!d", "i32": "!s", "i64": "!l"}


def number(v):
    return str(v) if v < 4096 else hex(v)


class Module:
    """Functions of one StableHLO module, translated on demand."""

    def __init__(self, defs, structs, tables, lanes=LANES, bounds=None):
        self.defs, self.structs, self.tables, self.lanes = defs, structs, tables, lanes
        self.bounds = bounds or {}
        self.functions, self.order, self.varying = {}, [], {}
        self.block, self.here = Block(), ""

    # ---- operations

    def ty(self, t, shaped=True):
        return LANE[t] if shaped else f"tensor<{t}>"

    def op(self, form, args, *types):
        r = [S(t) for t in types]
        self.block.ops.append(Op(r, form, list(args)))
        return r[0] if len(r) == 1 else r

    def const(self, value, t, shaped=True):
        key = (value, t, shaped)
        s = self.block.find(key)
        if s is None:
            s = S(t, shaped=shaped)
            text = ("true" if value else "false") if t == "i1" else number(value)
            self.block.ops.append(
                Op([s], f"stablehlo.constant dense<{text}> : {self.ty(t, shaped)}", [])
            )
            self.block.constants[key] = s
        return s

    def two(self, name, a, b):
        assert a.type == b.type, (name, a.type, b.type)
        return self.op(
            f"stablehlo.{name} {{}}, {{}} : {self.ty(a.type)}", (a, b), a.type
        )

    def one(self, name, a):
        return self.op(f"stablehlo.{name} {{}} : {self.ty(a.type)}", (a,), a.type)

    def convert(self, a, t):
        if a.type == t:
            return a
        same = a.type[-2:] == t[-2:] and "i1" not in (a.type, t)
        name = "bitcast_convert" if same else "convert"
        return self.op(
            f"stablehlo.{name} {{}} : ({self.ty(a.type)}) -> {self.ty(t)}", (a,), t
        )

    def compare(self, d, a, b, kind="UNSIGNED"):
        assert a.type == b.type
        t = self.ty(a.type)
        return self.op(
            f"stablehlo.compare {d}, {{}}, {{}}, {kind} : ({t}, {t}) -> {self.ty('i1')}",
            (a, b),
            "i1",
        )

    def pick(self, c, a, b):
        assert a.type == b.type
        return self.op(
            f"stablehlo.select {{}}, {{}}, {{}} : {self.ty('i1')}, {self.ty(a.type)}",
            (c, a, b),
            a.type,
        )

    def call(self, name, args, types):
        form = f"func.call @{name}({', '.join('{}' for _ in args)}) : ({', '.join(self.ty(a.type) for a in args)}) -> "
        ts = [self.ty(t) for t in types]
        form += ts[0] if len(ts) == 1 else f"({', '.join(ts)})"
        r = self.op(form, args, *types)
        return [r] if len(types) == 1 else r

    def gather(self, values, t, index):
        """An element of a constant table. The index is below its length, or the result is not used."""
        n = len(values)
        key = (tuple(values), t, "table")
        table = self.block.find(key)
        if table is None:
            table = S(t)
            row = ", ".join(map(number, values))
            self.block.ops.append(
                Op([table], f"stablehlo.constant dense<[{row}]> : tensor<{n}x{t}>", [])
            )
            self.block.constants[key] = table
        it = index.type
        column = f"{self.ty(it)}1"
        at = self.op(
            f"stablehlo.reshape {{}} : ({self.ty(it)}) -> {column}", (index,), it
        )
        return self.op(
            '"stablehlo.gather"({}, {}) <{{dimension_numbers = #row, slice_sizes = array<i64: 1>}}> : '
            f"(tensor<{n}x{t}>, {column}) -> {self.ty(t)}",
            (table, at),
            t,
        )

    # ---- values

    def leaves(self, v):
        """The words of a value, in order."""
        if isinstance(v, Bits):
            return list(v.parts)
        if isinstance(v, (Bool, Count)):
            return [v.s]
        if isinstance(v, Struct):
            return [s for f in v.fields.values() for s in self.leaves(f)]
        if isinstance(v, (tuple, list)):
            return [s for x in v for s in self.leaves(x)]
        if isinstance(v, Opt):
            flag = self.const(v.flag, "i1") if isinstance(v.flag, bool) else v.flag.s
            return [flag, *self.leaves(v.value)]
        raise TypeError(f"{self.here}: no words in {v!r}")

    def like(self, v, words):
        """The same shape with other words. `words` is an iterator."""
        if isinstance(v, Bits):
            return Bits(v.width, tuple(next(words) for _ in v.parts))
        if isinstance(v, (Bool, Count)):
            return type(v)(next(words))
        if isinstance(v, Struct):
            return Struct(v.name, {k: self.like(f, words) for k, f in v.fields.items()})
        if isinstance(v, (tuple, list)):
            return type(v)(self.like(x, words) for x in v)
        if isinstance(v, Opt):
            return Opt(Bool(next(words)), self.like(v.value, words))
        raise TypeError(f"{self.here}: {v!r}")

    def zero(self, t):
        if t[0] in W:
            return self.word(0, W[t[0]])
        if t[0] == "Bool":
            return Bool(self.const(False, "i1"))
        if t[0] == "Option":
            return Opt(False, self.zero(t[1]))
        if t[0] == "×":
            return tuple(self.zero(x) for x in t[1:])
        if t[0] in self.structs:
            return Struct(t[0], {f: self.zero(x) for f, x in self.structs[t[0]]})
        raise TypeError(f"{self.here}: no default of {t}")

    def word(self, value, width):
        value %= 1 << width
        if width == 128:
            return Bits(
                128,
                (
                    self.const(value >> 64, "ui64"),
                    self.const(value % (1 << 64), "ui64"),
                ),
                value < 1 << 64,
            )
        return Bits(width, (self.const(value, f"ui{width}"),))

    def merge(self, c, a, b):
        """`cond c a b`. Both values exist, and each word is chosen."""
        if isinstance(a, Opt) and isinstance(b, Opt):
            if a.flag is False and b.flag is False:
                return Opt(False, None)
            if a.value is None:
                a = Opt(False, b.value)
            if b.value is None:
                b = Opt(False, a.value)
            value = a.value if a.value is b.value else self.merge(c, a.value, b.value)
            if a.flag is True and b.flag is True:
                return Opt(True, value)
            f, g = (
                self.const(x.flag, "i1") if isinstance(x.flag, bool) else x.flag.s
                for x in (a, b)
            )
            return Opt(Bool(self.pick(c, f, g)), value)
        if isinstance(a, int) and isinstance(b, int) and a == b:
            return a
        x, y = self.leaves(a), self.leaves(b)
        if [s.type for s in x] != [s.type for s in y]:
            raise TypeError(f"{self.here}: branches of different types")
        r = [s if s is t else self.pick(c, s, t) for s, t in zip(x, y)]
        out = self.like(a, iter(r))
        if isinstance(a, Bits) and a.low64 and b.low64:
            out.low64 = True
        return out

    # ---- 128-bit words

    def shift(self, op, x, n):
        """`x <<< n` or `x >>> n` for a natural number n."""
        left = op == "<<<"
        if x.width == 128:
            h, l = x.parts
            if isinstance(n, int):
                z = self.const(0, "ui64")

                def move(d, s, k):
                    return s if k == 0 else self.two(d, s, self.const(k, "ui64"))

                if left:
                    if n >= 64:
                        return Bits(128, (move("shift_left", l, n - 64), z))
                    hi = move("shift_left", h, n)
                    hi = (
                        self.two("or", hi, move("shift_right_logical", l, 64 - n))
                        if n
                        else hi
                    )
                    return Bits(128, (hi, move("shift_left", l, n)))
                if n >= 64:
                    return Bits(128, (z, move("shift_right_logical", h, n - 64)), True)
                lo = move("shift_right_logical", l, n)
                lo = self.two("or", lo, move("shift_left", h, 64 - n)) if n else lo
                return Bits(128, (move("shift_right_logical", h, n), lo))
            s = self.convert(self.natural(n), "ui64")
            return Bits(
                128,
                tuple(
                    self.soft(
                        "u128_shl" if left else "u128_shr", (h, l, s), ("ui64", "ui64")
                    )
                ),
            )
        t = f"ui{x.width}"
        if isinstance(n, int):
            s = self.const(n, t)
        else:
            s = self.natural(n)
            if s.type == "ui64" and t == "ui32":
                raise TypeError(f"{self.here}: a 32-bit word shifted by a 64-bit count")
            s = self.convert(s, t)
        return Bits(
            x.width,
            (self.two("shift_left" if left else "shift_right_logical", x.parts[0], s),),
        )

    def natural(self, n):
        if isinstance(n, Count):
            return n.s
        raise TypeError(f"{self.here}: {n!r} is no count")

    def soft(self, name, args, types):
        """A call of a function of the prelude."""
        self.need_prelude(name)
        return self.call(name, args, types)

    def divide(self, name, a, b, nonzero):
        """Quotient and remainder, with the values of Lean for a divisor 0."""
        op = {"udiv": "divide", "urem": "remainder"}[name]
        if a.width == 128:
            if not b.low64:
                raise TypeError(f"{self.here}: a divisor of 128 bits")
            q = self.soft(
                "u128_divide", (*a.parts, b.parts[1]), ("ui64", "ui64", "ui64")
            )
            return (
                Bits(128, (q[0], q[1]))
                if name == "udiv"
                else Bits(128, (self.const(0, "ui64"), q[2]), True)
            )
        x, y = a.parts[0], b.parts[0]
        if nonzero:
            return Bits(a.width, (self.two(op, x, y),))
        z = self.compare("EQ", y, self.const(0, y.type))
        r = self.two(op, x, self.pick(z, self.const(1, y.type), y))
        return Bits(
            a.width, (self.pick(z, self.const(0, y.type) if name == "udiv" else x, r),)
        )

    def arithmetic(self, op, a, b):
        if a.width != b.width:
            raise TypeError(f"{self.here}: {op} on {a.width} and {b.width} bits")
        plain = {
            "+": "add",
            "-": "subtract",
            "*": "multiply",
            "&&&": "and",
            "|||": "or",
            "^^^": "xor",
        }[op]
        if a.width < 128 and op in "+-*":
            x, y = self.constant_of(a), self.constant_of(b)
            if x is not None and y is not None:
                return self.word({"+": x + y, "-": x - y, "*": x * y}[op], a.width)
        if a.width < 128:
            return Bits(a.width, (self.two(plain, a.parts[0], b.parts[0]),))
        if op in ("&&&", "|||", "^^^"):
            return Bits(
                128, tuple(self.two(plain, x, y) for x, y in zip(a.parts, b.parts))
            )
        if op == "*" and a.low64 and b.low64:
            return Bits(
                128,
                tuple(
                    self.soft(
                        "u64_mul_wide", (a.parts[1], b.parts[1]), ("ui64", "ui64")
                    )
                ),
            )
        name = {"+": "u128_add", "-": "u128_sub", "*": "u128_mul"}[op]
        return Bits(128, tuple(self.soft(name, (*a.parts, *b.parts), ("ui64", "ui64"))))

    def equal(self, a, b):
        if isinstance(a, Bool):
            return self.op(f"stablehlo.compare EQ, {{}}, {{}}, UNSIGNED : ({self.ty('i1')}, {self.ty('i1')}) -> {self.ty('i1')}",
                           (a.s, b.s), "i1")  # fmt: skip
        r = [self.compare("EQ", x, y) for x, y in zip(a.parts, b.parts)]
        return r[0] if len(r) == 1 else self.two("and", *r)

    def less(self, a, b, strict, kind="UNSIGNED"):
        if a.width == 128:
            if strict:
                return self.soft("u128_lt", (*a.parts, *b.parts), ("i1",))[0]
            return self.one(
                "not", self.soft("u128_lt", (*b.parts, *a.parts), ("i1",))[0]
            )
        x, y = a.parts[0], b.parts[0]
        if kind == "SIGNED":
            x, y = self.convert(x, x.type[1:]), self.convert(y, y.type[1:])
        return self.compare("LT" if strict else "LE", x, y, kind)

    def resize(self, v, width, signed=False):
        if v.width == width:
            return v
        if width == 128:
            s = v.parts[0]
            if v.width == 32:
                s = self.resize(v, 64, signed).parts[0]
            if not signed:
                return Bits(128, (self.const(0, "ui64"), s), True)
            i = self.convert(s, "i64")
            h = self.two("shift_right_arithmetic", i, self.const(63, "i64"))
            return Bits(128, (self.convert(h, "ui64"), s))
        s = v.parts[-1]
        if s.type == f"ui{width}":
            return Bits(width, (s,))
        if signed and width > v.width:
            s = self.convert(self.convert(s, f"i{v.width}"), f"i{width}")
        return Bits(width, (self.convert(s, f"ui{width}"),))

    # ---- terms

    def eval(self, e, env):
        return getattr(self, "e_" + e[0])(e, env)

    def e_bv(self, e, env):
        return self.word(e[1], e[2])

    def e_num(self, e, env):
        return e[1]

    def e_tuple(self, e, env):
        return tuple(self.eval(x, env) for x in e[1])

    def e_id(self, e, env):
        name = e[1]
        head, *path = name.split(".")
        if head in env:
            v = env[head]
            for p in path:
                v = self.member(v, p)
            return v
        if name in self.tables:
            return Row(name, None)
        if name == "none":
            return Opt(False, None)
        if name in ("true", "false"):
            return Bool(self.const(name == "true", "i1"))
        if name in self.defs and not self.defs[name].params:
            return self.apply(name, [])
        raise NameError(f"{self.here}: {name}")

    def member(self, v, p):
        if p == "toNat":
            if isinstance(v, Bits) and v.width < 128:
                return Count(v.parts[0])
            raise TypeError(f"{self.here}: toNat")
        return v.fields[p]

    def e_field(self, e, env):
        return self.member(self.eval(e[1], env), e[2])

    def e_with(self, e, env):
        v = self.eval(e[1], env)
        if e[2] not in v.fields:
            raise TypeError(f"{self.here}: field {e[2]}")
        return Struct(v.name, {**v.fields, e[2]: self.eval(e[3], env)})

    def bind(self, pattern, v, env):
        if pattern[0] == "var":
            if pattern[1] != "_":
                env[pattern[1]] = v
            return
        if len(pattern[1]) != len(v):
            raise TypeError(f"{self.here}: pattern {pattern}")
        for p, x in zip(pattern[1], v):
            self.bind(p, x, env)

    def e_let(self, e, env):
        env = dict(env)
        while e[0] == "let":
            _, pattern, kind, value, body = e
            if value == ("id", "default"):
                v = self.zero(kind)
            else:
                v = self.eval(value, env)
            if isinstance(v, Fun):
                v.name = pattern[1]
            self.bind(pattern, v, env)
            e = body
        return self.eval(e, env)

    def e_fun(self, e, env):
        return Fun(e[1], e[2], env)

    def e_un(self, e, env):
        if e[1] == "-":
            if e[2][0] == "bv":
                return self.word(-e[2][1], e[2][2])
            v = self.eval(e[2], env)
            return self.arithmetic("-", self.word(0, v.width), v)
        v = self.eval(e[2], env)
        if e[1] == "~~~":
            return Bits(v.width, tuple(self.one("not", s) for s in v.parts))
        return not v if isinstance(v, bool) else Bool(self.one("not", v.s))

    def e_bin(self, e, env):
        _, op, x, y = e
        a, b = self.eval(x, env), self.eval(y, env)
        if op in ("&&", "||"):
            return Bool(self.two("and" if op == "&&" else "or", a.s, b.s))
        if op in ("<<<", ">>>"):
            return self.shift(op, a, b)
        if type(a) is int and type(b) is int:
            return {"+": a + b, "-": max(a - b, 0), "*": a * b, "/": a // b if b else 0, "%": a % b if b else a,
                    "==": a == b, "!=": a != b}[op]  # fmt: skip
        if isinstance(a, Count) or isinstance(b, Count):
            return self.count(op, a, b)
        if type(b) is int:
            b = self.word(b, a.width)
        if type(a) is int:
            a = self.word(a, b.width)
        if op == "==":
            return Bool(self.equal(a, b))
        if op == "!=":
            if a.width < 128:
                return Bool(self.compare("NE", a.parts[0], b.parts[0]))
            return Bool(self.one("not", self.equal(a, b)))
        return self.arithmetic(op, a, b)

    def count(self, op, a, b):
        """Natural numbers that stay far below 2^32: a loop index and sums with small constants."""
        t = (a if isinstance(a, Count) else b).s.type
        x, y = (self.const(v, t) if type(v) is int else v.s for v in (a, b))
        if op not in ("+", "*"):
            raise Dynamic(f"{self.here}: {op} on a count")
        if x.type != y.type:
            raise TypeError(f"{self.here}: counts of two widths")
        return Count(self.two({"+": "add", "*": "multiply"}[op], x, y))

    def e_list(self, e, env):
        return [self.eval(x, env) for x in e[1]]

    def e_match(self, e, env):
        v = self.eval(e[1], env)
        (_, none), (var, some) = e[2]["none"], e[2]["some"]
        if v.flag is False:
            return self.eval(none, env)
        r = self.eval(some, {**env, var: v.value})
        if v.flag is True:
            return r
        return self.merge(v.flag.s, r, self.eval(none, env))

    def e_app(self, e, env):
        head, args = e[1], list(e[2])
        while head[0] == "app":
            head, args = head[1], [*head[2], *args]
        if head[0] == "field" or (head[0] == "id" and head[1].endswith(".sshiftRight")):
            if head[0] == "field":
                v, name = self.eval(head[1], env), head[2]
            else:
                v, name = (
                    self.eval(("id", head[1].rsplit(".", 1)[0]), env),
                    "sshiftRight",
                )
            if name == "getD" and args == [("id", "default")]:
                return self.merge(
                    v.flag.s,
                    v.value,
                    self.like(
                        v.value,
                        iter([self.const(0, s.type) for s in self.leaves(v.value)]),
                    ),
                )
            n = self.eval(args[0], env)
            if name != "sshiftRight" or not isinstance(n, int) or v.width == 128:
                raise TypeError(f"{self.here}: {name}")
            i = f"i{v.width}"
            r = self.two(
                "shift_right_arithmetic", self.convert(v.parts[0], i), self.const(n, i)
            )
            return Bits(v.width, (self.convert(r, f"ui{v.width}"),))
        name = head[1]
        if name in env:
            return self.closure(env[name], [self.eval(a, env) for a in args])
        if name == "cond":
            return self.choose(args, env)
        if name in ("loop", "search", "whileLoop"):
            return getattr(self, name)(args, env)
        if name in ("searchM", "whileM"):
            return self.search_more(args, env)
        values = [self.eval(a, env) for a in args]
        if name in self.defs:
            return self.apply(name, values)
        if name.endswith(".mk"):
            fields = self.structs[name[:-3]]
            if len(fields) != len(values):
                raise TypeError(f"{self.here}: {name}")
            return Struct(name[:-3], {f: v for (f, _), v in zip(fields, values)})
        if name in SOFT_OPS:
            return self.apply(SOFT_OPS[name], values)
        literal = args[-1][0] == "bv" and args[-1][1] != 0
        return self.builtin(name, values, literal)

    def closure(self, f, values):
        env = dict(f.env)
        if len(f.params) != len(values):
            raise TypeError(f"{self.here}: arguments of a local function")
        rest = f.params == [("var", "_")]
        if rest and f.seen and f.seen[0] is self.block:
            # The rest of a function, `next ()`, has one value wherever it is used.
            return f.seen[1]
        for p, v in zip(f.params, values):
            self.bind(p, v, env)
        r = self.eval(f.body, env)
        if rest:
            f.seen = self.block, r
        return r

    def choose(self, args, env):
        c = self.eval(args[0], env)
        if isinstance(c, bool):
            return self.eval(args[1] if c else args[2], env)
        a = self.eval(args[1], env)
        return self.merge(c.s, a, self.eval(args[2], env))

    def builtin(self, name, v, literal):
        if name == "some":
            return Opt(True, v[0])
        if name == "bit":
            return Bits(32, (self.convert(v[0].s, "ui32"),))
        if name == "BitVec.setWidth":
            return self.resize(v[1], v[0])
        if name == "BitVec.signExtend":
            return self.resize(v[1], v[0], True)
        if name == "BitVec.ofNat":
            return (
                self.word(v[1], v[0])
                if type(v[1]) is int
                else Bits(v[0], (self.convert(v[1].s, f"ui{v[0]}"),))
            )
        if name in ("BitVec.ult", "BitVec.ule"):
            return Bool(self.less(v[0], v[1], name[-1] == "t"))
        if name in ("BitVec.slt", "BitVec.sle"):
            return Bool(self.less(v[0], v[1], name[-1] == "t", "SIGNED"))
        if name in ("udiv", "urem"):
            return self.divide(name, v[0], v[1], literal)
        if name in ("clz", "clzll"):
            s = v[0].parts[0]
            return self.resize(
                Bits(
                    v[0].width,
                    (
                        self.one(
                            "count_leading_zeros",
                            self.two("or", s, self.const(1, s.type)),
                        ),
                    ),
                ),
                32,
            )
        if name == "ctzll":
            s = v[0].parts[0]
            z, one = self.const(0, s.type), self.const(1, s.type)
            s = self.pick(self.compare("EQ", s, z), one, s)
            low = self.two("and", s, self.two("subtract", z, s))
            return self.resize(
                Bits(
                    64,
                    (
                        self.two(
                            "subtract",
                            self.const(63, s.type),
                            self.one("count_leading_zeros", low),
                        ),
                    ),
                ),
                32,
            )
        if name in ("dneg", "fneg"):
            return Bits(
                v[0].width,
                (
                    self.two(
                        "xor",
                        v[0].parts[0],
                        self.const(1 << (v[0].width - 1), v[0].parts[0].type),
                    ),
                ),
            )
        if name in ("dabs", "fabsf"):
            return Bits(
                v[0].width,
                (
                    self.two(
                        "and",
                        v[0].parts[0],
                        self.const((1 << (v[0].width - 1)) - 1, v[0].parts[0].type),
                    ),
                ),
            )
        if name in ("get", "nth", "at1", "at2", "at64"):
            return self.element(v[0], v[1])
        if name in ("set", "setNth", "put"):
            return self.store(*v)
        if name == "List.replicate":
            return [
                self.word(v[1], 32) if type(v[1]) is int else v[1] for _ in range(v[0])
            ]
        if name == "limbs":
            return [self.word(0, 64) for _ in range(v[0])]
        if name == "divSize":
            d = v[2]
            d = (
                self.word(d, 64)
                if type(d) is int
                else Bits(64, (self.convert(d.s, "ui64"),))
            )
            return self.apply("asif_m64_div_limb", [v[0], v[1], d])[1]
        if name == "Nat.blt":
            if type(v[0]) is int and type(v[1]) is int:
                return v[0] < v[1]
            t = next(x.s.type for x in v if isinstance(x, Count))
            return Bool(
                self.compare(
                    "LT", *(self.const(x, t) if type(x) is int else x.s for x in v)
                )
            )
        raise NameError(f"{self.here}: {name}")

    # ---- tables and arrays

    def constant_of(self, v):
        """The number of a word that is a constant of the text."""
        if isinstance(v, int):
            return v
        if isinstance(v, Bits) and len(v.parts) == 1:
            b = self.block
            while b is not None:
                for (value, t, *rest), s in b.constants.items():
                    if s is v.parts[0] and rest == [True]:
                        return value
                b = b.parent
        return None

    def element(self, t, i):
        if isinstance(t, list):
            k = self.constant_of(i)
            if k is not None:
                if k >= len(t):
                    raise IndexError(f"{self.here}: {k} of {len(t)}")
                return t[k]
            s = i.s if isinstance(i, Count) else i.parts[0]
            r = self.word(0, t[0].width)
            for k, x in enumerate(t):
                r = self.merge(self.compare("EQ", s, self.const(k, s.type)), x, r)
            return r
        body = self.tables[t.table][1]
        if t.index is None and body[0][0] == "list":
            return Row(t.table, i)
        if t.index is None:
            column = body
        else:
            k = self.constant_of(i)
            if k is None:
                return self.cell(t, body, i)
            column, i = (
                [
                    row[1][k] if k < len(row[1]) else ("bv", 0, row[1][0][2])
                    for row in body
                ],
                t.index,
            )
        values, width = [self.literal(x) for x in column], self.width(column[0])
        k = self.constant_of(i)
        if k is not None:
            return self.word(values[k] if k < len(values) else 0, width)
        s = i.s if isinstance(i, Count) else i.parts[0]
        got = self.gather(values, f"ui{width}", s)
        if len(values) >= 1 << int(s.type[2:]):
            return Bits(width, (got,))
        inside = self.compare("LT", s, self.const(len(values), s.type))
        return Bits(width, (self.pick(inside, got, self.const(0, f"ui{width}")),))

    def cell(self, t, body, j):
        """An element of a table with rows, when neither index is a constant: the rows one after another."""
        n = max(len(row[1]) for row in body)
        width = self.width(body[0][1][0])
        values = [
            self.literal(x)
            for row in body
            for x in row[1] + [("bv", 0, width)] * (n - len(row[1]))
        ]
        i, j = (x.s if isinstance(x, Count) else x.parts[0] for x in (t.index, j))
        wide = max(i.type, j.type)
        i, j = self.convert(i, wide), self.convert(j, wide)
        at = self.two("add", self.two("multiply", i, self.const(n, i.type)), j)
        got = self.gather(values, f"ui{width}", at)
        inside = self.two(
            "and",
            *(
                self.compare("LT", x, self.const(k, i.type))
                for x, k in ((i, len(body)), (j, n))
            ),
        )
        return Bits(width, (self.pick(inside, got, self.const(0, f"ui{width}")),))

    def literal(self, x):
        if x[0] == "bv":
            return x[1] % (1 << x[2])
        if x[0] == "un" and x[1] == "-":
            return -x[2][1] % (1 << x[2][2])
        if x[0] == "app" and x[1][1] in ("fneg", "dneg"):
            w = self.width(x[2][0])
            return self.literal(x[2][0]) ^ (1 << (w - 1))
        raise TypeError(f"{self.here}: table entry {x}")

    def width(self, x):
        return (
            x[2]
            if x[0] == "bv"
            else self.width(x[2])
            if x[0] == "un"
            else self.width(x[2][0])
        )

    def store(self, t, i, x):
        k = self.constant_of(i)
        if k is not None:
            if k >= len(t):
                raise IndexError(f"{self.here}: {k} of {len(t)}")
            return [x if j == k else y for j, y in enumerate(t)]
        s = i.s if isinstance(i, Count) else i.parts[0]
        return [
            self.merge(self.compare("EQ", s, self.const(j, s.type)), x, y)
            for j, y in enumerate(t)
        ]

    # ---- loops

    def loop(self, args, env):
        f, n, s = (self.eval(a, env) if i != 1 else a for i, a in enumerate(args))
        guard = None
        if (
            n[0] == "app"
            and n[1] == ("id", "steps")
            or n[0] == "app"
            and n[1] == ("id", "stepsTo")
        ):
            a, b = (self.eval(x, env) for x in n[2])
            ca, cb = self.constant_of(a), self.constant_of(b)
            if ca is None or cb is None:
                guard = (a, b, n[1][1] == "steps")
                n = self.bound()
            else:
                ca, cb = ((x ^ 1 << 31) - (1 << 31) for x in (ca, cb))
                n = max(cb - ca + (n[1][1] == "stepsTo"), 0)
        else:
            n = self.eval(n, env)
            if isinstance(n, Count):
                guard, n = n, self.bound()
        if not isinstance(n, int):
            raise Dynamic(f"{self.here}: a number of steps")

        def step(k, state):
            new = self.closure(f, [k, state])
            if guard is None:
                return new
            if isinstance(guard, Count):
                i = (
                    self.convert(k.s, guard.s.type)
                    if isinstance(k, Count)
                    else self.const(k, guard.s.type)
                )
                return self.merge(self.compare("LT", i, guard.s), new, state)
            index = (
                Bits(32, (self.convert(k.s, "ui32"),))
                if isinstance(k, Count)
                else self.word(k, 32)
            )
            at = self.arithmetic("+", guard[0], index)
            return self.merge(self.less(at, guard[1], guard[2], "SIGNED"), new, state)

        mark = len(self.block.ops), dict(self.block.constants)
        try:
            return self.repeat(step, n, s)
        except (Dynamic, IndexError):
            # The body needs to know its step, so write the steps out.
            del self.block.ops[mark[0] :]
            self.block.constants = mark[1]
        for k in range(n):
            s = step(k, s)
        return s

    def bound(self):
        """The most steps that any lane needs in the next loop of this function whose number varies."""
        self.varying[self.here] = k = self.varying.get(self.here, 0) + 1
        return self.bounds[self.here][k - 1]

    def repeat(self, step, n, state):
        """n steps as a `while`. Its state is a counter, the same number in each lane, and the words."""
        outer = self.block
        zero, one = self.const(0, "i32", False), self.const(1, "i32", False)
        last = self.const(n, "i32", False)
        lane = self.const(0, "ui32")
        inits = [zero, lane, *self.leaves(state)]
        cond, body = Block(outer), Block(outer)
        a = [S(x.type, shaped=x.shaped) for x in inits]
        self.block = cond
        go = S("i1", shaped=False)
        cond.ops.append(
            Op(
                [go],
                "stablehlo.compare LT, {}, {}, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>",
                [a[0], last],
            )
        )
        self.block = body
        try:
            new = step(Count(a[1]), self.like(state, iter(a[2:])))
            j = S("i32", shaped=False)
            body.ops.append(Op([j], "stablehlo.add {}, {} : tensor<i32>", [a[0], one]))
            words = self.leaves(new)
            if id(a[1]) in free(body) | {id(s) for s in words}:
                words.insert(0, self.two("add", a[1], self.const(1, "ui32")))
            else:
                # No lane reads its counter.
                del a[1], inits[1]
            out = [j, *words]
        finally:
            self.block = outer
        if [s.type for s in out] != [s.type for s in inits]:
            raise TypeError(f"{self.here}: a loop changes a type")
        r = [S(x.type, shaped=x.shaped) for x in inits]
        outer.ops.append(Op(r, "while", inits, [(a, cond, [go]), (a, body, out)]))
        return self.like(state, iter(r[len(r) - len(self.leaves(state)) :]))

    def whileLoop(self, args, env):
        """n steps, and a lane whose condition is false keeps its state. `none` if it is still true."""
        go, f, n, s = (self.eval(a, env) for a in args)
        s = self.repeat(
            lambda k, x: self.merge(self.closure(go, [x]).s, self.closure(f, [x]), x),
            n,
            s,
        )
        return Opt(Bool(self.one("not", self.closure(go, [s]).s)), s)

    def search(self, args, env):
        """The first `some` among f 0, ..., f (n-1)."""
        f, n = self.eval(args[0], env), self.eval(args[1], env)
        if not isinstance(n, int):
            raise Dynamic(f"{self.here}: a number of entries")
        r = Opt(False, None)
        for k in range(n):
            x = self.closure(f, [k])
            if r.value is None:
                r = x
            else:
                r = Opt(
                    Bool(self.two("or", r.flag.s, x.flag.s)),
                    self.merge(r.flag.s, r.value, x.value),
                )
        return r

    def search_more(self, args, env):
        """`searchM body next fuel s`, for a constant fuel."""
        fuel = self.eval(args[2], env)
        if fuel == 0:
            return Opt(False, None)
        body, step, s = (
            self.eval(args[0], env),
            self.eval(args[1], env),
            self.eval(args[3], env),
        )
        r = self.closure(body, [s])
        # none: stop with none. some (some r): stop with r. some none: go on.
        if r.flag is not True:
            raise TypeError(f"{self.here}: searchM")
        if fuel == 1:
            return r.value
        rest = self.search_more([args[0], args[1], ("num", fuel - 1), ("id", "$s")],
                                {**env, "$s": self.closure(step, [s])})  # fmt: skip
        return self.merge(r.value.flag.s, Opt(True, r.value.value), rest)

    # ---- functions

    def known(self, v):
        return (
            type(v) is int
            or isinstance(v, Fixed)
            or isinstance(v, Row)
            and v.index is None
        )

    def apply(self, name, values):
        """A call of the translated definition. Natural numbers and tables become part of its name."""
        d = self.defs[name]
        if len(values) != len(d.params):
            raise TypeError(f"{self.here}: {len(values)} arguments of {name}")
        if any(isinstance(v, Row) for v in values):
            # A function of a table is written for its table and its constant arguments.
            values = [
                Fixed(k, v.width)
                if isinstance(v, Bits) and (k := self.constant_of(v)) is not None
                else v
                for v in values
            ]
        fixed = [
            v.table if isinstance(v, Row) else v.value if isinstance(v, Fixed) else v
            for v in values
            if self.known(v)
        ]
        label = name + "".join(f"_{v}" for v in fixed)
        words = [s for v in values if not self.known(v) for s in self.leaves(v)]
        if label not in self.functions:
            self.translate(label, d, values)
        result, types = self.functions[label][2:4]
        if isinstance(result, Opt) and result.flag is False:
            return Opt(False, None)
        r = iter(self.call(label, words, types))
        out = self.like(result, r)
        if isinstance(result, Opt) and result.flag is True:
            out.flag = True
        return out

    def translate(self, label, d, values):
        saved = self.block, self.here
        self.block, self.here = Block(), d.name
        env, params = {}, []
        for (p, _), v in zip(d.params, values):
            if self.known(v):
                env[p] = self.word(v.value, v.width) if isinstance(v, Fixed) else v
                continue
            a = [S(s.type) for s in self.leaves(v)]
            params += a
            env[p] = self.like(v, iter(a))
        result = self.eval(d.body, env)
        if isinstance(result, Opt) and result.flag is False:
            out = []
        else:
            out = self.leaves(result)
        self.functions[label] = (params, self.block, result, [s.type for s in out], out)
        self.order.append(label)
        self.block, self.here = saved

    def need_prelude(self, name):
        if name in self.functions:
            return
        saved = self.block, self.here
        self.block, self.here = Block(), name
        params, out = prelude(self, name)
        self.functions[name] = (params, self.block, None, [s.type for s in out], out)
        self.order.append(name)
        self.block, self.here = saved

    # ---- text

    def text(self, entries, comment):
        """All functions that the entries need, a function before the ones that call it."""
        used, order = set(entries), []
        for label in reversed(self.order):
            if label in used:
                order.insert(0, label)
                block, out = self.functions[label][1], self.functions[label][4]
                prune(block, out)
                used |= called(block)
        lines = [f"// {c}" for c in comment]
        lines += [f"{a} = tensor<{self.lanes}x{t}>" for t, a in LANE.items()]
        lines += [f"{LANE[t]}1 = tensor<{self.lanes}x1x{t}>" for t in ("ui32", "ui64")]
        lines.append(
            "#row = #stablehlo.gather<collapsed_slice_dims = [0], start_index_map = [0], index_vector_dim = 1>"
        )
        for label in order:
            params, block, _, _, out = self.functions[label]
            lines += ["", *self.function(label, params, block, out)]
        return "\n".join(lines) + "\n"

    def function(self, label, params, block, out):
        self.number = 0
        for i, p in enumerate(params):
            p.name = f"%arg{i}"
        sig = ", ".join(f"{p.name}: {self.ty(p.type)}" for p in params)
        ts = ", ".join(self.ty(s.type) for s in out)
        lines = [
            f"func.func private @{label}({sig}) -> {ts if len(out) == 1 else f'({ts})'} {{"
        ]
        self.print(block, "  ", lines)
        lines.append(f"  return {', '.join(s.name for s in out)} : {ts}")
        return [*lines, "}"]

    def print(self, block, pad, lines):
        for op in block.ops:
            if op.form == "while":
                (a, cond, go), (_, body, out) = op.regions
                n = self.number
                self.number += 1
                for i, s in enumerate(a):
                    s.name = f"%s{n}_{i}"
                inits = ", ".join(f"{s.name} = {x.name}" for s, x in zip(a, op.args))
                ts = ", ".join(self.ty(s.type, s.shaped) for s in a)
                lines.append(f"{pad}%{n}:{len(a)} = stablehlo.while({inits}) : {ts}")
                lines.append(f"{pad}cond {{")
                self.print(cond, pad + "  ", lines)
                lines.append(f"{pad}  stablehlo.return {go[0].name} : tensor<i1>")
                lines.append(f"{pad}}} do {{")
                self.print(body, pad + "  ", lines)
                lines.append(
                    f"{pad}  stablehlo.return {', '.join(s.name for s in out)} : {ts}"
                )
                lines.append(f"{pad}}}")
                for i, s in enumerate(op.results):
                    s.name = f"%{n}#{i}"
                continue
            n = self.number
            self.number += 1
            many = len(op.results) > 1
            for i, s in enumerate(op.results):
                s.name = f"%{n}#{i}" if many else f"%{n}"
            lines.append(
                f"{pad}%{n}{f':{len(op.results)}' if many else ''} = {op.form.format(*(s.name for s in op.args))}"
            )


def prune(block, out):
    """Drop operations whose results nothing uses."""
    live = {id(s) for s in out}
    keep = []
    for op in reversed(block.ops):
        if any(id(s) in live for s in op.results):
            keep.append(op)
            live |= {id(s) for s in op.args}
            for _, inner, results in op.regions:
                prune(inner, results)
                live |= {id(s) for s in results}
                live |= free(inner)
    block.ops = keep[::-1]


def free(block):
    r = set()
    for op in block.ops:
        r |= {id(s) for s in op.args}
        for _, inner, results in op.regions:
            r |= free(inner) | {id(s) for s in results}
    return r


def called(block):
    r = set()
    for op in block.ops:
        m = re.match(r"func.call @(\w+)", op.form)
        if m:
            r.add(m[1])
        for _, inner, _ in op.regions:
            r |= called(inner)
    return r


# ------------------------------------------------------------------ 128-bit words


def prelude(m, name):
    """The functions on pairs of 64-bit words, high word first."""

    def arg(*types):
        return [S(t) for t in types]

    u, two, c = "ui64", m.two, lambda v: m.const(v, "ui64")
    if name == "u64_mul_wide":
        # Halves of 32 bits. No sum or product here exceeds 64 bits.
        a, b = p = arg(u, u)
        low, s = c(0xFFFFFFFF), c(32)
        al, ah = two("and", a, low), two("shift_right_logical", a, s)
        bl, bh = two("and", b, low), two("shift_right_logical", b, s)
        ll = two("multiply", al, bl)
        t = two("add", two("multiply", ah, bl), two("shift_right_logical", ll, s))
        v = two("add", two("multiply", al, bh), two("and", t, low))
        hi = two("add", two("multiply", ah, bh), two("shift_right_logical", t, s))
        hi = two("add", hi, two("shift_right_logical", v, s))
        return p, [hi, two("or", two("shift_left", v, s), two("and", ll, low))]
    if name in ("u128_add", "u128_sub", "u128_lt", "u128_mul"):
        ah, al, bh, bl = p = arg(u, u, u, u)
        if name == "u128_add":
            lo = two("add", al, bl)
            carry = m.convert(m.compare("LT", lo, al), u)
            return p, [two("add", two("add", ah, bh), carry), lo]
        if name == "u128_sub":
            borrow = m.convert(m.compare("LT", al, bl), u)
            return p, [
                two("subtract", two("subtract", ah, bh), borrow),
                two("subtract", al, bl),
            ]
        if name == "u128_lt":
            tie = two("and", m.compare("EQ", ah, bh), m.compare("LT", al, bl))
            return p, [two("or", m.compare("LT", ah, bh), tie)]
        hi, lo = m.soft("u64_mul_wide", (al, bl), (u, u))
        cross = two("add", two("multiply", ah, bl), two("multiply", al, bh))
        return p, [two("add", hi, cross), lo]
    if name in ("u128_shl", "u128_shr"):
        # Exactly one or two of the three parts are not shifted out, for every count.
        hi, lo, s = p = arg(u, u, u)
        left, right = ("shift_left", "shift_right_logical")[
            :: 1 if name[-1] == "l" else -1
        ]
        far, near = (hi, lo) if name[-1] == "l" else (lo, hi)
        across = two(right, two(right, near, c(1)), two("subtract", c(63), s))
        r = two("or", two(left, far, s), across)
        r = two("or", r, two(left, near, two("subtract", s, c(64))))
        rest = two(left, near, s)
        return p, [r, rest] if name[-1] == "l" else [rest, r]
    if name == "u128_divide":
        # Quotient (high, low) and remainder by a 64-bit divisor, one bit at a time. A divisor 0 gives
        # the quotient 0 and the low word of the dividend.
        hi, lo, d = p = arg(u, u, u)
        zero = m.compare("EQ", d, c(0))
        e = m.pick(zero, c(1), d)
        q, r = two("divide", hi, e), two("remainder", hi, e)

        def step(_, state):
            w, r = (x.parts[0] for x in state)
            top = m.compare("LT", c((1 << 63) - 1), r)
            r2 = two(
                "or", two("shift_left", r, c(1)), two("shift_right_logical", w, c(63))
            )
            bit = two("or", top, m.compare("LE", e, r2))
            r = m.pick(bit, two("subtract", r2, e), r2)
            w = two("or", two("shift_left", w, c(1)), m.convert(bit, u))
            return Bits(64, (w,)), Bits(64, (r,))

        w, r = (
            x.parts[0] for x in m.repeat(step, 64, (Bits(64, (lo,)), Bits(64, (r,))))
        )
        return p, [m.pick(zero, c(0), q), m.pick(zero, c(0), w), m.pick(zero, lo, r)]
    raise NameError(name)


# ------------------------------------------------------------------ binary64 numbers in integers

SOFT_OPS = {
    "dadd": "soft_add", "dsub": "soft_sub", "dmul": "soft_mul", "ddiv": "soft_div", "dfma": "soft_fma",
    "dsqrt": "soft_sqrt", "dlt": "soft_lt", "dle": "soft_le", "deq": "soft_eq", "drint": "soft_rint",
    "d2i64": "soft_to_i64", "d2i32": "soft_to_i32", "i64d": "soft_of_i64", "u64d": "soft_of_u64",
    "i32d": "soft_of_i32", "u32d": "soft_of_u32", "f2d": "soft_widen", "d2f": "soft_narrow",
    "fadd": "soft32_add", "fsub": "soft32_sub", "fmul": "soft32_mul", "fdiv": "soft32_div", "fmaf": "soft32_fma",
    "sqrtf": "soft32_sqrt", "flt": "soft32_lt", "fle": "soft32_le", "feq": "soft32_eq", "rintf": "soft32_rint",
    "floorf": "soft32_floor", "toInt": "soft32_to_i32", "ofInt": "soft32_of_i32", "ofUInt": "soft32_of_u32",
}  # fmt: skip

# The operations of AsIf/Math64/C.lean on words, in the same language as the definitions. They end in
# `asif_m64_round_even` of fma.h, which rounds m * 2^(e - 2324) for 2^126 <= m < 2^127 and is proved.
SOFT = """namespace AsIf.Math64

def soft_nan (i : W64) : Bool := (BitVec.ult 0x7ff0000000000000#64 i)

def soft_term (i : W64) (s : W64) : Sterm :=
  let u : Sscaled := (asif_m64_normalize i)
  (Sterm.mk ((BitVec.setWidth 128 u.m) <<< 72) (u.e + 0x466#64) s)

def soft_product (i : W64) (j : W64) (s : W64) : Sterm :=
  let u : Sscaled := (asif_m64_normalize i)
  let v : Sscaled := (asif_m64_normalize j)
  (Sterm.mk (((BitVec.setWidth 128 u.m) * (BitVec.setWidth 128 v.m)) <<< 20) ((u.e + v.e) + 52#64) s)

def soft_sum (p : Sterm) (q : Sterm) : Sterm :=
  (cond (BitVec.ult p.e q.e) (asif_m64_add_odd q p) (asif_m64_add_odd p q))

def soft_store (r : Sterm) : W64 :=
  cond (r.m == 0#128)
      (0x0000000000000000#64)
    <|
  let n : W64 := ((asif_m64_zeros r.m) - 1#64)
  (r.s + (asif_m64_round_even (r.m <<< n.toNat) (r.e - n)))

def soft_add (x : W64) (y : W64) : W64 :=
  let i : W64 := (x &&& 0x7fffffffffffffff#64)
  let j : W64 := (y &&& 0x7fffffffffffffff#64)
  let s : W64 := (x &&& 0x8000000000000000#64)
  let t : W64 := (y &&& 0x8000000000000000#64)
  cond ((soft_nan i) || (soft_nan j))
      (0x7ff8000000000000#64)
    <|
  cond (i == 0x7ff0000000000000#64)
      (cond ((j == 0x7ff0000000000000#64) && (s != t)) 0x7ff8000000000000#64 x)
    <|
  cond (j == 0x7ff0000000000000#64)
      (y)
    <|
  cond (i == 0#64)
      (cond (j == 0#64) (x &&& y) y)
    <|
  cond (j == 0#64)
      (x)
    <|
  (soft_store (soft_sum (soft_term i s) (soft_term j t)))

def soft_sub (x : W64) (y : W64) : W64 := (soft_add x (y ^^^ 0x8000000000000000#64))

def soft_mul (x : W64) (y : W64) : W64 :=
  let i : W64 := (x &&& 0x7fffffffffffffff#64)
  let j : W64 := (y &&& 0x7fffffffffffffff#64)
  let s : W64 := ((x ^^^ y) &&& 0x8000000000000000#64)
  cond ((soft_nan i) || (soft_nan j))
      (0x7ff8000000000000#64)
    <|
  cond ((i == 0x7ff0000000000000#64) || (j == 0x7ff0000000000000#64))
      (cond ((i == 0#64) || (j == 0#64)) 0x7ff8000000000000#64 (s ||| 0x7ff0000000000000#64))
    <|
  cond ((i == 0#64) || (j == 0#64))
      (s)
    <|
  (soft_store (soft_product i j s))

def soft_fma (x : W64) (y : W64) (z : W64) : W64 :=
  let i : W64 := (x &&& 0x7fffffffffffffff#64)
  let j : W64 := (y &&& 0x7fffffffffffffff#64)
  let l : W64 := (z &&& 0x7fffffffffffffff#64)
  let s : W64 := ((x ^^^ y) &&& 0x8000000000000000#64)
  let t : W64 := (z &&& 0x8000000000000000#64)
  cond (((soft_nan i) || (soft_nan j)) || (soft_nan l))
      (0x7ff8000000000000#64)
    <|
  cond ((i == 0x7ff0000000000000#64) || (j == 0x7ff0000000000000#64))
      (cond (((i == 0#64) || (j == 0#64)) || ((l == 0x7ff0000000000000#64) && (s != t)))
        0x7ff8000000000000#64 (s ||| 0x7ff0000000000000#64))
    <|
  cond (l == 0x7ff0000000000000#64)
      (z)
    <|
  cond ((i == 0#64) || (j == 0#64))
      (cond (l == 0#64) (s &&& t) z)
    <|
  let p : Sterm := (soft_product i j s)
  (soft_store (cond (l == 0#64) p (soft_sum p (soft_term l t))))

def soft_div (x : W64) (y : W64) : W64 :=
  let i : W64 := (x &&& 0x7fffffffffffffff#64)
  let j : W64 := (y &&& 0x7fffffffffffffff#64)
  let s : W64 := ((x ^^^ y) &&& 0x8000000000000000#64)
  cond (((soft_nan i) || (soft_nan j)) || (((i == 0#64) && (j == 0#64)) || ((i == 0x7ff0000000000000#64) && (j == 0x7ff0000000000000#64))))
      (0x7ff8000000000000#64)
    <|
  cond ((i == 0x7ff0000000000000#64) || (j == 0#64))
      (s ||| 0x7ff0000000000000#64)
    <|
  cond ((i == 0#64) || (j == 0x7ff0000000000000#64))
      (s)
    <|
  let u : Sscaled := (asif_m64_normalize i)
  let v : Sscaled := (asif_m64_normalize j)
  let q : W64 := (cond (BitVec.ule v.m u.m) 1#64 0#64)
  let r : W64 := (cond (BitVec.ule v.m u.m) (u.m - v.m) u.m)
  let (q, r) := loop (fun k (q, r) =>
      let t : W64 := (r <<< 1)
      let b : Bool := (BitVec.ule v.m t)
      let q := (cond b ((q <<< 1) + 1#64) (q <<< 1))
      let r := (cond b (t - v.m) t)
      (q, r)
    ) 55 (q, r)
  let m : W64 := ((q <<< 1) ||| (cond (r == 0#64) 0#64 1#64))
  (soft_store (Sterm.mk ((BitVec.setWidth 128 m) <<< 69) ((u.e - v.e) + 2199#64) s))

def soft_sqrt (x : W64) : W64 :=
  let i : W64 := (x &&& 0x7fffffffffffffff#64)
  cond ((soft_nan i) || ((x != i) && (i != 0#64)))
      (0x7ff8000000000000#64)
    <|
  cond ((i == 0#64) || (i == 0x7ff0000000000000#64))
      (x)
    <|
  let u : Sscaled := (asif_m64_normalize i)
  let a : W64 := ((u.m <<< (u.e &&& 1#64).toNat) <<< 10)
  let q : W64 := 0#64
  let r : W64 := 0#64
  let (q, r, a) := loop (fun k (q, r, a) =>
      let r := ((r <<< 2) ||| (a >>> 62))
      let t : W64 := ((q <<< 2) ||| 1#64)
      let b : Bool := (BitVec.ule t r)
      let q := (cond b ((q <<< 1) + 1#64) (q <<< 1))
      let r := (cond b (r - t) r)
      let a := (a <<< 2)
      (q, r, a)
    ) 55 (q, r, a)
  let m : W64 := ((q <<< 1) ||| (cond (r == 0#64) 0#64 1#64))
  (asif_m64_round_even ((BitVec.setWidth 128 m) <<< 71) ((u.e >>> 1) + 1661#64))

def soft_key (x : W64) : W64 :=
  let i : W64 := (x &&& 0x7fffffffffffffff#64)
  (cond (x == i) (0x8000000000000000#64 + i) (0x8000000000000000#64 - i))

def soft_ordered (x : W64) (y : W64) : Bool :=
  (!((soft_nan (x &&& 0x7fffffffffffffff#64)) || (soft_nan (y &&& 0x7fffffffffffffff#64))))

def soft_lt (x : W64) (y : W64) : Bool := ((soft_ordered x y) && (BitVec.ult (soft_key x) (soft_key y)))

def soft_le (x : W64) (y : W64) : Bool := ((soft_ordered x y) && (BitVec.ule (soft_key x) (soft_key y)))

def soft_eq (x : W64) (y : W64) : Bool := ((soft_ordered x y) && ((soft_key x) == (soft_key y)))

def soft_rint (x : W64) : W64 :=
  let i : W64 := (x &&& 0x7fffffffffffffff#64)
  let s : W64 := (x &&& 0x8000000000000000#64)
  cond (soft_nan i)
      (0x7ff8000000000000#64)
    <|
  cond (BitVec.ule 0x4330000000000000#64 i)
      (x)
    <|
  cond (BitVec.ule i 0x3fe0000000000000#64)
      (s)
    <|
  cond (BitVec.ult i 0x3ff0000000000000#64)
      (s ||| 0x3ff0000000000000#64)
    <|
  let n : W64 := (1075#64 - (i >>> 52))
  let q : W64 := (i >>> n.toNat)
  let r : W64 := (i - (q <<< n.toNat))
  let half : W64 := (1#64 <<< (n - 1#64).toNat)
  let q := (cond ((BitVec.ult half r) || ((r == half) && ((q &&& 1#64) != 0#64))) (q + 1#64) q)
  (s ||| (q <<< n.toNat))

def soft_to_i64 (x : W64) : W64 :=
  let i : W64 := (x &&& 0x7fffffffffffffff#64)
  let e : W64 := (i >>> 52)
  let m : W64 := ((i &&& 0xfffffffffffff#64) ||| 0x10000000000000#64)
  let v : W64 := (cond (BitVec.ult e 1023#64) 0#64
    (cond (BitVec.ult e 1075#64) (m >>> (1075#64 - e).toNat) (m <<< (e - 1075#64).toNat)))
  (cond (x == i) v (0#64 - v))

def soft_to_i32 (x : W64) : W := (BitVec.setWidth 32 (soft_to_i64 x))

def soft_integer (v : W64) (s : W64) : W64 :=
  cond (v == 0#64)
      (0#64)
    <|
  let n : W64 := (BitVec.setWidth 64 (clzll v))
  (s + (asif_m64_round_even ((BitVec.setWidth 128 (v <<< n.toNat)) <<< 63) (2261#64 - n)))

def soft_of_u64 (v : W64) : W64 := (soft_integer v 0#64)

def soft_of_i64 (v : W64) : W64 :=
  let s : W64 := (v &&& 0x8000000000000000#64)
  (soft_integer (cond (s == 0#64) v (0#64 - v)) s)

def soft_of_u32 (v : W) : W64 := (soft_integer (BitVec.setWidth 64 v) 0#64)

def soft_of_i32 (v : W) : W64 := (soft_of_i64 (BitVec.signExtend 64 v))

def soft_widen (x : W) : W64 :=
  let i : W64 := (BitVec.setWidth 64 (x &&& 0x7fffffff#32))
  let s : W64 := ((BitVec.setWidth 64 (x &&& 0x80000000#32)) <<< 32)
  cond (BitVec.ult 0x7f800000#64 i)
      (0x7ff8000000000000#64)
    <|
  cond (i == 0x7f800000#64)
      (s ||| 0x7ff0000000000000#64)
    <|
  cond (i == 0#64)
      (s)
    <|
  cond (BitVec.ule 0x800000#64 i)
      (s ||| ((i <<< 29) + 0x3800000000000000#64))
    <|
  let n : W64 := ((BitVec.setWidth 64 (clzll i)) - 11#64)
  (s ||| (((925#64 - n) <<< 52) + (i <<< n.toNat)))

def soft_narrow (x : W64) : W :=
  let i : W64 := (x &&& 0x7fffffffffffffff#64)
  let s : W := (BitVec.setWidth 32 ((x &&& 0x8000000000000000#64) >>> 32))
  cond (soft_nan i)
      (0x7fc00000#32)
    <|
  let e : W64 := (i >>> 52)
  cond (BitVec.ult e 872#64)
      (s)
    <|
  cond (BitVec.ule 1151#64 e)
      (s ||| 0x7f800000#32)
    <|
  let m : W64 := ((i &&& 0xfffffffffffff#64) ||| 0x10000000000000#64)
  let n : W64 := (cond (BitVec.ult e 897#64) (926#64 - e) 29#64)
  let b : W64 := (cond (BitVec.ult e 897#64) 0#64 (e - 897#64))
  let q : W64 := (m >>> n.toNat)
  let r : W64 := (m - (q <<< n.toNat))
  let half : W64 := (1#64 <<< (n - 1#64).toNat)
  let c : W64 := ((b <<< 23) + q)
  let c := (cond ((BitVec.ult half r) || ((r == half) && ((q &&& 1#64) != 0#64))) (c + 1#64) c)
  (s ||| (BitVec.setWidth 32 c))

end AsIf.Math64
"""

# The same for binary32, in words of 32 bits as far as they go. `soft32_store m k` rounds m * 2^(k - 157)
# for m != 0. A sum has 6 bits below the last one of its larger term and a product 15, and what is lost
# further down makes the last bit odd.
SOFT32 = """namespace AsIf.Math64

structure Spart where
  m : W
  e : W

def soft32_nan (i : W) : Bool := (BitVec.ult 0x7f800000#32 i)

def soft32_part (i : W) : Spart :=
  cond (BitVec.ult i 0x800000#32)
      ((Spart.mk i 1#32))
    <|
  (Spart.mk ((i &&& 0x7fffff#32) ||| 0x800000#32) (i >>> 23))

def soft32_odd (m : W) (s : W) : W :=
  cond (BitVec.ult 31#32 s)
      ((cond (m == 0#32) 0#32 1#32))
    <|
  let q : W := (m >>> s.toNat)
  (cond ((q <<< s.toNat) == m) q (q ||| 1#32))

def soft32_odd64 (m : W64) (s : W) : W64 :=
  cond (BitVec.ult 63#32 s)
      ((cond (m == 0#64) 0#64 1#64))
    <|
  let q : W64 := (m >>> s.toNat)
  (cond ((q <<< s.toNat) == m) q (q ||| 1#64))

def soft32_high (m : W64) : W :=
  let h : W := (BitVec.setWidth 32 (m >>> 32))
  (cond ((BitVec.setWidth 32 m) == 0#32) h (h ||| 1#32))

def soft32_store (m : W) (k : W) : W :=
  let z : W := (clz m)
  let n : W := (cond (BitVec.ult z k) z k)
  let v : W := (m <<< n.toNat)
  let q : W := (v >>> 8)
  let r : W := ((v &&& 255#32) + (q &&& 1#32))
  let c : W := (((k - n) <<< 23) + q)
  let c := (cond (BitVec.ult 128#32 r) (c + 1#32) c)
  (cond (BitVec.ult c 0x7f800000#32) c 0x7f800000#32)

def soft32_place (m : W) (k : W) : W :=
  let b : Bool := (BitVec.slt k 0#32)
  (soft32_store (cond b (soft32_odd m (0#32 - k)) m) (cond b 0#32 k))

def soft32_add (x : W) (y : W) : W :=
  let b : Bool := (BitVec.ult (x &&& 0x7fffffff#32) (y &&& 0x7fffffff#32))
  let g : W := (cond b y x)
  let l : W := (cond b x y)
  let i : W := (g &&& 0x7fffffff#32)
  cond (soft32_nan i)
      (0x7fc00000#32)
    <|
  cond (i == 0x7f800000#32)
      (cond ((g ^^^ l) == 0x80000000#32) 0x7fc00000#32 g)
    <|
  let u : Spart := (soft32_part i)
  let v : Spart := (soft32_part (l &&& 0x7fffffff#32))
  let m : W := (u.m <<< 6)
  let t : W := (soft32_odd (v.m <<< 6) (u.e - v.e))
  let r : W := (cond (((g ^^^ l) &&& 0x80000000#32) == 0#32) (m + t) (m - t))
  cond (r == 0#32)
      ((g &&& l) &&& 0x80000000#32)
    <|
  ((g &&& 0x80000000#32) ||| (soft32_store r (u.e + 1#32)))

def soft32_sub (x : W) (y : W) : W := (soft32_add x (y ^^^ 0x80000000#32))

def soft32_mul (x : W) (y : W) : W :=
  let i : W := (x &&& 0x7fffffff#32)
  let j : W := (y &&& 0x7fffffff#32)
  let s : W := ((x ^^^ y) &&& 0x80000000#32)
  cond ((soft32_nan i) || (soft32_nan j))
      (0x7fc00000#32)
    <|
  cond ((i == 0x7f800000#32) || (j == 0x7f800000#32))
      (cond ((i == 0#32) || (j == 0#32)) 0x7fc00000#32 (s ||| 0x7f800000#32))
    <|
  cond ((i == 0#32) || (j == 0#32))
      (s)
    <|
  let u : Spart := (soft32_part i)
  let v : Spart := (soft32_part j)
  let p : W64 := ((BitVec.setWidth 64 u.m) * (BitVec.setWidth 64 v.m))
  let n : W := (clzll p)
  (s ||| (soft32_place (soft32_high (p <<< n.toNat)) (((u.e + v.e) - 111#32) - n)))

def soft32_fma (x : W) (y : W) (z : W) : W :=
  let i : W := (x &&& 0x7fffffff#32)
  let j : W := (y &&& 0x7fffffff#32)
  let l : W := (z &&& 0x7fffffff#32)
  let s : W := ((x ^^^ y) &&& 0x80000000#32)
  let t : W := (z &&& 0x80000000#32)
  cond (((soft32_nan i) || (soft32_nan j)) || (soft32_nan l))
      (0x7fc00000#32)
    <|
  cond ((i == 0x7f800000#32) || (j == 0x7f800000#32))
      (cond (((i == 0#32) || (j == 0#32)) || ((l == 0x7f800000#32) && (s != t)))
        0x7fc00000#32 (s ||| 0x7f800000#32))
    <|
  cond (l == 0x7f800000#32)
      (z)
    <|
  let u : Spart := (soft32_part i)
  let v : Spart := (soft32_part j)
  let w : Spart := (soft32_part l)
  let p : W64 := ((BitVec.setWidth 64 u.m) * (BitVec.setWidth 64 v.m))
  let n : W := ((clzll p) - 1#32)
  let e : W := (cond (p == 0#64) 0#32 (((u.e + v.e) + 145#32) - n))
  let f : W := (w.e + 256#32)
  let p := (p <<< n.toNat)
  let c : W64 := ((BitVec.setWidth 64 w.m) <<< 39)
  let b : Bool := (BitVec.ult e f)
  let g : W64 := (cond b c p)
  let o : W64 := (soft32_odd64 (cond b p c) (cond b (f - e) (e - f)))
  let k : W := (cond b f e)
  let less : Bool := (BitVec.ult g o)
  let r : W64 := (cond (s == t) (g + o) (cond less (o - g) (g - o)))
  let a : W := (cond ((s == t) || (b == less)) s t)
  cond (r == 0#64)
      (s &&& t)
    <|
  let n : W := (clzll r)
  (a ||| (soft32_place (soft32_high (r <<< n.toNat)) ((k - 256#32) - n)))

def soft32_div (x : W) (y : W) : W :=
  let i : W := (x &&& 0x7fffffff#32)
  let j : W := (y &&& 0x7fffffff#32)
  let s : W := ((x ^^^ y) &&& 0x80000000#32)
  cond (((soft32_nan i) || (soft32_nan j)) || ((i == j) && ((i == 0#32) || (i == 0x7f800000#32))))
      (0x7fc00000#32)
    <|
  cond ((i == 0x7f800000#32) || (j == 0#32))
      (s ||| 0x7f800000#32)
    <|
  cond ((i == 0#32) || (j == 0x7f800000#32))
      (s)
    <|
  let u : Spart := (soft32_part i)
  let v : Spart := (soft32_part j)
  let g : W := (clz u.m)
  let l : W := (clz v.m)
  let a : W := (u.m <<< (g - 8#32).toNat)
  let d : W := (v.m <<< (l - 8#32).toNat)
  let b : Bool := (BitVec.ule d a)
  let q : W := (cond b 1#32 0#32)
  let r : W := (cond b (a - d) a)
  let (q, r) := loop (fun k (q, r) =>
      let t : W := (r <<< 1)
      let b : Bool := (BitVec.ule d t)
      let q := (cond b ((q <<< 1) + 1#32) (q <<< 1))
      let r := (cond b (t - d) t)
      (q, r)
    ) 26 (q, r)
  let m : W := ((q <<< 1) ||| (cond (r == 0#32) 0#32 1#32))
  (s ||| (soft32_place m (((u.e - g) + 130#32) - (v.e - l))))

def soft32_sqrt (x : W) : W :=
  let i : W := (x &&& 0x7fffffff#32)
  cond ((soft32_nan i) || ((x != i) && (i != 0#32)))
      (0x7fc00000#32)
    <|
  cond ((i == 0#32) || (i == 0x7f800000#32))
      (x)
    <|
  let u : Spart := (soft32_part i)
  let n : W := (clz u.m)
  let e : W := ((u.e + 30#32) - n)
  let o : W := (e &&& 1#32)
  let a : W := (u.m <<< (n - o).toNat)
  let q : W := 0#32
  let r : W := 0#32
  let (q, r, a) := loop (fun k (q, r, a) =>
      let r := ((r <<< 2) ||| (a >>> 30))
      let t : W := ((q <<< 2) ||| 1#32)
      let b : Bool := (BitVec.ule t r)
      let q := (cond b ((q <<< 1) + 1#32) (q <<< 1))
      let r := (cond b (r - t) r)
      let a := (a <<< 2)
      (q, r, a)
    ) 27 (q, r, a)
  let m : W := ((q <<< 1) ||| (cond (r == 0#32) 0#32 1#32))
  (soft32_store m (((e + o) >>> 1) + 55#32))

def soft32_key (x : W) : W :=
  let i : W := (x &&& 0x7fffffff#32)
  (cond (x == i) (0x80000000#32 + i) (0x80000000#32 - i))

def soft32_ordered (x : W) (y : W) : Bool :=
  (!((BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) || (BitVec.ult 0x7f800000#32 (y &&& 0x7fffffff#32))))

def soft32_lt (x : W) (y : W) : Bool := ((soft32_ordered x y) && (BitVec.ult (soft32_key x) (soft32_key y)))

def soft32_le (x : W) (y : W) : Bool := ((soft32_ordered x y) && (BitVec.ule (soft32_key x) (soft32_key y)))

def soft32_eq (x : W) (y : W) : Bool := ((soft32_ordered x y) && ((soft32_key x) == (soft32_key y)))

def soft32_rint (x : W) : W :=
  let i : W := (x &&& 0x7fffffff#32)
  let s : W := (x &&& 0x80000000#32)
  cond (BitVec.ult 0x7f800000#32 i)
      (0x7fc00000#32)
    <|
  cond (BitVec.ule 0x4b000000#32 i)
      (x)
    <|
  cond (BitVec.ule i 0x3f000000#32)
      (s)
    <|
  cond (BitVec.ult i 0x3f800000#32)
      (s ||| 0x3f800000#32)
    <|
  let n : W := (150#32 - (i >>> 23))
  let q : W := (i >>> n.toNat)
  let r : W := (i - (q <<< n.toNat))
  let half : W := (1#32 <<< (n - 1#32).toNat)
  let q := (cond ((BitVec.ult half r) || ((r == half) && ((q &&& 1#32) != 0#32))) (q + 1#32) q)
  (s ||| (q <<< n.toNat))

def soft32_floor (x : W) : W :=
  let i : W := (x &&& 0x7fffffff#32)
  let s : W := (x &&& 0x80000000#32)
  cond (BitVec.ult 0x7f800000#32 i)
      (0x7fc00000#32)
    <|
  cond ((BitVec.ule 0x4b000000#32 i) || (i == 0#32))
      (x)
    <|
  cond (BitVec.ult i 0x3f800000#32)
      (cond (s == 0#32) 0#32 0xbf800000#32)
    <|
  let n : W := (150#32 - (i >>> 23))
  let q : W := (i >>> n.toNat)
  let q := (cond ((s != 0#32) && ((q <<< n.toNat) != i)) (q + 1#32) q)
  (s ||| (q <<< n.toNat))

def soft32_to_i32 (x : W) : W :=
  let e : W := ((x &&& 0x7fffffff#32) >>> 23)
  let m : W := ((x &&& 0x7fffff#32) ||| 0x800000#32)
  let v : W := (cond (BitVec.ult e 150#32) (m >>> (150#32 - e).toNat) (m <<< (e - 150#32).toNat))
  (cond ((x &&& 0x80000000#32) == 0#32) v (0#32 - v))

def soft32_of_u32 (v : W) : W := (cond (v == 0#32) 0#32 (soft32_store v 157#32))

def soft32_of_i32 (v : W) : W :=
  let s : W := (v &&& 0x80000000#32)
  (s ||| (soft32_of_u32 (cond (s == 0#32) v (0#32 - v))))

end AsIf.Math64
"""

# ------------------------------------------------------------------ the functions

COMPLETE = ["cbrt", "rsqrt", "fma", "fmod", "hypot", "fmaf", "fmodf", "hypotf"]
# These return an `Option`: the fast path, and a flag for the lanes that it decides.
PARTIAL = [
    "exp", "exp2", "exp10", "expm1", "log", "log2", "log10", "log1p", "sin", "cos", "tan", "sinpi", "cospi",
    "tanpi", "asin", "acos", "atan", "asinpi", "acospi", "atanpi", "sinh", "cosh", "tanh", "asinh", "acosh",
    "atanh", "atan2", "pow", "powf", "atan2f",
]  # fmt: skip
# The first precision of the slow path has a fixed size for these: 7 limbs.
SECOND = ["exp", "exp2", "exp10", "log", "log2", "log10"]
# Steps of a loop whose number depends on the lane: (2045 >> 6) + 1 and 253 / 40 + 1.
BOUNDS = {
    "as_if_fmod_cr": [32],
    "as_if_fmodf_cr": [7],
    "asif_m64_pow_tie": [34, 32],
    "asif_m64_powf_tie": [16, 8],
}


def load():
    """The definitions, structures and tables of the subset, by name."""
    defs, structs, tables = {}, {}, {}
    for path in sorted((ROOT / "AsIf/Math64/Source").glob("*.lean")):
        read_module(path.read_text(), defs, structs, tables)
    read_module(SOFT, defs, structs, tables)
    read_module(SOFT32, defs, structs, tables)
    return defs, structs, tables


# A definition, and a value for each argument that is a natural number.
JOBS = (
    [(f, None) for f in COMPLETE] + [(f, 0) for f in PARTIAL] + [(f, 1) for f in SECOND]
)
COMMENT = [
    "Written by kernels/tpu/math64_hlo.py from AsIf/Math64/Source. Do not edit.",
    "In each lane @f is AsIf.Math64.f, and a number at the end of its name is an argument `Nat`:",
    "the fuel, or a number of limbs. An `Option` is a flag, true for `some`, and the value.",
]


def library(source, bounds, jobs, comment, lanes=LANES):
    """The text with a function for each job and for what it calls."""
    m = Module(*source, lanes, bounds)
    for name, fuel in jobs:
        m.block = Block()
        params = source[0][f"as_if_{name}_cr"].params
        m.apply(
            f"as_if_{name}_cr",
            [fuel if t == ("Nat",) else m.zero(t) for _, t in params],
        )
    return m.text(
        [
            f"as_if_{name}_cr" + ("" if fuel is None else f"_{fuel}")
            for name, fuel in jobs
        ],
        comment,
    )


def generate(jobs=JOBS, lanes=LANES):
    return library(load(), BOUNDS, jobs, COMMENT, lanes)
