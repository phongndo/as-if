"""Whether `lean_defined64.py` writes the condition of each operation that it knows, and stops at the
others.

- `Conditions` compares the text for small functions.
- `Evaluated` lets Lean compute the conditions of small functions, for arguments where C defines
  everything and for arguments where one operation is undefined. `WRONG` has changes to the program
  and to `DefinedC.lean`. After each one at least one of these results must be wrong.
- `Planted` plants an undefined operation in a header. Lean must refute its theorem.
- `Nans` runs the public functions in C with other bits for each NaN, on a sample of arguments.

  python3 -B tests/oracle/test_lean_defined64.py
"""

import re
import shutil
import struct
import subprocess
import sys
import tempfile
import types
import unittest
import unittest.mock
from functools import partialmethod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tests.oracle import lean_core as base
from tests.oracle import lean_core64 as core64
from tests.oracle import lean_defined64 as defined
from tests.oracle import test_lean_core64 as refusals

# Case name, header, function, edit and arguments reaching the undefined operation.
PLANTED = [
    ("cbrt_zero", "cbrt", "cbrtd", "u - 1 >= 0x7fefffffffffffff", "u > 0x7fefffffffffffff", [0]),
    ("cbrt_index", "cbrt", "cbrtd", "n.e % 3", "n.e % 4", [0x000FFFFFFFFFFFFF]),
    ("cbrt_shift", "wide", "cbrtd", "__builtin_clzll(u) - 11", "__builtin_clzll(u) + 1", [1]),
    ("rsqrt_zero", "rsqrt", "rsqrtd", "u - 1 >= 0x7fefffffffffffff", "u > 0x7fefffffffffffff", [0]),
    ("rsqrt_index", "rsqrt", "rsqrtd", "n.e % 2;", "n.e;", [0x3FF0000000000000]),
    # 1 + 2^-60, and the triangle with the sides 3, 4 and 5
    ("fmaf_shift", "fmaf", "fmaf", "u = u + 1;", "u = u + (1ull << (u >> 52));",
     [0x3F800000, 0x3F800000, 0x21800000]),
    ("hypotf_modulo", "hypotf", "hypotf", "(u & 0xfffffff) == 0", "u % (u & 0xfffffff) == 0",
     [0x40400000, 0x40800000]),
    # 1 mod 0, and 2^100 mod 1 with two steps of the loop
    ("fmodf_zero", "fmodf", "fmodf", " || b == 0)", ")", [0x3F800000, 0]),
    ("fmodf_tail", "fmodf", "fmodf", "k % 40", "k", [0x71800000, 0x3F800000]),
    ("fmodf_loop", "fmodf", "fmodf", "m = asif_m64_shift_mod(m, 40, n)", "m = asif_m64_shift_mod(m, 64, n)",
     [0x71800000, 0x3F800000]),
]  # fmt: skip
FUNCTIONS = sorted({f for _, _, f, _, _, _ in PLANTED})


def double(x):
    return struct.unpack("<Q", struct.pack("<d", x))[0]


NAN, INFINITY = 0x7FF8000000000000, 0x7FF0000000000000
MAX, MIN, SIZE = 2**31 - 1, -(2**31), 2**64
TABLES = """
static const uint64_t ASIF_M64_T[4] = {1, 2, 3, 4};
static const double ASIF_M64_ROWS[2][3] = {{1.0, 2.0, 3.0}, {4.0, 5.0, 6.0}};
static inline __attribute__((noinline)) uint64_t asif_m64_entry(uint64_t x) { return ASIF_M64_T[x]; }
static inline uint64_t asif_m64_first(uint64_t y) {
    for (uint64_t n = 0;; n = n + 1) { if (ASIF_M64_T[n] == y) return n + 2; }
}
"""
FOUR = "uint64_t *r = asif_m64_limbs(4); "
DONE = " asif_m64_free(r); return v;"

# A name, the body of a function of (uint64_t x, uint64_t y, int i, int j), the arguments for which C
# defines all operations, and those for which it does not. Arguments that are left out are 0. A
# function with a loop without bound has the number of its steps first.
CASES = [
    # Tables, and rows of them
    ("table", "return ASIF_M64_T[x];", [(3,)], [(4,), (SIZE - 1,)]),
    ("table_signed", "return ASIF_M64_T[i];", [(0, 0, 3)], [(0, 0, 4), (0, 0, -1)]),
    ("row", "return asif_m64_d2u(ASIF_M64_ROWS[x][2]);", [(1,)], [(2,)]),
    ("column", "return asif_m64_d2u(ASIF_M64_ROWS[1][x]);", [(2,)], [(3,)]),
    ("local", "uint64_t v[3] = {x, y, 5}; v[y] = 1; return v[0];", [(0, 2)], [(0, 3)]),
    # Limbs
    ("read", FOUR + "uint64_t v = r[x];" + DONE, [(3,)], [(4,)]),
    ("read_first", "uint64_t *r = asif_m64_limbs((asif_m64_size)x); uint64_t v = r[0];" + DONE,
     [(1,)], [(0,)]),
    ("write", FOUR + "r[x] = 7; uint64_t v = r[0];" + DONE, [(3,)], [(4,)]),
    ("write_loop", FOUR + "for (asif_m64_size n = 0; n < (asif_m64_size)x; n++) r[n] = 7;"
     " uint64_t v = r[0];" + DONE, [(4,), (0,)], [(5,)]),
    ("write_called", FOUR + "uint64_t v = asif_m64_mul_limb(r, (asif_m64_size)x, y);" + DONE,
     [(4, 9)], [(5, 9)]),
    ("read_called", FOUR + "uint64_t *u = asif_m64_limbs((asif_m64_size)x); asif_m64_copy(r, u, 4);"
     " uint64_t v = r[0]; asif_m64_free(u);" + DONE, [(4,), (5,)], [(3,)]),
    ("product", FOUR + "uint64_t *u = asif_m64_limbs((asif_m64_size)x); asif_m64_mul(u, r, r, 4);"
     " uint64_t v = u[0]; asif_m64_free(u);" + DONE, [(8,)], [(7,)]),
    ("top", "asif_m64_size n = (asif_m64_size)x; uint64_t *r = asif_m64_limbs(n);"
     " for (asif_m64_size m = 0; m < n; m++) r[n - 1 - m] = y;"
     " asif_m64_size l = n - 1; uint64_t v = r[l];" + DONE, [(1,), (6, 1)], [(0,)]),
    ("size_divisor", FOUR + "asif_m64_div_size(r, 4, (asif_m64_size)x); uint64_t v = r[0];" + DONE,
     [(1,)], [(0,)]),
    ("size_limbs", FOUR + "asif_m64_div_size(r, (asif_m64_size)x, 3); uint64_t v = r[0];" + DONE,
     [(4,)], [(5,)]),
    # Sizes
    ("negative",
     ("asif_m64_size n = (asif_m64_size)x; asif_m64_size m = n - 2;"
      " return m == 0 ? 1 : 2;"), [(2,)], [(1,)]),
    ("twice", "asif_m64_size n = 2 * (asif_m64_size)x; return n == 0 ? 1 : 2;",
     [(SIZE // 2 - 1,)], [(SIZE // 2,)]),
    ("plus", "return (asif_m64_size)x + 3 < (asif_m64_size)y ? 1 : 2;", [(SIZE - 4,)], [(SIZE - 3,)]),
    ("next", "asif_m64_size n = (asif_m64_size)x; n++; return n == 0 ? 1 : 2;",
     [(SIZE - 2,)], [(SIZE - 1,)]),
    ("last", "asif_m64_size n = (asif_m64_size)x; n--; return n == 0 ? 1 : 2;", [(1,)], [(0,)]),
    ("add_size", "asif_m64_size n = (asif_m64_size)x; n += 5; return n == 0 ? 1 : 2;",
     [(SIZE - 6,)], [(SIZE - 5,)]),
    ("size_by_size", "asif_m64_size n = 9 / (asif_m64_size)x; return n == 0 ? 1 : 2;",
     [(1,)], [(0,)]),
    ("memory", "uint64_t *r = asif_m64_limbs(2 * (asif_m64_size)x); uint64_t v = 0;" + DONE,
     [(3,)], [(SIZE // 2,)]),
    # Shifts and counts of zeros
    ("shift_left", "return x << y;", [(1, 63)], [(1, 64)]),
    ("shift_right", "return x >> i;", [(1, 0, 63)], [(1, 0, 64), (1, 0, -1)]),
    ("shift_wide", "return (uint64_t)((unsigned __int128)x >> y);", [(1, 127)], [(1, 128)]),
    ("shift_assign", "x <<= y; return x;", [(1, 63)], [(1, 64)]),
    ("shift_signed", "return (uint64_t)(i << j);", [(0, 0, 1, 30)],
     [(0, 0, 1, 31), (0, 0, 2, 30), (0, 0, -1, 1), (0, 0, 0, 32)]),
    ("shift_number", "return (uint64_t)((int)0x7fffffff >> i);", [(0, 0, 31)], [(0, 0, 32)]),
    ("shift_by_cast", "return x << (int64_t)3;", [()], []),
    ("shift_one", "return (uint64_t)((int64_t)1 << j);", [(0, 0, 0, 62)], [(0, 0, 0, 63)]),
    ("clz", "return (uint64_t)__builtin_clzll(x);", [(1,)], [(0,)]),
    ("ctz", "return (uint64_t)__builtin_ctzll(x);", [(1,)], [(0,)]),
    ("normalize", "asif_m64_scaled n = asif_m64_normalize(x); return n.m;", [(1,)], [(0,)]),
    # Signed arithmetic
    ("add", "return (uint64_t)(i + j);", [(0, 0, MAX, 0), (0, 0, MIN, MAX)],
     [(0, 0, MAX, 1), (0, 0, MIN, -1)]),
    ("subtract", "return (uint64_t)(i - j);", [(0, 0, -1, MIN), (0, 0, MIN, 0)],
     [(0, 0, 0, MIN), (0, 0, MIN, 1)]),
    ("multiply", "return (uint64_t)(i * j);", [(0, 0, MIN, 1), (0, 0, 46340, 46340)],
     [(0, 0, MIN, -1), (0, 0, 46341, 46341)]),
    ("negate", "return (uint64_t)-i;", [(0, 0, MAX)], [(0, 0, MIN)]),
    ("negate_least", "int a = -(int)0x80000000; return (uint64_t)a;", [], [()]),
    ("negate_least64", "int64_t a = -(int64_t)0x8000000000000000; return (uint64_t)a;", [], [()]),
    ("negate_other", "int a = -(int)0xfffffffe; return (uint64_t)a;", [()], []),
    ("increment", "i++; return x;", [(0, 0, MAX - 1)], [(0, 0, MAX)]),
    ("decrement", "i--; return x;", [(0, 0, MIN + 1)], [(0, 0, MIN)]),
    ("add_assign", "i += j; return x;", [(0, 0, MAX, 0)], [(0, 0, MAX, 1)]),
    ("field", "asif_m64_scaled n = {x, y}; n.e = n.e + 1; return n.m >> n.e;", [(1, 62)], [(1, 63)]),
    # Division
    ("divide", "return x / y;", [(1, 1)], [(1, 0)]),
    ("rest", "return x % y;", [(1, 1)], [(1, 0)]),
    # The outer cast changes the literal.
    ("divide_cast", "return x / (uint64_t)(uint32_t)(uint64_t)0x100000000;", [], [()]),
    ("size_by_cast",
     ("asif_m64_size n = (asif_m64_size)x / (uint32_t)(uint64_t)0x100000000;"
      " return n == 0 ? 1 : 2;"), [], [()]),
    ("divide_other_cast", "return x / (uint64_t)(uint32_t)(uint64_t)0x100000001;", [()], []),
    ("shift_signed_cast", "return (uint64_t)((int64_t)(int)0x80000000 << 1);", [], [()]),
    # From binary64 to integers: the integer part must fit.
    ("to_int", "return (uint64_t)(int)asif_m64_u2d(x);",
     [(double(2147483647.9999998),), (double(-2147483648.9999995),), (double(-0.5),)],
     [(double(2147483648.0),), (double(-2147483649.0),), (NAN,), (INFINITY,)]),
    ("to_int64", "return (uint64_t)(int64_t)asif_m64_u2d(x);",
     [(double(9223372036854774784.0),), (double(-9223372036854775808.0),)],
     [(double(9223372036854775808.0),), (double(-9223372036854777856.0),), (NAN,),
      (INFINITY + 2**63,)]),
    ("to_int_index", "return ASIF_M64_T[(int)asif_m64_u2d(x)];", [(double(3.75),)],
     [(double(4.0),), (double(-1.0),), (double(1e300),)]),
    # Only what is executed counts.
    ("choice", "return x < 4 ? ASIF_M64_T[x] : 0;", [(3,), (4,)], []),
    ("other_choice", "return x < 3 ? 0 : ASIF_M64_T[x];", [(3,), (0,)], [(4,)]),
    ("and", "if (x < 5 && ASIF_M64_T[x] > 1) return 1; return 0;", [(3,), (5,)], [(4,)]),
    ("or", "if (x > 4 || ASIF_M64_T[x] > 1) return 1; return 0;", [(3,), (5,)], [(4,)]),
    ("early_return", "if (x > 4) return 0; return ASIF_M64_T[x];", [(3,), (5,)], [(4,)]),
    ("branch", "if (x > 4) x = 0; else y = ASIF_M64_T[x]; return y / x;", [(3,)],
     [(4,), (5,), (0,)]),
    ("helper", "return asif_m64_entry(x + 1);", [(2,)], [(3,)]),
    # Counted loops: the state changes from step to step.
    ("steps", "for (int k = 0; k < i; k++) { x = x + ASIF_M64_T[y]; y = y + 1; } return x;",
     [(0, 0, 4), (0, 9, 0), (0, 9, -5)], [(0, 0, 5), (0, 4, 1)]),
    ("after_steps", "for (int k = 0; k < 3; k++) y = y + 1; return ASIF_M64_T[y];", [(0, 0)],
     [(0, 1)]),
    ("nested",
     ("for (int k = 0; k < i; k++) { for (int l = 0; l < j; l++) y = y + 1;"
      " x = ASIF_M64_T[y]; } return x;"), [(0, 0, 3, 1)], [(0, 0, 4, 1), (0, 0, 2, 2)]),
    # Loops without bound: the first number is how many steps run.
    ("while_body", "while (x != y) { i = (int)ASIF_M64_T[x]; x = x + 1; } return x;",
     [(9, 0, 4), (5, 0, 9 - 5), (4, 0, 9)], [(5, 0, 9), (90, 0, 9)]),
    ("while_test", "while (ASIF_M64_T[x] != y) x = x + 1; return x;",
     [(9, 0, 4), (4, 0, 9)], [(5, 0, 9), (90, 0, 9)]),
    ("after_while", "while (x != 2) x = x + 1; return ASIF_M64_T[x + y];",
     [(9, 0, 1), (2, 0, 2)], [(3, 0, 2), (9, 0, 2)]),
    ("forever",
     ("for (asif_m64_size n = 1;; n = asif_m64_more(n)) {"
      " if (ASIF_M64_T[n] == y) return 1; }"), [(9, 0, 3), (2, 0, 9)], [(3, 0, 9), (90, 0, 9)]),
    ("forever_step", "for (uint64_t n = 0;; n = n + ASIF_M64_T[n]) { if (n == y) return 1; }",
     [(9, 0, 3), (4, 0, 7), (9, 0, 7)], [(5, 0, 9), (90, 0, 9)]),
    # asif_m64_more stops the program for 2^54 and more.
    ("stop",
     ("for (asif_m64_size n = (asif_m64_size)x;; n = asif_m64_more(n)) {"
      " asif_m64_size m = 512 * n; if (m == (asif_m64_size)y) return 1; }"),
     [(9, 2**54), (9, 2**54 - 1), (9, 2**53)], [(9, 2**55)]),
    ("stop_later",
     ("for (asif_m64_size n = (asif_m64_size)x;; n = asif_m64_more(n)) {"
      " asif_m64_size m = 1024 * n; if (m == (asif_m64_size)y) return 1; }"),
     [(1, 2**54 - 1), (54, 1)], [(2, 2**54 - 1), (55, 1)]),
    ("unbounded_call", "uint64_t v = asif_m64_first(y); return ASIF_M64_T[v];",
     [(9, 0, 1), (9, 0, 2), (2, 0, 3)], [(3, 0, 3), (9, 0, 3), (9, 0, 9)]),
    ("returned_call", "if (x == 0) return 0; return asif_m64_first(y);",
     [(9, 1, 4), (9, 0, 9), (4, 1, 9)], [(5, 1, 9)]),
    # No condition: unsigned numbers wrap, and casts between integers keep the bits.
    ("wraps", "return (x + y) * 3 - (uint64_t)(int64_t)i + (uint32_t)x;",
     [(SIZE - 1, SIZE - 1, MIN)], []),
]  # fmt: skip

# Wrong programs: a change to `lean_defined64.py`, or to the definitions in `DefinedC.lean`.
WRONG = [
    ("index", "if n is None else n})", "if n is None else n + 1})"),
    ("length", "{self.term(table)}.length", "({self.term(table)}.length + 1)"),
    ("no index", 'return [*inside(), *self.index(*kids(node))]', "return inside()"),
    ("target of a write",
     ('return [n for c in kids(node) for n in self.needs(c)]\n'
      '        if kind == "CompoundAssign'),
     ('return self.needs(kids(node)[1])\n'
      '        if kind == "CompoundAssign')),
    ("size", 'return [f"(inSize ({x} {op} {y}))"]', "return []"),
    ("negative size", 'return [f"(Nat.ble {y} {x})"]', "return []"),
    ("size as divisor", 'else [f"({y} != 0)"]', "else []"),
    ("next size", 'f"(inSize ({v} + 1))"', 'f"(inSize {v})"'),
    ("last size", 'f"(Nat.ble 1 {v})"', 'f"(Nat.ble 0 {v})"'),
    ("limbs over a size",
     ('return [*needs, f"(asif_m64_div_limb_defined {r} {n} '
      '(BitVec.ofNat 64 {d}))"]'), "return needs"),
    ("count of zeros", 'return [*needs, f"({self.term(a)} != 0#{core64.WIDTH[ctype(a)]})"]',
     "return needs"),
    ("shift", 'f"(Nat.blt {n} {width})"', 'f"(Nat.ble {n} {width})"'),
    ("signed shift", "(2^{width - 1})", "(2^{width})"),
    ("signed overflow", "if op in OVERFLOW:\n            if signed:",
     "if op in OVERFLOW:\n            if False:"),
    ("negation", 'return [*inside(), f"(!(BitVec.negOverflow {self.term(a)}))"]', "pass"),
    ("counter", 'return [*self.needs(a), f"(!(BitVec.{fn} {self.term(a)} {one}))"]', "pass"),
    ("cast of a literal", "from tests.oracle.lean_core import constant as value\n",
     ("def value(node):\n    node = strip(node)\n"
      '    if node["kind"] in ("ImplicitCastExpr", "CStyleCastExpr"):\n'
      "        return value(kids(node)[0])\n"
      '    return int(node["value"]) if node["kind"] == "IntegerLiteral" else None\n')),
    ("divisor", 'return needs if literal else [*needs, f"({self.term(b)} != 0#{width})"]',
     "return needs"),
    ("conversion", 'return [*inside(), f"({FITS[fn]} {x})"]', "return inside()"),
    ("narrow conversion", '"d2i32": "fitsI32"', '"d2i32": "fitsI64"'),
    ("sides of a choice", "for x in (yes, no))", "for x in (no, yes))"),
    ("call", 'return [*needs, term.replace(f"({fn} ", f"({fn}_defined ", 1)]', "return needs"),
    ("call without bound", "needs = self.call(call)", "needs = []"),
    ("after a call without bound", '"| none => true", f"| some {names} =>", *base.indent(after)',
     '"| none => true", f"| some {names} => true"'),
    ("after a loop", "[*written, *after] if after else []", "[]"),
    ("test of a while loop", '*base.indent(test_d or ["true"], 2)', '*base.indent(["true"], 2)'),
    ("body of a while loop", '*base.indent(each or ["true"], 2),\n                f"  ) fuel',
     '*base.indent(["true"], 2),\n                f"  ) fuel'),
    ("body of an endless loop", '*base.indent(each or ["true"], 2),\n            f"  ) (fun go',
     '*base.indent(["true"], 2),\n            f"  ) (fun go'),
    ("step of an endless loop", 'move = self.block([step], lambda: [f"go {v}"])',
     'move = [*self.f.simple(step), f"go {v}"]'),
    ("program that goes on", 'stop = f"cond (stops', 'stop = f"cond (!stops'),
    ("program that never stops", "if lines and (n := self.doubled(node)) is not None:", "if False:"),
    ("definition of inSize", "Nat.blt n (2^64)", "Nat.ble n (2^64)"),
    ("definition of stops", "(2^64 - 1) / 1024", "2^64 / 1024"),
    ("upper end of int", "decide (whole a < 2^31)", "decide (whole a ≤ 2^31)"),
    ("lower end of int", "decide (-2^31 ≤ whole a)", "decide (-2^31 - 1 ≤ whole a)"),
    ("upper end of int64_t", "decide (whole a < 2^63)", "decide (whole a ≤ 2^63)"),
    ("lower end of int64_t", "decide (-2^63 ≤ whole a)", "decide (-2^64 ≤ whole a)"),
    ("last step", "loopD f d n s && d n (loop f n s)", "loopD f d n s"),
    ("earlier steps", "loopD f d n s && d n (loop f n s)", "d n (loop f n s)"),
    ("state of a step", "loopD f d n s && d n (loop f n s)", "loopD f d n s && d n s"),
    ("later steps of a while loop", "(d s && whileD c t f d n (f s))", "(d s)"),
    ("later steps of an endless loop", "some none => move (searchD body d move n) s",
     "some none => move (fun _ => true) s"),
]  # fmt: skip


def applied(f, args):
    """The predicate for `f` and its arguments: a `d` at the end marks the type `double`."""
    width = 64 if f.endswith("d") else 32
    given = " ".join(f"0x{x:x}#{width}" for x in args)
    return f"as_if_{f.removesuffix('d')}_cr_defined {given}"


def core(path):
    return core64.Core(core64.Header(path), base.parse(str(path)))


def written(code):
    """The functions of a header with this code, after the headers that it uses."""
    used = '#include "limbs.h"\n#include "wide.h"\n'
    return refusals.core(refusals.GUARD.format("F", used + code))


def conditions(body, before=""):
    c = written(
        f"{before}\nstatic const uint64_t ASIF_M64_T[4] = {{1, 2, 3, 4}};\n"
        "static inline uint64_t asif_m64_f(uint64_t x, uint64_t y, int i, int j) "
        f"{{\n{body}\n}}\n"
    )
    a = defined.All(c)
    a.text()  # Also the functions that nothing calls
    return a.lines(c.functions["asif_m64_f"])


def parsed():
    """The functions in `CASES`, after the headers that they include."""
    code = "".join(
        f"static inline uint64_t asif_m64_on_{name}(uint64_t x, uint64_t y, int i, int j) {{\n"
        f"    {body}\n}}\n"
        for name, body, _, _ in CASES
    )
    used = [core(core64.HEADERS / f"{h}.h") for h in ("base", "wide", "limbs")]
    return [*used, written(TABLES + code)]


def evaluated(cores, generator=defined, change=("", ""), *, agree=True):
    """A Lean file that computes the conditions for all arguments in `CASES`."""
    parts = []
    for c in cores:
        a = generator.All(c)
        parts += [c.text(), a.text()]
    checks = []
    for name, _, good, bad in CASES:
        f = cores[-1].functions[f"asif_m64_on_{name}"]
        for args, expected in [(x, "true") for x in good] + [(x, "false") for x in bad]:
            fuel, args = ([str(args[0])], args[1:]) if f.partial else ([], args)
            args = [*args, *[0] * (4 - len(args))]
            words = [
                f"0x{x % 2**w:x}#{w}"
                for x, w in zip(args, (64, 64, 32, 32), strict=True)
            ]
            # A function without any condition has no definition.
            term = (
                " ".join([f"{f.name}_defined", *fuel, *words]) if a.lines(f) else "true"
            )
            checks.append(f"({term} == {expected})")
    if len(CASES) != 74 or len(checks) != 197:
        raise ValueError("review the definedness examples")
    # For a damaged generator demand a *successful* kernel reduction proving
    # a disagreement. An error elsewhere in the file never earns credit.
    verdict = "true" if agree else "false"
    inputs = ",\n    ".join(checks)
    lines = [
        "open AsIf.Math64",
        f"private def checks : List Bool := [\n    {inputs}]",
        f"example : checks.all id = {verdict} := by decide +kernel",
    ]
    body = re.sub(r"^import .*\n", "", "\n".join([*parts, *lines]), flags=re.MULTILINE)
    return f"import AsIf.Math64.C\n{vocabulary(*change)}\n{body}\n"


def vocabulary(old="", new=""):
    """The definitions of `DefinedC.lean`, without its theorems."""
    text = (ROOT / "AsIf/Math64/DefinedC.lean").read_text()
    text = text[: text.index("/-! ## What the definitions say")]
    return (
        text.replace(old, new).replace("import AsIf.Math64.C\n", "")
        + "\nend AsIf.Math64\n"
    )


# `asif_m64_d2u` and `asif_m64_f2u` give `other`, if it is not 0, in place of the bits of a NaN. Its
# lower half is a NaN of 32 bits. An operation changes the bits of a signaling NaN, so a NaN with
# other bits than the arguments have is a computed one.
NANS = """
#include <stdint.h>
#include <stdio.h>
static uint64_t given[3], other;
static int seen, computed;
static uint64_t nan_bits(uint64_t u) {
    seen = 1;
    if (u != given[0] && u != given[1] && u != given[2]) computed = 1;
    return other != 0 ? other : u;
}
static const uint64_t OTHERS[] = {
    0x7ff800007fc00001, 0xfff80000ffc00000, 0x7ff000007f800001, 0xffffffffffffffff};
static uint64_t s;
static uint64_t next(void) {
    s ^= s << 13; s ^= s >> 7; s ^= s << 17;
    return s;
}
/* A number of any kind, and often one near 1 or a special one. */
static uint64_t number(int exponent, int fraction) {
    uint64_t r = next();
    uint64_t top = (1ull << exponent) - 1, one = 1ull << fraction;
    uint64_t f = next() % one;
    uint64_t e[] = {0, top, r >> 40 & top, top / 2 - 32 + (r >> 40) % 64};
    uint64_t some[] = {0, 1, one - 1, one / 2};
    return (r & 1) << (exponent + fraction) | e[r >> 1 & 3] << fraction
         | (r & 8 ? f : some[r >> 4 & 3]);
}
"""
NANS_OF = """
static void test_{name}(void) {{
    int all = 0, own = 0, changed = 0, calls = 0, reads = 0, probes = 0;
    /* Reuse the stream for equal signatures. Unused operands cannot be NaNs. */
    s = 1;
    given[0] = given[1] = given[2] = 0;
    for (int k = 0; k < 100000; k++) {{
        {draw}
        other = 0; seen = 0; computed = 0;
        {type} r = {name}({args});
        calls++;
        reads += seen;
        all += computed;
        own += computed && {numbers};
        if (!seen) continue;
        for (int i = 0; i < 4; i++) {{
            other = OTHERS[i]; seen = 0;
            {type} q = {name}({args});
            probes += seen;
            changed += r == r ? memcmp(&q, &r, sizeof r) != 0 : q == q;
        }}
    }}
    printf("{name} %d %d %d %d %d %d\\n", calls, reads, probes, all, own, changed);
}}
"""


def nans(change=None):
    """For each public function: for how many arguments it sees a computed NaN, how many of these
    have no NaN, and how many results depend on the bits of a NaN."""
    texts = {p.stem: p.read_text() for p in sorted(core64.HEADERS.glob("*.h"))}
    for stem, old, new in [
        ("base", "memcpy(&u, &x, 8); return u;",
         "memcpy(&u, &x, 8); return x != x ? nan_bits(u) : u;"),
        ("base", "memcpy(&u, &x, 4); return u;",
         "memcpy(&u, &x, 4); return x != x ? (uint32_t)nan_bits(u) : u;"),
        *([change] if change else []),
    ]:  # fmt: skip
        if texts[stem].count(old) != 1:
            raise ValueError(f"expected one {old!r} in {stem}.h")
        texts[stem] = texts[stem].replace(old, new)
    code, tests = "", ""
    signature = r"^static inline (\w+) (as_if_\w+_cr)\(([^)]*)\) \{"
    functions = re.findall(signature, "\n".join(texts.values()), re.MULTILINE)
    for result, name, given in functions:
        kinds = [p.split()[0] for p in given.split(",")]
        draw = {
            "double": "double a{0} = asif_m64_u2d(given[{0}] = number(11, 52));",
            "float": "float a{0} = asif_m64_u2f((uint32_t)(given[{0}] = number(8, 23)));",
        }
        code += NANS_OF.format(
            name=name, type=result, args=", ".join(f"a{i}" for i in range(len(kinds))),
            draw=" ".join(draw[t].format(i) for i, t in enumerate(kinds)),
            numbers=" && ".join(f"a{i} == a{i}" for i in range(len(kinds))),
        )  # fmt: skip
        tests += f"test_{name}(); "
    with tempfile.TemporaryDirectory() as tmp:
        for stem, text in texts.items():
            (Path(tmp) / f"{stem}.h").write_text(text)
        includes = "".join(f'#include "{stem}.h"\n' for stem in sorted(texts))
        (Path(tmp) / "nans.c").write_text(
            f"{NANS}{includes}{code}int main(void) {{ {tests}return 0; }}\n")  # fmt: skip
        subprocess.run(
            ["clang", "-std=c11", "-O1", "-ffp-contract=off", "-w", "nans.c", "-lm", "-o", "nans"],
            cwd=tmp, check=True,
        )  # fmt: skip
        run = subprocess.run(
            [f"{tmp}/nans"], capture_output=True, text=True, check=True
        )
    if run.stderr:
        raise ValueError(f"unexpected NaN probe diagnostic: {run.stderr}")
    return nan_rows(run.stdout, functions)


def nan_rows(output, functions):
    rows = [line.split() for line in output.splitlines()]
    expected = [name for _, name, _ in functions]
    if (
        len(set(expected)) != len(expected)
        or len(expected) != 38
        or [row[0] for row in rows if row] != expected
    ):
        raise ValueError("missing, duplicate or out-of-order NaN probes")
    results = {}
    for name, *counts in rows:
        calls, reads, probes, computed, own, changed = map(int, counts)
        if (
            calls != 100000
            or probes != 4 * reads
            or not 0 <= own <= computed <= reads <= calls
            or not 0 <= changed <= probes
        ):
            raise ValueError(f"invalid NaN counts for {name}")
        results[name] = computed, own, changed
    return results


def lean(text):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Planted.lean"
        path.write_text(text)
        return subprocess.run(
            ["lake", "env", "lean", str(path)],
            cwd=ROOT, capture_output=True, text=True, check=False,
        )  # fmt: skip


def module(stem, change=None):
    """The definitions and conditions of a function in one file, from headers with a change."""
    with tempfile.TemporaryDirectory() as tmp:
        for path in core64.HEADERS.glob("*.h"):
            shutil.copy(path, tmp)
        if change:
            path = Path(tmp) / f"{change[0]}.h"
            text = path.read_text()
            if text.count(change[1]) != 1:
                raise ValueError(f"{path.name} does not have one {change[1]!r}")
            path.write_text(text.replace(change[1], change[2]))
        parts, done = [], []

        def add(stem):
            if stem in done:
                return
            done.append(stem)
            c = core(Path(tmp) / f"{stem}.h")
            for used in c.header.uses:
                add(used)
            parts.extend([c.text(), defined.All(c).text()])

        add(stem)
    body = re.sub(r"^import .*\n", "", "\n".join(parts), flags=re.MULTILINE)
    return f"import AsIf.Math64.DefinedC\n{body}\nopen AsIf.Math64\n"


class Conditions(unittest.TestCase):
    def check(self, body, *expected):
        self.assertEqual([x.strip() for x in conditions(body)], list(expected))

    def test_none(self):
        self.check("return (x + y * 3) << 5 | x >> 63 | y / 7;")

    def test_count_of_zeros(self):
        self.check("return (uint64_t)__builtin_clzll(x);", "(x != 0#64)")
        self.check("return (uint64_t)__builtin_ctzll(x + y);", "((x + y) != 0#64)")

    def test_shift(self):
        self.check("return x << y;", "(Nat.blt y.toNat 64)")
        self.check("return x >> i;", "(Nat.blt i.toNat 64)")
        self.check(
            "return (uint64_t)(i << j);",
            "(Nat.blt j.toNat 32) &&",
            "(Nat.blt (i.toNat <<< j.toNat) (2^31))",
        )
        with self.assertRaisesRegex(base.Unsupported, "shift by the width or more"):
            conditions("return x << 64;")
        self.check(
            "return x << (uint32_t)(uint64_t)0x100000040;",
            "(Nat.blt (BitVec.setWidth 32 0x100000040#64).toNat 64)",
        )

    def test_signed(self):
        self.check("return (uint64_t)(i + j);", "(!(BitVec.saddOverflow i j))")
        self.check("return (uint64_t)(i - 1);", "(!(BitVec.ssubOverflow i 1#32))")
        self.check("return (uint64_t)(i * j);", "(!(BitVec.smulOverflow i j))")
        self.check("return (uint64_t)-i;", "(!(BitVec.negOverflow i))")
        self.check("i++; return x;", "(!(BitVec.saddOverflow i 1#32))")
        self.check("i -= j; return x;", "(!(BitVec.ssubOverflow i j))")

    def test_division(self):
        self.check("return x / y;", "(y != 0#64)")
        self.check("return x % y;", "(y != 0#64)")
        with self.assertRaisesRegex(base.Unsupported, "division by zero"):
            conditions("return x / 0;")

    def test_index(self):
        self.check("return ASIF_M64_T[x];", "(Nat.blt x.toNat 4)")
        self.check("return ASIF_M64_T[3];")
        with self.assertRaisesRegex(base.Unsupported, "index outside of the array"):
            conditions("return ASIF_M64_T[4];")

    def test_limbs(self):
        """An array of limbs has the length of its list. The memory of `asif_m64_limbs` is zero."""
        self.check(
            "uint64_t *r = asif_m64_limbs(4); r[x] = 1; uint64_t v = r[2]; asif_m64_free(r); return v;",
            "let r : List W64 := (limbs 4)", "(Nat.blt x.toNat r.length) &&",
            "let r := set r x 1#64", "(Nat.blt 2 r.length)",
        )  # fmt: skip

    def test_memory(self):
        """`lean_core64.py` checks these, and this program asks it to."""
        made = "uint64_t *r = asif_m64_limbs(4); "
        for reason, body in [
            ("limbs used after they are free", made + "asif_m64_free(r); return r[0];"),
            ("limbs used after they are free", made + "asif_m64_free(r); asif_m64_free(r); return 0;"),
            ("return with limbs that are not free", made + "return r[0];"),
            ("limbs that are not always free", made + "if (x == 0) asif_m64_free(r); return 0;"),
            ("free of something else than limbs",
             "uint64_t r[2] = {1, 2}; asif_m64_free(r); return 0;"),
            ("second name of an array",
             made + "uint64_t *q = r; asif_m64_free(r); uint64_t v = q[0]; return v;"),
            ("variable without a value", "uint64_t r[4]; return r[0];"),
        ]:  # fmt: skip
            with self.subTest(body), self.assertRaisesRegex(base.Unsupported, reason):
                conditions(body)

    def test_size(self):
        self.check(
            "asif_m64_size n = (asif_m64_size)x; asif_m64_size m = 2 * n - 1; return m == n ? 1 : 0;",
            "let n : Nat := x.toNat", "(inSize (2 * n)) &&", "(Nat.ble 1 (2 * n))",
        )  # fmt: skip
        with self.assertRaisesRegex(base.Unsupported, "size|call of asif_m64_more"):
            conditions(
                "asif_m64_size n = asif_m64_more((asif_m64_size)x) + 1; return n == 0 ? 1 : 0;"
            )

    def test_conversion(self):
        self.check("return (uint64_t)(int64_t)asif_m64_u2d(x);", "(fitsI64 x)")
        self.check("return (uint64_t)(int)asif_m64_u2d(x);", "(fitsI32 x)")

    def test_paths(self):
        self.check(
            "return y != 0 ? x / y : x << y;",
            "(cond (y != 0#64) ((y != 0#64)) ((Nat.blt y.toNat 64)))",
        )
        self.check("if (y != 0 && x / y > 3) return 1; return 0;",
                   "(cond (y != 0#64) ((y != 0#64)) true)")  # fmt: skip
        self.check("if (y != 0 || x / y > 3) return 1; return 0;",
                   "(cond (y != 0#64) true ((y != 0#64)))")  # fmt: skip
        self.check("if (y == 0) return x; return x / y;",
                   "cond (y == 0#64)", "(true)", "((y != 0#64))")  # fmt: skip

    def test_value_in_between(self):
        self.check("y = y + 1; return x / y;", "let y := (y + 1#64)", "(y != 0#64)")
        self.check(
            "if (y == 0) y = 1; return x / y;",
            "let y :=", "cond (y == 0#64)", "(let y := 1#64", "y)", "(y)", "(y != 0#64)",
        )  # fmt: skip

    def test_loop(self):
        self.check(
            "for (asif_m64_size s = 0; s < 9; s++) x = x / y; return x;",
"loopD (fun k x =>", "let s : Nat := k", "let x := (udiv x y)", "x",
            ") (fun k x =>", "let s : Nat := k", "(y != 0#64)", ") 9 x",
        )  # fmt: skip

    def test_loop_without_bound(self):
        self.check(
            "while (x != y) x = ASIF_M64_T[x]; return x;",
            "whileD (fun x => (x != y)) (fun x =>", "true", ") (fun x =>",
            "let x := (get ASIF_M64_T x)", "x", ") (fun x =>", "(Nat.blt x.toNat 4)", ") fuel x",
        )  # fmt: skip
        self.check(
            "for (asif_m64_size n = 1;; n = asif_m64_more(n)) { if (x / y == 3) return x; }",
            "searchD (fun (n : Nat) =>", "cond ((udiv x y) == 3#64)", "(some (some x))", "<|",
            "some none", ") (fun (n : Nat) =>", "(y != 0#64)", ") (fun go (n : Nat) =>",
            "cond (stops n)", "(true)", "(let n := (2 * n)", "go n)", ") fuel 1",
        )  # fmt: skip

    def test_call(self):
        self.check(
            "asif_m64_scaled n = asif_m64_normalize(x + 1); return n.m;",
            "(asif_m64_normalize_defined (x + 1#64))",
        )

    def test_annex(self):
        """Annex F defines these, so they have no condition."""
        self.check("return (float)asif_m64_u2d(x) == 1.0f;")
        self.check("return asif_m64_u2d(x) / 0.0 > 1.0;")

    def test_bits(self):
        """C does not say which bits a NaN has that an operation made."""
        a = "double a = asif_m64_u2d(x) - asif_m64_u2d(y); "
        helper = "static inline uint64_t asif_m64_g(%s) { %s }\n"
        bits = helper % ("double b", "return asif_m64_d2u(b) >> 63;")
        pair = helper % ("asif_m64_dd s", "return asif_m64_d2u(s.lo) >> 63;")
        moved = helper % (
            "double b",
            "if (b < 1.0) { b = b - b; return asif_m64_d2u(b); } return 0;",
        )
        for good, body, before in [
            (False, a + "return asif_m64_d2u(a) >> 63;", ""),
            (False, "return asif_m64_f2u((float)asif_m64_u2d(x));", ""),
            (False, a + "return asif_m64_g(a);", bits),
            (False, "return asif_m64_g(sqrt(asif_m64_u2d(x)));", bits),
            (True, "return asif_m64_g(asif_m64_u2d(x));", bits),
            (False, "return asif_m64_g(asif_m64_two_sum(asif_m64_u2d(x), 1.0));", pair),
            (True, "return x;", pair),
            (True, "return asif_m64_d2u(1.0);", ""),
            # A comparison that is true has no NaN.
            (True, a + "if (a > 1.0) return asif_m64_d2u(a); return 0;", ""),
            (True, a + "if (x > 1 && a == a) return asif_m64_d2u(a); return 0;", ""),
            (True, a + "return a < 1.0 ? asif_m64_d2u(a) : 0;", ""),
            (False, a + "if (a != 1.0) return asif_m64_d2u(a); return 0;", ""),
            (False, a + "if (a > 1.0) return 0; return asif_m64_d2u(a);", ""),
            (False, a + "if (a > 1.0) return 0; else return asif_m64_d2u(a);", ""),
            (False, a + "if (x > 1 || a > 1.0) return asif_m64_d2u(a); return 0;", ""),
            (False, a + "if (!(a > 1.0)) return asif_m64_d2u(a); return 0;", ""),
            (False, a + "if (a > 1.0) { a = a * 0.0; return asif_m64_d2u(a); } return 0;", ""),
            (False, "return asif_m64_g(1.0);", moved),
        ]:  # fmt: skip
            with self.subTest(before + body):
                if good:
                    conditions(body, before)
                else:
                    with self.assertRaisesRegex(
                        base.Unsupported, "bits of a computed number"
                    ):
                        conditions(body, before)

    def test_reviewed(self):
        """A new place in a function with a reviewed one stops the program. So does a lost one."""
        path = core64.HEADERS / "hypotf.h"
        c = core(path)
        f = c.functions["as_if_hypotf_cr"]
        places, reason = defined.REVIEWED[f.name]
        for wrong in ([], [*places, "a"], ["a"], places * 2):
            with (
                self.subTest(wrong),
                unittest.mock.patch.dict(defined.REVIEWED, {f.name: (wrong, reason)}),
                self.assertRaisesRegex(base.Unsupported, "bits of a computed number"),
            ):
                defined.All(c).lines(f)
        defined.All(c).lines(f)

    def test_callers(self):
        calls = {
            "h": ["g", "g", "as_if_b_cr"],
            "g": ["as_if_a_cr", "i"],
            "i": ["as_if_a_cr"],
        }
        self.assertEqual(defined.callers(calls, "h"), "6: a b")
        # Another call from a known function, and one from a new function
        for f, g in (("g", "as_if_a_cr"), ("i", "as_if_c_cr")):
            more = {**calls, f: [*calls[f], g]}
            self.assertNotEqual(defined.callers(more, "h"), defined.callers(calls, "h"))

    def test_new_header(self):
        """A new function that hands a NaN to a helper, and a header without an import"""
        nan = "asif_m64_guess r = asif_m64_dd_near((asif_m64_dd){x - x, 0.0}, 64);"
        for reason, body in [
            ("CALLERS is not", f"{nan} return asif_m64_u2d(r.c);"),
            ("Math64.lean does not import F\n", "return x - x;"),
        ]:
            with self.subTest(reason), tempfile.TemporaryDirectory() as tmp:
                tree = Path(tmp)
                for path in ("kernels/math64", "tests/oracle", "AsIf/Math64"):
                    shutil.copytree(ROOT / path, tree / path)
                shutil.copy(defined.LIST, tree / "AsIf")
                (tree / "kernels/math64/f.h").write_text(refusals.GUARD.format("F", (
                    '#include "dd_round.h"\n'
                    f"static inline double as_if_f_cr(double x) {{ {body} }}"
                )))  # fmt: skip
                run = subprocess.run(
                    [sys.executable, "-B", str(tree / "tests/oracle/lean_defined64.py"), "--write"],
                    capture_output=True, text=True, check=False,
                )  # fmt: skip
                self.assertEqual(run.returncode, 1)
                self.assertIn(reason, run.stderr)

    def test_imports(self):
        """A generated module that no other module imports is not checked by `make proof`."""
        text = "import AsIf.Math64.Defined.Tan\n-- import AsIf.Math64.Defined.Exp\n"
        self.assertEqual(defined.missing(["Tan", "Exp", "Ta"], text), ["Exp", "Ta"])

    def test_unknown(self):
        for reason, body in [
            ("statement", "do x = x - y; while (x > y); return x;"),
            ("cast", "return (uint64_t)asif_m64_u2d(x);"),
            ("loop with an inclusive end", "for (int s = 0; s <= i; s++) x = x + 1; return x;"),
            ("asif_m64_more inside of a loop",
             ("asif_m64_size n = 1; for (int s = 0; s < i; s++) n = asif_m64_more(n);"
              " return n == 1 ? 1 : 0;")),
            ("operator", "return (uint64_t)(i / j);"),
        ]:  # fmt: skip
            with self.subTest(reason), self.assertRaisesRegex(base.Unsupported, reason):
                conditions(body)


def named_tests(rows):
    """Expose each edit as a separate unittest, including in the CI inventory."""

    def register(cls):
        for title, *args in rows:
            method = "test_" + title.replace(" ", "_")
            if not method.isidentifier() or hasattr(cls, method):
                raise ValueError(f"invalid or duplicate test {method!r}")
            setattr(cls, method, partialmethod(cls.check, *args))
        return cls

    return register


@named_tests(WRONG)
class Evaluated(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cores = parsed()

    def test_results(self):
        run = lean(evaluated(self.cores))
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)

    def check(self, old, new):
        source = Path(defined.__file__).read_text()
        in_program = source.count(old) == 1
        self.assertEqual(source.count(old) + vocabulary().count(old), 1, old)
        wrong = types.ModuleType("wrong")
        wrong.__file__ = defined.__file__
        text = source.replace(old, new) if in_program else source
        # Run only in-tree mutations in memory, retaining the generator's source path.
        exec(compile(text, defined.__file__, "exec"), wrong.__dict__)  # noqa: S102
        file = evaluated(
            self.cores, wrong, ("", "") if in_program else (old, new), agree=False
        )
        run = lean(file)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)


class Nans(unittest.TestCase):
    def test_output(self):
        functions = [("double", f"entry{i}", "") for i in range(38)]
        rows = [f"{name} 100000 2 8 1 0 0\n" for _, name, _ in functions]
        self.assertEqual(len(nan_rows("".join(rows), functions)), 38)
        for bad in (
            rows[:-1],
            [rows[0], *rows],
            rows[::-1],
            ["entry0 100000 2 8 1 2 0\n", *rows[1:]],
            ["entry0 99999 2 8 1 0 0\n", *rows[1:]],
            ["entry0 100000 2 7 1 0 0\n", *rows[1:]],
            [*rows, "\n"],
        ):
            with self.assertRaises(ValueError):
                nan_rows("".join(bad), functions)

    def test_headers(self):
        found = nans()
        named = {n for p in core64.HEADERS.glob("*.h")
                 for n in re.findall(r"\bas_if_\w+_cr\b", p.read_text())}  # fmt: skip
        self.assertEqual({*found}, named)
        self.assertEqual({f for f, (_, _, changed) in found.items() if changed}, set())
        # The reasons in `REVIEWED` say why these may see one.
        self.assertEqual(
            {f for f, (_, own, _) in found.items() if own}, {"as_if_fmaf_cr"}
        )
        self.assertEqual(
            {f for f, (every, _, _) in found.items() if every},
            {"as_if_fmaf_cr", "as_if_hypotf_cr"},
        )

    def test_planted(self):
        """`CALLERS` does not see that `asin` hands over a NaN after the loss of a test."""
        path = core64.HEADERS / "asin.h"
        old = path.read_text()
        new = old
        for a, b in [
            ("        return (x - x) / (x - x);\n", ""),
            ("return asif_m64_u2d(sign | r.c);\n    uint64_t c",
             "return r.c > 0x7ff8000000000000 ? 0.0 : asif_m64_u2d(sign | r.c);\n    uint64_t c"),
        ]:  # fmt: skip
            self.assertEqual(new.count(a), 1, a)
            new = new.replace(a, b)
        every, _, changed = nans(("asin", old, new))["as_if_asin_cr"]
        self.assertGreater(every, 0)
        self.assertGreater(changed, 0)


@named_tests(PLANTED)
class Planted(unittest.TestCase):
    def test_headers(self):
        for f in FUNCTIONS:
            text = module(f.removesuffix("d")) + "".join(
                f"example : {applied(g, args)} = true := by decide +kernel\n"
                for _, _, g, _, _, args in PLANTED
                if g == f
            )
            with self.subTest(f):
                run = lean(text)
                self.assertEqual(run.returncode, 0, run.stdout + run.stderr)

    def check(self, header, f, old, new, args):
        term, *given = applied(f, args).split(" ")
        names = " ".join("xyz"[: len(args)])
        text = module(f.removesuffix("d"), (header, old, new)) + (
            f"example : ¬ ∀ {names}, {term} {names} = true :=\n"
            f"  fun h => absurd (h {' '.join(given)}) (by decide +kernel)\n"
        )
        run = lean(text)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)


if __name__ == "__main__":
    unittest.main()
