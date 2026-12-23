"""Whether `lean_defined64.py` writes the condition of each operation that it knows, stops at the
others, and whether Lean refutes the theorems after an undefined operation is planted.

  python3 -B tests/oracle/test_lean_defined64.py
"""

import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tests.oracle import lean_core as base
from tests.oracle import lean_core64 as core64
from tests.oracle import lean_defined64 as defined

# The header, the change, the function and an argument that reaches the undefined operation.
PLANTED = [
    ("cbrt", "cbrt", "u - 1 >= 0x7fefffffffffffff", "u > 0x7fefffffffffffff", 0),
    ("cbrt", "cbrt", "n.e % 3", "n.e % 4", 0x000FFFFFFFFFFFFF),
    ("wide", "cbrt", "__builtin_clzll(u) - 11", "__builtin_clzll(u) + 1", 1),
    ("rsqrt", "rsqrt", "u - 1 >= 0x7fefffffffffffff", "u > 0x7fefffffffffffff", 0),
    ("rsqrt", "rsqrt", "n.e % 2;", "n.e;", 0x3FF0000000000000),
]


def core(path):
    return core64.Core(core64.Header(path), base.parse(str(path)))


def conditions(body, before=""):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "f.h"
        path.write_text(
            f'#include "{ROOT}/kernels/math64/wide.h"\n{before}\n'
            "static const uint64_t ASIF_M64_T[4] = {1, 2, 3, 4};\n"
            "static inline uint64_t asif_m64_f(uint64_t x, uint64_t y, int i, int j) "
            f"{{\n{body}\n}}\n"
        )
        c = core(path)
        return defined.All(c).lines(c.functions["asif_m64_f"])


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
        parts = []
        for header in ("base", "wide", stem):
            c = core(Path(tmp) / f"{header}.h")
            parts += [c.text(), defined.All(c).text()]
    body = re.sub(r"^import .*\n", "", "\n".join(parts), flags=re.MULTILINE)
    return f"import AsIf.Math64.C\n{body}\nopen AsIf.Math64\n"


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
        self.check("return ASIF_M64_T[x];", "(Nat.blt x.toNat ASIF_M64_T.length)")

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
            "((List.range 9).all fun k =>", "let x := loop (fun k x =>", "let s : Nat := k",
            "let x := (udiv x y)", "x", ") k x", "let s : Nat := k", "(y != 0#64))",
        )  # fmt: skip

    def test_call(self):
        self.check(
            "asif_m64_scaled n = asif_m64_normalize(x + 1); return n.m;",
            "(asif_m64_normalize_defined (x + 1#64))",
        )

    def test_unknown(self):
        for reason, body in [
            ("cast FloatingToIntegral", "return (uint64_t)(int64_t)asif_m64_u2d(x);"),
            ("cast FloatingCast", "return asif_m64_f2u((float)asif_m64_u2d(x));"),
            ("statement", "while (x > y) x = x - y; return x;"),
        ]:
            with self.subTest(reason), self.assertRaisesRegex(base.Unsupported, reason):
                conditions(body)


class Planted(unittest.TestCase):
    def test_headers(self):
        for stem in ("cbrt", "rsqrt"):
            f = f"as_if_{stem}_cr_defined"
            text = module(stem) + "".join(
                f"example : {f} 0x{x:x}#64 = true := by decide +kernel\n"
                for _, s, _, _, x in PLANTED
                if s == stem
            )
            run = lean(text)
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)

    def test_planted(self):
        for header, stem, old, new, x in PLANTED:
            f = f"as_if_{stem}_cr_defined"
            text = module(stem, (header, old, new)) + (
                f"example : ¬ ∀ x, {f} x = true :=\n"
                f"  fun h => absurd (h 0x{x:x}#64) (by decide +kernel)\n"
            )
            with self.subTest(f"{header}.h: {new}"):
                run = lean(text)
                self.assertEqual(run.returncode, 0, run.stdout + run.stderr)


if __name__ == "__main__":
    unittest.main()
