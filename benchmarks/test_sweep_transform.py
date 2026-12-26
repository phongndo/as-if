"""Portable faults for the scalar predicates checked before default<O3>."""

import sys
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
with patch.object(sys, "path", [str(ROOT), *sys.path]):
    from tests.llvm import sweep_transform as sweep


def module(family, *definitions, before=False):
    source = f"tests/llvm/{family}_native.c"
    parent = source if before else f"build/{family}_native.before.ll"
    return f"""; ModuleID = '{parent}'
source_filename = "{source}"
""" + "".join(definitions)


def function(name, body, width="float"):
    return f"define i32 @{name}({width} noundef %0) {{\n{body}\n}}\n"


BEFORE = """  %2 = tail call float @erff(float noundef %0)
  %3 = fcmp olt float %2, 5.000000e-01
  %4 = zext i1 %3 to i32
  ret i32 %4"""
AFTER = """  %lo = fcmp olt float %0, 4.000000e-01
  %2 = zext i1 %lo to i32
  ret i32 %2"""


class SweepTransform(unittest.TestCase):
    def test_fixtures(self):
        # No build directory required. Name the one input Clang folds and
        # keep the binary64 side check out of the binary32 denominator.
        names = {}
        for path in (ROOT / "tests/llvm").glob("*_native.c"):
            source = path.read_text()
            if '#include "sweep_domain.h"' in source:
                names[path.stem.removesuffix("_native")] = sweep.predicates(source)
        self.assertEqual(len(names), 31)
        self.assertEqual(sum(map(len, names.values())), 337)
        self.assertEqual(
            [
                (n, f, op)
                for n, fs in names.items()
                for f, (w, op) in fs.items()
                if w == "double"
            ],
            [("rsqrt", "opt_rsqrt_f64_lt", "llvm.sqrt.f64")],
        )
        family, control = sweep.CONSTANT
        self.assertEqual(names[family][control], ("float", "llvm.exp10.f32"))

    def test_elimination(self):
        source = """#ifdef BUILD_KERNELS
int a(float x) { return erff(x) < 0.5f; }
int b(float x) { return tanhf(x) < 0.5f; }
#else
#endif"""
        a = function("a", BEFORE)
        b = function("b", BEFORE.replace("erff", "llvm.tanh.f32"))
        first = function("a", AFTER)
        second = function("b", AFTER)
        before = module("tanherf", a, b, before=True)
        after = module("tanherf", first, second)

        def verify(old, new):
            return sweep.verify("tanherf", source, old, new)

        self.assertEqual(verify(before, after), (2, 0, 0))
        with self.assertRaisesRegex(ValueError, "uneliminated"):
            verify(before, module("tanherf", a, b))
        for old, new in (
            (before, before),
            (before, after.replace("before.ll", "opt.bc")),
            (before, module("tanherf", first, b)),
            (before, module("tanherf", first)),
            (before, module("tanherf", first, first, second)),
            (before, after.replace("tanherf", "atan")),
            (before, after.replace("float noundef", "double noundef")),
            (before, after.replace("ret i32 %2", "ret i32 0")),
            (before.replace("erff", "atanf"), after),
            (before.replace("olt float %2", "olt float %0"), after),
            (before, module("tanherf", a.replace("erff", "mystery"), second)),
        ):
            with self.assertRaises(ValueError):
                verify(old, new)

    def test_constants(self):
        # A real replacement may itself be constant. Only the already
        # constant input is excluded from the transformation count.
        source = """#ifdef BUILD_KERNELS
int k_exp10_lt_0(float x) { return __builtin_exp10f(x) < 0; }
int impossible(float x) { return erff(x) < -2; }
#else
#endif"""
        zero = function("k_exp10_lt_0", "  ret i32 0")
        call = function("impossible", BEFORE.replace("5.000000e-01", "-2.000000e+00"))
        before = module("exp10log10", zero, call, before=True)
        folded = function("impossible", "  %2 = zext i1 false to i32\n  ret i32 %2")
        after = module("exp10log10", zero, folded)
        self.assertEqual(sweep.verify("exp10log10", source, before, after), (1, 1, 0))
        with self.assertRaisesRegex(ValueError, "constant control"):
            sweep.verify(
                "exp10log10", source, before, after.replace("ret i32 0", "ret i32 1")
            )
