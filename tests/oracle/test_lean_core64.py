"""What the translators of kernels/math64 and of the binary32 math core refuse. Each piece of C here
has a meaning that the Lean term would not have, and a change to it that the translator accepts.

  python3 -B tests/oracle/test_lean_core64.py
"""

import shutil
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tests.oracle import lean_core as base
from tests.oracle import lean_core64 as core64

GUARD = "#ifndef ASIF_MATH64_{0}_H\n#define ASIF_MATH64_{0}_H\n{1}\n#endif\n"
LIMBS = '#include "limbs.h"\n'
CASTS = tuple(base.SAME.values())


def core(text, others=(), changed=None):
    """The functions of a header f.h with this text, beside the real ones that it can include."""
    with tempfile.TemporaryDirectory() as tmp:
        for stem in ("base", "limbs", "wide"):
            shutil.copy(core64.HEADERS / f"{stem}.h", tmp)
        for name, code in {**dict(others), "f": text}.items():
            (Path(tmp) / f"{name}.h").write_text(code)
        if changed:
            path = Path(tmp) / f"{changed[0]}.h"
            if path.read_text().count(changed[1]) != 1:
                raise ValueError(f"{path.name} does not have one {changed[1]!r}")
            path.write_text(path.read_text().replace(*changed[1:]))
        path = Path(tmp) / "f.h"
        return core64.Core(core64.Header(path), base.parse(str(path)))


def header(text, **options):
    """The Lean text for the header f.h."""
    return core(text, **options).text()


def translate(body, before="", **options):
    """The Lean text for the function `f` with this body, for a variable `x` and limbs `r`."""
    return header(GUARD.format("F", (
        f"{LIMBS}{before}\n"
        "static inline uint64_t asif_m64_f(uint64_t *r, uint64_t x, asif_m64_size n) {\n"
        f"{body}\n}}"
    )), **options)  # fmt: skip


def binary32(body, before="", casts=CASTS):
    """The Lean text of `lean_core.py` for a function of `float x` and `uint32_t u`."""
    code = (
        "#ifndef AS_IF_MATH_CORE_CR_H\n#define AS_IF_MATH_CORE_CR_H\n#include <math.h>\n"
        "#include <stdint.h>\n#include <string.h>\n#pragma STDC FP_CONTRACT OFF\n"
        + "\n".join(casts)
        + "\n"
        "typedef struct { float hi, lo; } AsIfDF;\n"
        "static inline float asif_mc_g(float x, float *y) { *y = x; return x + 1.0f; }\n"
        f"{before}\nstatic inline float asif_mc_f(float x, uint32_t u) {{\n{body}\n}}\n#endif\n"
    )
    with tempfile.TemporaryDirectory() as tmp:
        path = (Path(tmp) / "f.h").resolve()
        path.write_text(code)
        return base.Core(base.parse(str(path)), path).text()


T = "static const uint64_t ASIF_M64_T[4] = {1, 2, 3, 4};\n"
HELPER = "static inline uint64_t asif_m64_g(%s) { %s }\n"
STRUCT = "typedef struct asif_m64_s { %s } asif_m64_s;\n"
READ = "uint64_t *u = asif_m64_limbs(1); uint64_t v = %s; asif_m64_free(u); return v;"
ENDLESS = HELPER % ("uint64_t x", "for (uint64_t m = %s) { if (m > 9) return m; }")

# What it is, the reason, what is before the function and its body: first refused, then accepted.
PATTERNS = [
    # Conditions. For x = 2^32 the narrower number is 0.
    ("condition", "narrower condition", ("", "if ((uint32_t)x) return 1; return 0;"),
     ("", "if ((unsigned __int128)x) return 1; return 0;")),
    ("negated condition", "narrower condition", ("", "return (uint64_t)!(uint32_t)x;"),
     ("", "return (uint64_t)!x;")),
    ("condition of a choice", "narrower condition", ("", "return (uint32_t)x ? 1 : 2;"),
     ("", "return (uint32_t)x != 0 ? 1 : 2;")),
    ("half of a condition", "narrower condition",
     ("", "if (x > 1 && (int)(x << 32)) return 1; return 0;"),
     ("", "if (x > 1 && (int)(x << 32) != 0) return 1; return 0;")),
    ("condition of a loop", "narrower condition", ("", "while ((uint32_t)x) x = x - 1; return x;"),
     ("", "while (x) x = x - 1; return x;")),
    ("expected condition of 128 bits", "__builtin_expect of more than 32 bits",
     ("", "if (__builtin_expect((unsigned __int128)x << 64, 1)) return 1; return 0;"),
     ("", "if (__builtin_expect((unsigned __int128)x << 64 != 0, 1)) return 1; return 0;")),
    ("effect in an expectation", "__builtin_expect without a literal",
     ("", "uint64_t z = 0; if (__builtin_expect(x > 1, z++)) x = 0; return z;"),
     ("", "uint64_t z = 0; if (__builtin_expect(x > 1, 0)) x = 0; return z;")),
    ("division in an expectation", "__builtin_expect without a literal",
     ("", "return (uint64_t)__builtin_expect(x > 1, (int64_t)(8 / x));"),
     ("", "return (uint64_t)__builtin_expect(x > 1, 1);")),
    ("expected number", "__builtin_expect of more than 32 bits",
     ("", "if (__builtin_expect(x, 1)) return 1; return 0;"),
     ("", "uint32_t u = (uint32_t)(x >> 32); if (__builtin_expect(u, 1)) return 1; return 0;")),
    ("expected signed number", "__builtin_expect of more than 32 bits",
     ("", "if (__builtin_expect((int64_t)x, 1)) return 1; return 0;"),
     ("", "int i = (int)x; if (__builtin_expect(i, 1)) return 1; return 0;")),
    # Pointers. The write through `restrict r` or `const r` would be lost.
    ("restrict", "pointer type",
     (HELPER % ("uint64_t *restrict r", "uint64_t v = r[0]; r[0] = 1; return v;"), "return x;"),
     (HELPER % ("uint64_t *r", "uint64_t v = r[0]; r[0] = 1; return v;"), "return x;")),
    ("constant pointer", "pointer type",
     (HELPER % ("uint64_t *const r", "uint64_t v = r[0]; r[0] = 1; return v;"), "return x;"),
     (HELPER % ("const uint64_t *r", "uint64_t v = r[0]; return v;"), "return x;")),
    ("array of double as a parameter", "pointer to something else than limbs",
     (HELPER % ("const double *r", "return asif_m64_d2u(r[0]);"), "return x;"),
     (HELPER % ("const uint64_t *r", "return r[0];"), "return x;")),
    ("row of double as a variable", "pointer to something else than limbs",
     ("static const double ASIF_M64_D[1][1] = {{1.0}};\n",
      "const double *d = ASIF_M64_D[0]; return asif_m64_d2u(d[0]);"),
     ("static const double ASIF_M64_D[1][1] = {{1.0}};\n",
      "return asif_m64_d2u(ASIF_M64_D[0][0]);")),
    ("cast without const", "cast of a pointer",
     (HELPER % ("const uint64_t *r", "((uint64_t *)r)[0] = 1; return 0;"), "return x;"),
     (HELPER % ("uint64_t *r", "r[0] = 1; return 0;"), "return x;")),
    ("conversion without const", "cast of a pointer",
     (HELPER % ("const uint64_t *r", "uint64_t v = asif_m64_mul_limb(r, 1, 3); return v;"),
      "return x;"),
     (HELPER % ("uint64_t *r", "uint64_t v = asif_m64_mul_limb(r, 1, 3); return v;"), "return x;")),
    ("table that a call writes", "cast of a pointer",
     (T, "uint64_t c = asif_m64_mul_limb(ASIF_M64_T, 2, x); return c;"),
     (T, "uint64_t c = asif_m64_mul_limb(r, 2, x); return c;")),
    ("row of a table that is written", "cast of a pointer",
     (T, "uint64_t *q = ASIF_M64_T; q[0] = x; return q[0];"),
     (T, "const uint64_t *q = ASIF_M64_T; return q[0];")),
    ("limbs of another type", "cast of a pointer",
     ("static const double ASIF_M64_D[1] = {1.0};\n",
      "const uint64_t *q = (const uint64_t *)ASIF_M64_D; return q[0];"),
     ("static const double ASIF_M64_D[1] = {1.0};\n", "return asif_m64_d2u(ASIF_M64_D[0]);")),
    ("equal pointers", "operator on pointers", ("", READ % "(uint64_t)(r == u)"),
     ("", READ % "(uint64_t)(r[0] == u[0])")),
    ("order of pointers", "operator on pointers", ("", READ % "r < u ? 1 : 2"),
     ("", READ % "r[0] < u[0] ? 1 : 2")),
    ("sum of a pointer", "operator on pointers", ("", "return (r + 1)[0];"), ("", "return r[1];")),
    ("star", "pointer to a variable|expression|operator", ("", "return *r;"), ("", "return r[0];")),
    ("index before its array", "index before its array",
     ("", "return 0[r];"), ("", "return r[0];")),
    ("pointer as a result", "pointer as a result",
     (("static inline const uint64_t *asif_m64_g(uint64_t x)"
       " { uint64_t v[2] = {x, x}; return v; }\n"), "return asif_m64_g(x)[0];"),
     (HELPER % ("uint64_t x", "uint64_t v[2] = {x, x}; return v[0];"), "return asif_m64_g(x);")),
    # Structures
    ("pointer in a structure", "field of a structure",
     (STRUCT % "const uint64_t *p;",
      "uint64_t v[1] = {1}; asif_m64_s s = {v}; v[0] = x; return s.p[0];"),
     (STRUCT % "uint64_t p;", "uint64_t v[1] = {1}; asif_m64_s s = {v[0]}; v[0] = x; return s.p;")),
    ("array in a structure", "field of a structure",
     (STRUCT % "uint64_t p[2];", "asif_m64_s s = {{x, x}}; return s.p[0];"),
     (STRUCT % "uint64_t p, q;", "asif_m64_s s = {x, x}; return s.p;")),
    ("size in a structure", "field of a structure", (STRUCT % "asif_m64_size p;", "return x;"),
     (STRUCT % "uint64_t p;", "return x;")),
    ("bit field", "field of a structure",
     (STRUCT % "uint64_t a : 4, b : 60;", "asif_m64_s s = {x, x}; return s.a;"),
     (STRUCT % "uint64_t a, b;", "asif_m64_s s = {x, x}; return s.a;")),
    ("union", "structure|type|declaration",
     ("typedef union asif_m64_s { uint64_t a; double b; } asif_m64_s;\n",
      "asif_m64_s s = {x}; return s.a;"),
     (STRUCT % "uint64_t a;", "asif_m64_s s = {x}; return s.a;")),
    # Loops. The Lean loop computes the counter from the start and the number of the step.
    ("start that moves", "loop with a moving start",
     ("", "int a = 0; for (int i = a; i < 4; i++) { a = a + 1; x = x + (uint64_t)i; } return x;"),
     ("", "int a = 0; for (int i = 0; i < 4; i++) { a = a + 1; x = x + (uint64_t)i; } return x;")),
    ("start of a size that moves", "loop with a moving start",
     ("", ("asif_m64_size a = 0;"
           " for (asif_m64_size i = a; i < 4; i++) { a = a + 1; x = x + r[i]; } return x;")),
     ("", ("asif_m64_size a = 0;"
           " for (asif_m64_size i = 0; i < 4; i++) { a = a + 1; x = x + r[i]; } return x;"))),
    ("two variables", "loop with several variables",
     ("", "for (int i = 0, e = 5; i < 5; i++) x = x + (uint64_t)e; return x;"),
     ("", "int e = 5; for (int i = 0; i < 5; i++) x = x + (uint64_t)e; return x;")),
    ("two sizes", "loop with several variables",
     ("", "for (asif_m64_size i = 0, e = 5; i < 5; i++) x = x + r[e]; return x;"),
     ("", "asif_m64_size e = 5; for (asif_m64_size i = 0; i < 5; i++) x = x + r[e]; return x;")),
    ("two variables of an endless loop", "loop with several variables",
     (ENDLESS % "0, d = x / x;; m = m + 1", "return x;"),
     (ENDLESS % "0;; m = m + 1", "return x;")),
    ("other step of an endless loop", "endless loop that does not move its variable",
     (ENDLESS % "0;; x = x + 1", "return x;"), (ENDLESS % "x;; m = m + 1", "return x;")),
    ("endless loop without a step", "endless loop that does not move its variable",
     (ENDLESS % "0;;", "return x;"), (ENDLESS % "0;; m = m + 1", "return x;")),
    ("step with a comma", "loop|operator|expression",
     ("", "for (int i = 0; i < 4; i++, x++) r[i] = x; return x;"),
     ("", "for (int i = 0; i < 4; i++) { r[i] = x; x++; } return x;")),
    # The number of steps stands before the counter, where `i` is that of the closed block.
    ("end that reads its counter", "name of another variable",
     ("", ("{ int i = 10; x = x + (uint64_t)i; }"
           " for (int i = 0; i < 10 - i; i++) x = x + 1; return x;")),
     ("", ("{ int i = 10; x = x + (uint64_t)i; }"
           " for (int j = 0; j < 10; j++) x = x + 1; return x;"))),
    ("end of a size that reads its counter", "name of another variable",
     ("", ("{ asif_m64_size i = 128; x = x + r[i]; }"
           " for (asif_m64_size i = 0; i < 128 - i; i++) x = x + 1; return x;")),
     ("", ("{ asif_m64_size i = 128; x = x + r[i]; }"
           " for (asif_m64_size j = 0; j < 128; j++) x = x + 1; return x;"))),
    ("end that reads the counter before", "name of another variable",
     ("", ("for (int i = 0; i < 4; i++) x = x + 1;"
           " for (int i = 0; i < 4 - i; i++) x = x + 1; return x;")),
     ("", ("for (int i = 0; i < 4; i++) x = x + 1;"
           " for (int i = 0; i < 4; i++) x = x + 1; return x;"))),
    # C leaves open whether the call or the index of the target comes first.
    ("index beside a call that writes", "a call that writes beside the place of its result",
     ("", ("uint64_t v[2] = {1, 0}; uint64_t w[2] = {5, 6};"
           " w[(1ull << v[0]) & 1] = asif_m64_mul_limb(v, 2, x); return w[0] + 10 * w[1];")),
     ("", ("uint64_t v[2] = {1, 0}; uint64_t w[2] = {5, 6}; uint64_t c = asif_m64_mul_limb(v, 2, x);"
           " w[(1ull << v[0]) & 1] = c; return w[0] + 10 * w[1];"))),
    ("field beside a call that writes", "a call that writes beside the place of its result",
     (STRUCT % "uint64_t a;", ("uint64_t v[1] = {x}; asif_m64_s s = {x};"
           " s.a = asif_m64_mul_limb(v, 1, 3); return s.a;")),
     (STRUCT % "uint64_t a;", ("uint64_t v[1] = {x}; asif_m64_s s = {x};"
           " uint64_t c = asif_m64_mul_limb(v, 1, 3); s.a = c; return s.a;"))),
    ("sum with a call that writes", "a call that writes inside an expression",
     ("", "uint64_t v[1] = {x}; x += asif_m64_mul_limb(v, 1, 3); return x;"),
     ("", "uint64_t v[1] = {x}; uint64_t c = asif_m64_mul_limb(v, 1, 3); x += c; return x;")),
    ("element and a call that writes", "a call that writes inside an expression",
     ("", "uint64_t v[1] = {x}; r[v[0]] += asif_m64_mul_limb(v, 1, 3); return x;"),
     ("", "uint64_t v[1] = {x}; uint64_t c = asif_m64_mul_limb(v, 1, 3); r[v[0]] += c; return x;")),
    # Names
    ("counter with the name of a closed block", "second i",
     ("", "{ int i = 3; x = x + (uint64_t)i; } for (int i = 0; i < 4; i++) x = x + 1; return x;"),
     ("", "{ int j = 3; x = x + (uint64_t)j; } for (int i = 0; i < 4; i++) x = x + 1; return x;")),
    ("name of a closed block", "second t",
     ("", "{ uint64_t t = 1; x = x + t; } uint64_t t = 2; return x + t;"),
     ("", "{ uint64_t t = 1; x = x + t; } uint64_t s = 2; return x + s;")),
    ("name of a table", "variable with a name of the Lean text",
     (T, "{ uint64_t ASIF_M64_T[1] = {9}; x = x + ASIF_M64_T[0]; } return x + ASIF_M64_T[0];"),
     (T, "{ uint64_t t[1] = {9}; x = x + t[0]; } return x + ASIF_M64_T[0];")),
    ("value from itself", "variable in its own initializer",
     ("", "uint64_t t = t + 1; return t;"), ("", "uint64_t t = x + 1; return t;")),
    # Tables and other data
    ("cast in a table", "table entry",
     ("static const uint64_t ASIF_M64_T[1] = {(uint32_t)-1};\n", "return ASIF_M64_T[0];"),
     ("static const uint64_t ASIF_M64_T[1] = {0xffffffff};\n", "return ASIF_M64_T[0];")),
    ("narrower literal in a table", "table entry",
     ("static const uint64_t ASIF_M64_T[1] = {(uint32_t)0x100000001};\n", "return ASIF_M64_T[0];"),
     ("static const uint64_t ASIF_M64_T[1] = {0x100000001};\n", "return ASIF_M64_T[0];")),
    ("minus in a table", "table entry",
     ("static const uint64_t ASIF_M64_T[1] = {-1u};\n", "return ASIF_M64_T[0];"),
     ("static const double ASIF_M64_T[1] = {-1.0};\n", "return asif_m64_d2u(ASIF_M64_T[0]);")),
    ("data that changes", "table that can change",
     ("static uint64_t ASIF_M64_T = 0;\n"
      + HELPER % ("uint64_t x", "ASIF_M64_T = ASIF_M64_T + x; return ASIF_M64_T;"),
      "return asif_m64_g(x);"),
     ("static const uint64_t ASIF_M64_T = 0;\n"
      + HELPER % ("uint64_t x", "return ASIF_M64_T + x;"), "return asif_m64_g(x);")),
    ("volatile data", "table that can change",
     ("static const volatile uint64_t ASIF_M64_T = 0;\n", "return ASIF_M64_T;"),
     ("static const uint64_t ASIF_M64_T = 0;\n", "return ASIF_M64_T;")),
    ("data with another name", "declaration",
     ("static uint64_t asif_count = 0;\n", "asif_count = x; return asif_count;"),
     ("static const uint64_t ASIF_M64_COUNT = 0;\n", "return ASIF_M64_COUNT;")),
    # Functions and types
    ("function with the name of a Lean function", "declaration",
     ("static inline int clzll(uint64_t v) { return v == 0 ? 64 : __builtin_clzll(v); }\n",
      "return (uint64_t)clzll(x);"),
     ("static inline int asif_m64_clz(uint64_t v) { return v == 0 ? 64 : __builtin_clzll(v); }\n",
      "return (uint64_t)asif_m64_clz(x);")),
    ("function without a body", "function without a body",
     ("static inline uint64_t asif_m64_g(uint64_t x);\n"
      + HELPER % ("uint64_t x", "return x;"), "return x;"),
     (HELPER % ("uint64_t x", "return x;"), "return x;")),
    ("enumeration", "declaration", ("enum { ASIF_M64_E = 3 };\n", "return x + ASIF_M64_E;"),
     ("#define ASIF_M64_E 3\n", "return x + ASIF_M64_E;")),
    ("other name for a type", "type",
     ("typedef asif_m64_size asif_m64_len;\n", "return x;"), ("", "return x;")),
    ("recursion", "call of asif_m64_g",
     (HELPER % ("uint64_t x", "if (x == 0) return 0; return asif_m64_g(x - 1);"), "return x;"),
     (HELPER % ("uint64_t x", "if (x == 0) return 0; return x - 1;"), "return x;")),
    ("end without a result", "end of a function without a result",
     ("", "if (x > 3) return 1;"), ("", "if (x > 3) return 1; return 0;")),
    ("size from 128 bits", "a size of another width",
     ("", "n = (asif_m64_size)((unsigned __int128)x << 64); return n > 1 ? 1 : 0;"),
     ("", "n = (asif_m64_size)(x << 6); return n > 1 ? 1 : 0;")),
    # Words that are not C, or that depend on the compiler, its options or the system
    ("suffix L", "a long, which has 32 bits on some systems: 1L",
     ("", "return (uint64_t)(1L << 40);"), ("", "return (uint64_t)(1LL << 40);")),
    ("suffix UL", "a long, which has 32 bits on some systems: 0x1uL",
     ("", "return x + (0x1uL << 40);"), ("", "return x + (0x1uLL << 40);")),
    ("type long", "a long, which has 32 bits on some systems: long",
     ("", "return (uint64_t)((long)1 << 40);"), ("", "return (uint64_t)((int64_t)1 << 40);")),
    ("macro of the compiler", "word that is not in the syntax tree: __GNUC__",
     ("", "return __GNUC__ > 4 ? 1 : 0;"), ("", "return 5 > 4 ? 1 : 0;")),
    ("place in the file", "word that is not in the syntax tree: __LINE__",
     ("", "return x + __LINE__;"), ("", "return x + 7;")),
    ("macro of the system", "word that is not in the syntax tree: DBL_MANT_DIG",
     ("", "return x + DBL_MANT_DIG;"), ("", "return x + 53;")),
    ("pragma in the code", "text or character|word that is not in the syntax tree",
     ('_Pragma("STDC FP_CONTRACT ON")\n', "return x;"), ("", "return x;")),
]  # fmt: skip

DOUBLES = (
    "static inline uint64_t asif_m64_f(uint64_t x) {\n"
    "    double a = asif_m64_u2d(x);\n    return asif_m64_d2u(a * a + a);\n}"
)
BASE = '#include "base.h"\n'
OTHERS = {"other": GUARD.format("OTHER", BASE + "#define ASIF_M64_K 3\n")}
# Whole headers that are refused. The first one is accepted.
HEADERS = [
    ("accepted", None, GUARD.format("F", BASE + "#define ASIF_M64_K 3\n" + DOUBLES)),
    ("contraction", "preprocessor: #pragma STDC FP_CONTRACT ON",
     GUARD.format("F", BASE + "#pragma STDC FP_CONTRACT ON\n" + DOUBLES)),
    ("other rounding", "preprocessor: #pragma STDC FENV_ROUND",
     GUARD.format("F", BASE + "#pragma STDC FENV_ROUND FE_UPWARD\n" + DOUBLES)),
    ("guard that is no guard", "header without the guard",
     f"#pragma once\n{BASE}#ifdef __FMA__\n{DOUBLES}\n#endif\n"),
    ("guard of another header", "header without the guard", GUARD.format("G", BASE + DOUBLES)),
    ("code after the guard", "header without the guard",
     GUARD.format("F", BASE) + DOUBLES + "\n"),
    ("conditional", "preprocessor: #ifdef __FMA__",
     GUARD.format("F", BASE + "#ifdef __FMA__\n#endif\n" + DOUBLES)),
    ("other word for an operation", "preprocessor: #define double float",
     GUARD.format("F", BASE + "#define double float\n" + DOUBLES)),
    ("macro with arguments", "preprocessor: #define fma",
     GUARD.format("F", "#define fma(a, b, c) ((a) * (b) + (c))\n" + BASE + DOUBLES)),
    ("expression with a name", "preprocessor: #define ASIF_M64_K",
     GUARD.format("F", BASE + "#define ASIF_M64_K 1 + 2\n" + DOUBLES)),
    ("number before an include", "an include after other code",
     GUARD.format("F", "#define ASIF_M64_K 3\n" + BASE + DOUBLES)),
    ("number with two values", "a number or a header twice",
     GUARD.format("F", '#include "other.h"\n#define ASIF_M64_K 4\n' + DOUBLES)),
    ("number without its name", "preprocessor: #undef",
     GUARD.format("F", '#include "other.h"\n#undef ASIF_M64_K\n' + DOUBLES)),
    ("header of another directory", "preprocessor: #include \"cfg/fma.h\"",
     GUARD.format("F", BASE + '#include "cfg/fma.h"\n' + DOUBLES)),
    ("header of the system", "no header math.h here",
     GUARD.format("F", BASE + '#include "math.h"\n' + DOUBLES)),
    ("functions for every type", "preprocessor: #include <tgmath.h>",
     GUARD.format("F", BASE + "#include <tgmath.h>\n" + DOUBLES)),
    ("line that goes on", "spelling of the text",
     GUARD.format("F", BASE + "// \\\n#pragma STDC FP_CONTRACT ON\n" + DOUBLES)),
    ("other spelling of #", "spelling of the text",
     GUARD.format("F", BASE + "%:pragma STDC FP_CONTRACT ON\n" + DOUBLES)),
    ("attribute with a text", "text or character in the code",
     GUARD.format("F", BASE + '__attribute__((optimize("fast-math"))) ' + DOUBLES)),
    ("other attribute", "word that is not in the syntax tree: __attribute__",
     GUARD.format("F", BASE + "__attribute__((pure)) " + DOUBLES)),
    ("function that base.h defines", "second asif_m64_d2u",
     GUARD.format("F", "static inline int asif_m64_d2u(double x) { return (int)x; }")),
]  # fmt: skip

# Changes to functions that the model has by hand, and to the assertions. The Lean text stays.
PINNED = [
    ("base", "{ uint64_t u; memcpy(&u, &x, 8); return u; }", "{ return *(uint64_t *)&x; }"),
    ("base", "memcpy(&x, &u, 4); return x;", "memcpy(&x, &u, 4); return x + 0.0f;"),
    ("base", "calloc(n, sizeof *p)", "malloc(n * sizeof *p)"),
    ("base", "calloc(n, sizeof *p)", "calloc(n - 1, sizeof *p)"),
    ("base", "if (!p) abort();", ""),
    ("base", "{ free(p); }", "{ (void)p; }"),
    ("base", "SIZE_MAX / 1024", "SIZE_MAX / 2"),
    ("base", "return 2 * n;", "return 3 * n;"),
    ("base", "typedef size_t asif_m64_size;", "typedef uint32_t asif_m64_size;"),
    ("base", "FLT_EVAL_METHOD == 0", "FLT_EVAL_METHOD >= 0"),
    ("base", "SIZE_MAX == UINT64_MAX", "SIZE_MAX >= UINT32_MAX"),
    ("base", "(-3 >> 1) == -2 &&", ""),
    ("limbs", "asif_m64_div_limb(r, n, (uint64_t)d);",
     "asif_m64_div_limb(r, n, (uint64_t)d + (d == 1000));"),
]  # fmt: skip

T32 = "static const uint32_t ASIF_HARD_T[2] = {%s};\n"
# The same for the binary32 math core, whose translator the other one extends
PATTERNS32 = [
    ("condition", "narrower condition",
     ("", "if ((uint32_t)((uint64_t)u << 32)) return x; return 0.0f;"),
     ("", "if ((uint64_t)u << 32) return x; return 0.0f;")),
    ("effect in an expectation", "__builtin_expect without a literal",
     ("", "if (__builtin_expect(u > 1, u++)) return x; return 0.0f;"),
     ("", "if (__builtin_expect(u > 1, 0)) return x; return 0.0f;")),
    ("start that moves", "loop with a moving start",
     ("", "int a = 0; for (int i = a; i < 4; i++) { a = a + 1; x = x + (float)i; } return x;"),
     ("", "int a = 0; for (int i = 0; i < 4; i++) { a = a + 1; x = x + (float)i; } return x;")),
    ("end that moves", "loop with a moving end",
     ("", "int a = 4; for (int i = 0; i < a; i++) { a = a - 1; x = x + (float)i; } return x;"),
     ("", "int a = 4; for (int i = 0; i < 4; i++) { a = a - 1; x = x + (float)i; } return x;")),
    ("end that reads its counter", "name of another variable",
     ("", ("{ int i = 9; x = x + (float)i; } for (int i = 0; i < 9 - i; i++) x = x + 1.0f;"
           " return x;")),
     ("", ("{ int i = 9; x = x + (float)i; } for (int i = 0; i < 9; i++) x = x + 1.0f;"
           " return x;"))),
    ("two variables", "loop with several variables",
     ("", "for (int i = 0, e = 5; i < 5; i++) x = x + (float)e; return x;"),
     ("", "int e = 5; for (int i = 0; i < 5; i++) x = x + (float)e; return x;")),
    ("outer k in a loop", "loop that reads a variable k",
     ("", "int k = 7; for (int i = 0; i < 4; i++) x = x + (float)k; return x;"),
     ("", "int j = 7; for (int k = 0; k < 4; k++) x = x + (float)(j + k); return x;")),
    ("index beside a call that writes", "a call that writes beside the place of its result",
     ("", ("uint32_t v[2] = {1, 0}; float y = 0.0f;"
           " v[asif_mc_f2u(y) & 1] = asif_mc_f2u(asif_mc_g(x, &y)); return x + (float)v[0];")),
     ("", ("uint32_t v[2] = {1, 0}; float y = 0.0f; uint32_t c = asif_mc_f2u(asif_mc_g(x, &y));"
           " v[asif_mc_f2u(y) & 1] = c; return x + (float)v[0];"))),
    ("sum with a call that writes", "a call that writes inside an expression",
     ("", "float y = 0.0f; x += asif_mc_g(x, &y); return x + y;"),
     ("", "float y = 0.0f; float c = asif_mc_g(x, &y); x += c; return x + y;")),
    ("type long", "a long, which has 32 bits on some systems: long",
     ("", "u = (uint32_t)((unsigned long)u + 1u); return x + (float)u;"),
     ("", "u = u + 1u; return x + (float)u;")),
    ("order of a write and a read", "a call that writes inside an expression",
     ("", "float y = 0.0f; float z = y + asif_mc_g(x, &y); return y + z;"),
     ("", "float y = 0.0f; float z = x + asif_mc_g(x, &y); return y + z;")),
    ("write that may not happen", "a call that writes inside an expression",
     ("", "float y = 0.0f; float z = u != 0 ? asif_mc_g(x, &y) : x; return y + z;"),
     ("", "float y = 0.0f; float z = x; if (u != 0) z = asif_mc_g(x, &y); return y + z;")),
    ("write in half of a condition", "a call that writes inside an expression",
     ("", "float y = 0.0f; if (u != 0 && asif_mc_g(x, &y) > x) return y; return x + y;"),
     ("", "float y = 0.0f; float z = asif_mc_g(x, &y); if (u != 0 && z > x) return y; return z;")),
    ("name of the text", "variable with a name of the Lean text",
     ("", "float loop = x; for (int i = 0; i < 4; i++) x = x + loop; return x;"),
     ("", "float end = x; for (int i = 0; i < 4; i++) x = x + end; return x;")),
    ("value from itself", "variable in its own initializer",
     ("", "{ float t = x; x = t + x; } float t = t + x; return t;"),
     ("", "{ float t = x; x = t + x; } float t = x + x; return t;")),
    ("cast in a table", "table entry", (T32 % "1, (uint32_t)0x100000001", "return x;"),
     (T32 % "1, 0x1u", "return x;")),
    ("data that changes", "table that can change",
     ("static uint32_t ASIF_HARD_T[2] = {1, 2};\n", "ASIF_HARD_T[0] = u; return x;"),
     (T32 % "1, 2", "return x;")),
    ("qualified pointer", "pointer type",
     ("static inline float asif_mc_h(float *const y) { *y = 1.0f; return *y; }\n", "return x;"),
     ("static inline float asif_mc_h(float *y) { *y = 1.0f; return *y; }\n", "return x;")),
    ("cast without const", "cast of a pointer",
     (T32 % "1, 2", "((uint32_t *)ASIF_HARD_T)[0] = u; return x;"), (T32 % "1, 2", "return x;")),
    ("negative enumerator", "enumerator",
     ("enum { ASIF_HARD_N = -1 };\n", "return x + (float)ASIF_HARD_N;"),
     ("enum { ASIF_HARD_N = 1 };\n", "return x + (float)ASIF_HARD_N;")),
    ("function with another name", "function",
     ("static inline float helper(float x) { return x; }\n", "return x;"),
     ("static inline float asif_mc_h(float x) { return x; }\n", "return x;")),
    ("contraction", "preprocessor: #pragma STDC FP_CONTRACT ON",
     ("#pragma STDC FP_CONTRACT ON\n", "return x;"),
     ("#pragma STDC FP_CONTRACT OFF\n", "return x;")),
    ("macro of the compiler", "word that is not in the syntax tree: __GNUC__",
     ("", "return x + (float)__GNUC__;"), ("", "return x + (float)4;")),
]  # fmt: skip


class Refusals(unittest.TestCase):
    def check(self, reason, bad, good, before=""):
        translate(good, before)
        with self.assertRaisesRegex(base.Unsupported, reason):
            translate(bad, before)

    def test_variable_without_value(self):
        # For x = 0 the result is whatever v holds.
        self.check(
            "variable without a value",
            "uint64_t v; if (x != 0) v = 1; return v;",
            "uint64_t v = 0; if (x != 0) v = 1; return v;",
        )

    def test_array_without_value(self):
        self.check(
            "variable without a value",
            "uint64_t v[2]; v[0] = x; return v[1];",
            "uint64_t v[2] = {0, 0}; v[0] = x; return v[1];",
        )

    def test_other_pointer(self):
        # The model would start with a default value, which *v need not be.
        translate(
            "return x;", "static inline double asif_m64_g(double v) { return v + 1.0; }"
        )
        with self.assertRaisesRegex(
            base.Unsupported, "pointer to something else than limbs"
        ):
            translate(
                "return x;",
                "static inline void asif_m64_g(double *v) { *v = *v + 1.0; }",
            )

    def test_write_in_a_sum(self):
        # C may read r[0] before the call or after it.
        self.check(
            "a call that writes inside an expression",
            "uint64_t v = r[0] + asif_m64_mul_limb(r, n, x); return v;",
            "uint64_t v = asif_m64_mul_limb(r, n, x); v = r[0] + v; return v;",
        )

    def test_write_that_may_not_happen(self):
        # The limbs change only for x != 0.
        self.check(
            "a call that writes inside an expression",
            "uint64_t v = x != 0 ? asif_m64_mul_limb(r, n, x) : 0; return v;",
            "uint64_t v = 0; if (x != 0) v = asif_m64_mul_limb(r, n, x); return v;",
        )
        self.check(
            "a call that writes inside an expression",
            "if (x != 0 && asif_m64_mul_limb(r, n, x) != 0) return 1; return 0;",
            "uint64_t v = asif_m64_mul_limb(r, n, x); if (x != 0 && v != 0) return 1; return 0;",
        )

    def test_write_in_an_argument(self):
        self.check(
            "a call that writes inside an expression",
            "uint64_t v = asif_m64_d2u((double)asif_m64_mul_limb(r, n, x)); return v;",
            "uint64_t v = asif_m64_mul_limb(r, n, x); return asif_m64_d2u((double)v);",
        )

    def test_moving_end(self):
        # The loop in C ends after half of the steps.
        self.check(
            "loop with a moving end",
            "int e = 8; for (int i = 0; i < e; i++) { e = e - 1; x = x + 1; } return x;",
            "int e = 8; for (int i = 0; i < 8; i++) { e = e - 1; x = x + 1; } return x;",
        )

    def test_used_after_free(self):
        self.check(
            "limbs used after they are free",
            "uint64_t *u = asif_m64_limbs(n); asif_m64_free(u); return u[0];",
            "uint64_t *u = asif_m64_limbs(n); uint64_t v = u[0]; asif_m64_free(u); return v;",
        )

    def test_second_name(self):
        # The write through q changes r[0] in C.
        self.check(
            "second name of an array",
            "uint64_t *q = r; q[0] = x; return r[0];",
            "uint64_t *q = asif_m64_limbs(n); q[0] = x; asif_m64_free(q); return r[0];",
        )
        self.check(
            "second name of an array",
            "const uint64_t *q = r; r[0] = x; return q[0];",
            "const uint64_t *q = ASIF_M64_T[1]; r[0] = x; return q[0];",
            "static const uint64_t ASIF_M64_T[2][2] = {{1, 2}, {3, 4}};",
        )
        self.check(
            "assignment of a pointer",
            "uint64_t *u = asif_m64_limbs(n); uint64_t *w = asif_m64_limbs(n); w = u;"
            " asif_m64_free(u); asif_m64_free(w); return x;",
            "uint64_t *u = asif_m64_limbs(n); uint64_t *w = asif_m64_limbs(n); w[0] = u[0];"
            " asif_m64_free(u); asif_m64_free(w); return x;",
        )

    def test_not_free(self):
        self.check(
            "return with limbs that are not free",
            "uint64_t *u = asif_m64_limbs(n); if (x == 0) return 0; asif_m64_free(u); return x;",
            "if (x == 0) return 0; uint64_t *u = asif_m64_limbs(n); asif_m64_free(u); return x;",
        )
        self.check(
            "limbs that are not always free",
            "uint64_t *u = asif_m64_limbs(n); if (x == 0) asif_m64_free(u); return x;",
            "uint64_t *u = asif_m64_limbs(n); asif_m64_free(u); return x;",
        )

    def patterns(self, table, write):
        for name, reason, bad, good in table:
            with self.subTest(name):
                write(good[1], good[0])
                with self.assertRaisesRegex(base.Unsupported, reason):
                    write(bad[1], bad[0])

    def test_patterns(self):
        self.patterns(PATTERNS, translate)

    def test_patterns_of_the_math_core(self):
        self.patterns(PATTERNS32, binary32)

    def test_headers(self):
        for name, reason, text in HEADERS:
            with self.subTest(name):
                if reason is None:
                    header(text, others=OTHERS)
                    continue
                with self.assertRaisesRegex(base.Unsupported, reason):
                    header(text, others=OTHERS)

    def test_pinned(self):
        for stem, old, new in PINNED:
            with (
                self.subTest(new),
                self.assertRaisesRegex(base.Unsupported, "does not have once"),
            ):
                translate("return x;", changed=(stem, old, new))

    def test_pinned_in_the_math_core(self):
        encode, decode = base.SAME.values()
        reason = "does not have once"
        for casts in [
            (encode, decode.replace("return x;", "return x + 0.0f;")),
            (encode.replace("{ uint32_t u; memcpy(&u, &x, 4); return u; }",
                            "{ return *(uint32_t *)&x; }"), decode),
            (encode,),
        ]:  # fmt: skip
            with self.subTest(casts), self.assertRaisesRegex(base.Unsupported, reason):
                binary32("return x;", casts=casts)

    def test_names_of_the_text(self):
        """A variable `fuel` would be the number of steps, also as `«fuel»`."""
        reason = "name of the Lean text"
        for word in sorted(base.WRITTEN - {"default"}):  # a word of C
            with self.subTest(word), self.assertRaisesRegex(base.Unsupported, reason):
                translate(f"uint64_t {word} = 1; return x + {word};")
            with self.subTest(word), self.assertRaisesRegex(base.Unsupported, reason):
                translate("return x;", HELPER % (f"uint64_t {word}", f"return {word};"))
        self.assertIn("(x + «end»)", translate("uint64_t end = 1; return x + end;"))

    def test_missing_word(self):
        """The list of these names has each word that the program writes."""
        body = "for (int i = 0; i < 3; i++) x = x + 1; return x;"
        translate(body)
        base.WRITTEN.remove("loop")
        try:
            with self.assertRaisesRegex(base.Unsupported, "word loop of the Lean text"):
                translate(body)
        finally:
            base.WRITTEN.add("loop")

    def test_write_of_a_primitive(self):
        """The division by a size writes its limbs, also as the only statement of a loop."""
        text = translate(
            "for (int i = 0; i < 4; i++) asif_m64_div_size(r, n, 3); return r[0];"
        )
        self.assertIn("let r := loop (fun k r =>", text)

    def test_fresh_name(self):
        # The translator names the result of a call r1.
        text = translate(
            "uint64_t r1 = 7; uint64_t v = asif_m64_mul_limb(r, n, x); return r1 + v;"
        )
        self.assertIn("let (r2, r) :=", text)


if __name__ == "__main__":
    unittest.main()
