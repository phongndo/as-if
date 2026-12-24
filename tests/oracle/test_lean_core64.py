"""What the translator of kernels/math64 refuses. Each piece of C here has a meaning that the Lean
term would not have, and a change to it that the translator accepts.

  python3 -B tests/oracle/test_lean_core64.py
"""

import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tests.oracle import lean_core as base
from tests.oracle import lean_core64 as core64


def translate(body, before=""):
    """The Lean text for the function `f` with this body, for a variable `x` and limbs `r`."""
    code = (
        f'#include "{ROOT}/kernels/math64/limbs.h"\n{before}\n'
        f"static inline uint64_t asif_m64_f(uint64_t *r, uint64_t x, asif_m64_size n) {{\n{body}\n}}\n"
    )
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "f.h"
        path.write_text(code)
        return core64.Core(core64.Header(path), base.parse(str(path))).text()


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
        translate("return x;", "static inline double asif_m64_g(double v) { return v + 1.0; }")
        with self.assertRaisesRegex(base.Unsupported, "pointer to something else than limbs"):
            translate("return x;", "static inline void asif_m64_g(double *v) { *v = *v + 1.0; }")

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

    def test_conditional(self):
        guard = "#ifndef A\n#define A\n#endif\n"
        translate("return x;", guard)
        with self.assertRaisesRegex(base.Unsupported, "conditional of the preprocessor"):
            translate("return x;", guard + "#if defined(__FMA__)\n#endif")

    def test_fresh_name(self):
        # The translator names the result of a call r1.
        text = translate(
            "uint64_t r1 = 7; uint64_t v = asif_m64_mul_limb(r, n, x); return r1 + v;"
        )
        self.assertIn("let (r2, r) :=", text)


if __name__ == "__main__":
    unittest.main()
