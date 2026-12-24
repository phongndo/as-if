/* Bits, memory and exact building blocks of the functions in this directory.
 *
 * Every function here rounds correctly to nearest even over all inputs. The proofs are about a
 * translation of these headers to Lean: see docs/math64-lean.md, and tests/oracle/lean_core64.py
 * for the subset of C that it accepts. Compile with -ffp-contract=off and without -ffast-math,
 * for a target with a fused multiply-add.
 *
 * Results are right only while the processor rounds to nearest and keeps subnormal numbers. All
 * proofs assume this, also those that C defines every operation. A caller that rounds in another
 * direction, or that flushes subnormal arguments and results to zero, can get wrong results, but the
 * functions must still return and stay inside their memory. This is tested and not proved:
 * `tests/kernels/math64/run.py --modes` calls each public function for a sample of inputs in the 4
 * rounding modes, with and without flushing, under sanitizers. New code keeps to these rules:
 * - An index that depends on a floating-point operation gets a limit or a mask where it is used.
 * - A conversion to an integer comes after a test that the number fits in every rounding mode.
 * - A shift and the argument of a count of zeros come from integer code only.
 * - An exact step ends if its two numbers differ, after a time that grows with their size. So it
 *   gets the arguments of the function itself, and a midpoint of limited size for any guess. */
#ifndef ASIF_MATH64_BASE_H
#define ASIF_MATH64_BASE_H

#include <float.h>
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* What C leaves to the implementation. */
_Static_assert(FLT_EVAL_METHOD == 0, "operations must round to their own type");
_Static_assert(SIZE_MAX == UINT64_MAX, "sizes must have 64 bits");
_Static_assert((-3 >> 1) == -2 && (int)0xfffffffeu == -2, "signed integers must wrap");

static inline uint64_t asif_m64_d2u(double x) { uint64_t u; memcpy(&u, &x, 8); return u; }
static inline double asif_m64_u2d(uint64_t u) { double x; memcpy(&x, &u, 8); return x; }
static inline uint32_t asif_m64_f2u(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static inline float asif_m64_u2f(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }

/* A number of limbs or of steps. If a slow path computes with n limbs, no size here exceeds
 * 64 * (n + 32), and asif_m64_more bounds n. So none overflows. */
typedef size_t asif_m64_size;

/* Twice the size. A program that asks for this much memory stops here. */
static inline asif_m64_size asif_m64_more(asif_m64_size n) {
    if (n > SIZE_MAX / 1024) abort();
    return 2 * n;
}

/* Zeroed memory for n limbs. A program without memory stops here. */
static inline uint64_t *asif_m64_limbs(asif_m64_size n) {
    uint64_t *p = (uint64_t *)calloc(n, sizeof *p);
    if (!p) abort();
    return p;
}
static inline void asif_m64_free(uint64_t *p) { free(p); }

/* An unevaluated sum of two doubles. */
typedef struct asif_m64_dd {
    double hi, lo;
} asif_m64_dd;

/* a + b = hi + lo without error, if no operation overflows. */
static inline asif_m64_dd asif_m64_two_sum(double a, double b) {
    double s = a + b;
    double v = s - a;
    double e = (a - (s - v)) + (b - v);
    return (asif_m64_dd){s, e};
}

/* The same for |a| >= |b| or a = 0. */
static inline asif_m64_dd asif_m64_fast_two_sum(double a, double b) {
    double s = a + b;
    double e = b - (s - a);
    return (asif_m64_dd){s, e};
}

/* a * b = hi + lo without error, if nothing overflows and lo does not underflow. */
static inline asif_m64_dd asif_m64_two_prod(double a, double b) {
    double p = a * b;
    double e = fma(a, b, -p);
    return (asif_m64_dd){p, e};
}

#endif
