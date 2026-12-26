/* Compile ordinary `1.0f / sqrtf(x) <pred> C` through `as-if-rsqrt` (BUILD_KERNELS) and
 * compare it with a strict evaluation of the same two operations on every binary32
 * input, including NaNs.
 */
#ifdef BUILD_KERNELS
#include <math.h>
int opt_rsqrt_olt_05(float x)  { return (1.0f / sqrtf(x)) <  0.5f; }
int opt_rsqrt_ole_03(float x)  { return (1.0f / sqrtf(x)) <= 0.3f; }
int opt_rsqrt_ogt_03(float x)  { return (1.0f / sqrtf(x)) >  0.3f; }
int opt_rsqrt_oge_07(float x)  { return (1.0f / sqrtf(x)) >= 0.7f; }
int opt_rsqrt_oeq_03(float x)  { return (1.0f / sqrtf(x)) == 0.3f; }
int opt_rsqrt_one_03(float x)  { return (1.0f / sqrtf(x)) != 0.3f; }
int opt_rsqrt_f64_lt(double x) { return (1.0  / sqrt(x))  <  0.1;  }
#else
#define _POSIX_C_SOURCE 200809L
#include <math.h>
#include "sweep_domain.h"
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#pragma STDC FP_CONTRACT OFF

extern int opt_rsqrt_olt_05(float x);
extern int opt_rsqrt_ole_03(float x);
extern int opt_rsqrt_ogt_03(float x);
extern int opt_rsqrt_oge_07(float x);
extern int opt_rsqrt_oeq_03(float x);
extern int opt_rsqrt_one_03(float x);
extern int opt_rsqrt_f64_lt(double x);

static inline float u2f(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }

static void *sweep(void *p) {
    SweepJob *j = p;
    uint64_t next = j->start;
    uint64_t d = 0;
    uint32_t bad = 0;
    for (uint64_t i = j->start; i < j->end; ++i) {
        uint32_t u = (uint32_t)i;
        volatile float vx = u2f(u);
        float x = vx;
        float r = 1.0f / sqrtf(x);
        if (opt_rsqrt_olt_05(x) != (r <  0.5f) ||
            opt_rsqrt_ole_03(x) != (r <= 0.3f) ||
            opt_rsqrt_ogt_03(x) != (r >  0.3f) ||
            opt_rsqrt_oge_07(x) != (r >= 0.7f) ||
            opt_rsqrt_oeq_03(x) != (r == 0.3f) ||
            opt_rsqrt_one_03(x) != (r != 0.3f)) {
            if (d == 0) bad = u;
            d++;
        }
        if (!sweep_visit(&next, x))
            return NULL;
    }
    j->completed = next - j->start;
    j->errs = d;
    j->first_u = bad;
    return NULL;
}

int main(void) {
    /* Exhaustive all 2^32 binary32 sweep across 6 predicates (25.77B checks) */
    SweepJob jobs[SWEEP_WORKERS];
    uint64_t inputs = sweep_all(jobs, sweep);
    /* Binary64 edge cases including -0.0, +0.0, 99.99999999999999, 100.0, 100.00000000000001, NaN, ±Inf */
    const double dtests[] = {
        -INFINITY, -100.0, -1e-300, -0.0, 0.0, 1e-320, 99.99999999999997,
        99.99999999999999, 100.0, 100.00000000000001, 100.00000000000003,
        1e300, INFINITY, NAN
    };
    size_t checked = 0;
    for (size_t i = 0; i < sizeof(dtests) / sizeof(dtests[0]); i++) {
        volatile double vx = dtests[i];
        double x = vx;
        double r = 1.0 / sqrt(x);
        if (opt_rsqrt_f64_lt(x) != (r < 0.1)) {
            fprintf(stderr, "rsqrt-native binary64 mismatch at %a\n", x);
            return 1;
        }
        ++checked;
    }
    if (checked != 14)
        return 1;
    sweep_report("rsqrt-native", jobs, inputs, 6);
    printf("LLVM sweep rsqrt-native binary64 edges=%zu\n", checked);
    return 0;
}
#endif
