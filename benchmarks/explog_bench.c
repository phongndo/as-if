/* Zen 5 benchmark comparing unmodified C expf/logf/exp/log threshold loops:
 *   1. Stock Clang 23 (-O3 -fno-fast-math -ffp-contract=off -march=native -fno-math-errno)
 *   2. Vectorized glibc 2.44 AVX-512 libmvec (_ZGVeN16v_expf / _ZGVeN16v_logf / _ZGVeN8v_exp / _ZGVeN8v_log)
 *   3. As-If LLVM 23 pass (`-passes="function(as-if-explog),default<O3>"`)
 * Runs paired blocks on CPU 11 with bit-for-bit output verification. */
#define _GNU_SOURCE
#include <immintrin.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#ifdef BUILD_STOCK

size_t stock_expf_gt(const float *x, uint8_t *out, size_t n) {
    size_t c = 0;
    for (size_t i = 0; i < n; i++) { uint8_t v = expf(x[i]) > 0.5f; out[i] = v; c += v; }
    return c;
}
size_t stock_logf_gt(const float *x, uint8_t *out, size_t n) {
    size_t c = 0;
    for (size_t i = 0; i < n; i++) { uint8_t v = logf(x[i]) > -1.0f; out[i] = v; c += v; }
    return c;
}
size_t stock_exp_gt(const double *x, uint8_t *out, size_t n) {
    size_t c = 0;
    for (size_t i = 0; i < n; i++) { uint8_t v = exp(x[i]) > 0.5; out[i] = v; c += v; }
    return c;
}
size_t stock_log_gt(const double *x, uint8_t *out, size_t n) {
    size_t c = 0;
    for (size_t i = 0; i < n; i++) { uint8_t v = log(x[i]) > -1.0; out[i] = v; c += v; }
    return c;
}

#elif defined(BUILD_ASIF)

size_t asif_expf_gt(const float *x, uint8_t *out, size_t n) {
    size_t c = 0;
    for (size_t i = 0; i < n; i++) { uint8_t v = expf(x[i]) > 0.5f; out[i] = v; c += v; }
    return c;
}
size_t asif_logf_gt(const float *x, uint8_t *out, size_t n) {
    size_t c = 0;
    for (size_t i = 0; i < n; i++) { uint8_t v = logf(x[i]) > -1.0f; out[i] = v; c += v; }
    return c;
}
size_t asif_exp_gt(const double *x, uint8_t *out, size_t n) {
    size_t c = 0;
    for (size_t i = 0; i < n; i++) { uint8_t v = exp(x[i]) > 0.5; out[i] = v; c += v; }
    return c;
}
size_t asif_log_gt(const double *x, uint8_t *out, size_t n) {
    size_t c = 0;
    for (size_t i = 0; i < n; i++) { uint8_t v = log(x[i]) > -1.0; out[i] = v; c += v; }
    return c;
}

#else

extern size_t stock_expf_gt(const float *x, uint8_t *out, size_t n);
extern size_t stock_logf_gt(const float *x, uint8_t *out, size_t n);
extern size_t stock_exp_gt(const double *x, uint8_t *out, size_t n);
extern size_t stock_log_gt(const double *x, uint8_t *out, size_t n);
extern size_t asif_expf_gt(const float *x, uint8_t *out, size_t n);
extern size_t asif_logf_gt(const float *x, uint8_t *out, size_t n);
extern size_t asif_exp_gt(const double *x, uint8_t *out, size_t n);
extern size_t asif_log_gt(const double *x, uint8_t *out, size_t n);

extern __m512 _ZGVeN16v_expf(__m512);
extern __m512 _ZGVeN16v_logf(__m512);
extern __m512d _ZGVeN8v_exp(__m512d);
extern __m512d _ZGVeN8v_log(__m512d);

static size_t libmvec_expf_gt(const float *x, uint8_t *out, size_t n) {
    __m512 thr = _mm512_set1_ps(0.5f);
    size_t c = 0;
    for (size_t i = 0; i < n; i += 16) {
        __m512 v = _ZGVeN16v_expf(_mm512_loadu_ps(x + i));
        __mmask16 m = _mm512_cmp_ps_mask(v, thr, _CMP_GT_OQ);
        __m128i b = _mm_maskz_set1_epi8(m, 1);
        _mm_storeu_si128((__m128i *)(out + i), b);
        c += (size_t)__builtin_popcount((unsigned)m);
    }
    return c;
}

static size_t libmvec_logf_gt(const float *x, uint8_t *out, size_t n) {
    __m512 thr = _mm512_set1_ps(-1.0f);
    size_t c = 0;
    for (size_t i = 0; i < n; i += 16) {
        __m512 v = _ZGVeN16v_logf(_mm512_loadu_ps(x + i));
        __mmask16 m = _mm512_cmp_ps_mask(v, thr, _CMP_GT_OQ);
        __m128i b = _mm_maskz_set1_epi8(m, 1);
        _mm_storeu_si128((__m128i *)(out + i), b);
        c += (size_t)__builtin_popcount((unsigned)m);
    }
    return c;
}

static size_t libmvec_exp_gt(const double *x, uint8_t *out, size_t n) {
    __m512d thr = _mm512_set1_pd(0.5);
    size_t c = 0;
    for (size_t i = 0; i < n; i += 8) {
        __m512d v = _ZGVeN8v_exp(_mm512_loadu_pd(x + i));
        __mmask8 m = _mm512_cmp_pd_mask(v, thr, _CMP_GT_OQ);
        for (int k = 0; k < 8; k++) out[i + (size_t)k] = (uint8_t)((m >> k) & 1u);
        c += (size_t)__builtin_popcount((unsigned)m);
    }
    return c;
}

static size_t libmvec_log_gt(const double *x, uint8_t *out, size_t n) {
    __m512d thr = _mm512_set1_pd(-1.0);
    size_t c = 0;
    for (size_t i = 0; i < n; i += 8) {
        __m512d v = _ZGVeN8v_log(_mm512_loadu_pd(x + i));
        __mmask8 m = _mm512_cmp_pd_mask(v, thr, _CMP_GT_OQ);
        for (int k = 0; k < 8; k++) out[i + (size_t)k] = (uint8_t)((m >> k) & 1u);
        c += (size_t)__builtin_popcount((unsigned)m);
    }
    return c;
}

static double now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC_RAW, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

static int cmp_d(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

static uint64_t rng = 0x9e3779b97f4a7c15ULL;
static double rnd01(void) {
    uint64_t x = rng; x ^= x << 13; x ^= x >> 7; x ^= x << 17; rng = x;
    return (double)(x >> 11) * (1.0 / (double)(1ULL << 53));
}

int main(void) {
    const size_t N = 4096;
    const int REPS = 200;
    const int TRIALS = 25;
    float *fx = aligned_alloc(64, N * sizeof(float));
    float *fpos = aligned_alloc(64, N * sizeof(float));
    double *dx = aligned_alloc(64, N * sizeof(double));
    double *dpos = aligned_alloc(64, N * sizeof(double));
    uint8_t *o_s = aligned_alloc(64, N);
    uint8_t *o_v = aligned_alloc(64, N);
    uint8_t *o_a = aligned_alloc(64, N);

    for (size_t i = 0; i < N; i++) {
        fx[i] = (float)(4.0 * rnd01() - 2.0);
        fpos[i] = (float)(2.0 * rnd01() + 0.01);
        dx[i] = 4.0 * rnd01() - 2.0;
        dpos[i] = 2.0 * rnd01() + 0.01;
    }

    typedef size_t (*f32_fn)(const float *, uint8_t *, size_t);
    typedef size_t (*f64_fn)(const double *, uint8_t *, size_t);

    struct { const char *name; const float *in; f32_fn s, v, a; } t32[2] = {
        {"expf(x) > 0.5f", fx,   stock_expf_gt, libmvec_expf_gt, asif_expf_gt},
        {"logf(x) > -1.f", fpos, stock_logf_gt, libmvec_logf_gt, asif_logf_gt},
    };
    struct { const char *name; const double *in; f64_fn s, v, a; } t64[2] = {
        {"exp(x)  > 0.5 ", dx,   stock_exp_gt,  libmvec_exp_gt,  asif_exp_gt},
        {"log(x)  > -1.0", dpos, stock_log_gt,  libmvec_log_gt,  asif_log_gt},
    };

    printf("Zen 5 as-if-explog benchmark (N=%zu, reps=%d, trials=%d, -fno-fast-math -ffp-contract=off):\n",
           N, REPS, TRIALS);
    for (int k = 0; k < 2; k++) {
        size_t cs = t32[k].s(t32[k].in, o_s, N);
        size_t cv = t32[k].v(t32[k].in, o_v, N);
        size_t ca = t32[k].a(t32[k].in, o_a, N);
        if (cs != ca || memcmp(o_s, o_a, N) != 0) {
            fprintf(stderr, "MISMATCH %s: stock=%zu asif=%zu\n", t32[k].name, cs, ca);
            return 1;
        }
        (void)cv;
        double ts[25], tv[25], ta[25];
        for (int t = 0; t < TRIALS; t++) {
            double t0 = now_ns();
            for (int r = 0; r < REPS; r++) cs += t32[k].s(t32[k].in, o_s, N);
            ts[t] = (now_ns() - t0) / ((double)N * REPS);

            t0 = now_ns();
            for (int r = 0; r < REPS; r++) cv += t32[k].v(t32[k].in, o_v, N);
            tv[t] = (now_ns() - t0) / ((double)N * REPS);

            t0 = now_ns();
            for (int r = 0; r < REPS; r++) ca += t32[k].a(t32[k].in, o_a, N);
            ta[t] = (now_ns() - t0) / ((double)N * REPS);
        }
        qsort(ts, (size_t)TRIALS, sizeof(double), cmp_d);
        qsort(tv, (size_t)TRIALS, sizeof(double), cmp_d);
        qsort(ta, (size_t)TRIALS, sizeof(double), cmp_d);
        double ms = ts[TRIALS/2], mv = tv[TRIALS/2], ma = ta[TRIALS/2];
        printf("  %-15s: stock=%.4f  libmvec=%.4f  as-if=%.4f ns/el  (%.1fx vs stock, %.1fx vs libmvec)\n",
               t32[k].name, ms, mv, ma, ms / ma, mv / ma);
        (void)cs; (void)cv; (void)ca;
    }
    for (int k = 0; k < 2; k++) {
        size_t cs = t64[k].s(t64[k].in, o_s, N);
        size_t cv = t64[k].v(t64[k].in, o_v, N);
        size_t ca = t64[k].a(t64[k].in, o_a, N);
        if (cs != ca || memcmp(o_s, o_a, N) != 0) {
            fprintf(stderr, "MISMATCH %s: stock=%zu asif=%zu\n", t64[k].name, cs, ca);
            return 1;
        }
        (void)cv;
        double ts[25], tv[25], ta[25];
        for (int t = 0; t < TRIALS; t++) {
            double t0 = now_ns();
            for (int r = 0; r < REPS; r++) cs += t64[k].s(t64[k].in, o_s, N);
            ts[t] = (now_ns() - t0) / ((double)N * REPS);

            t0 = now_ns();
            for (int r = 0; r < REPS; r++) cv += t64[k].v(t64[k].in, o_v, N);
            tv[t] = (now_ns() - t0) / ((double)N * REPS);

            t0 = now_ns();
            for (int r = 0; r < REPS; r++) ca += t64[k].a(t64[k].in, o_a, N);
            ta[t] = (now_ns() - t0) / ((double)N * REPS);
        }
        qsort(ts, (size_t)TRIALS, sizeof(double), cmp_d);
        qsort(tv, (size_t)TRIALS, sizeof(double), cmp_d);
        qsort(ta, (size_t)TRIALS, sizeof(double), cmp_d);
        double ms = ts[TRIALS/2], mv = tv[TRIALS/2], ma = ta[TRIALS/2];
        printf("  %-15s: stock=%.4f  libmvec=%.4f  as-if=%.4f ns/el  (%.1fx vs stock, %.1fx vs libmvec)\n",
               t64[k].name, ms, mv, ma, ms / ma, mv / ma);
        (void)cs; (void)cv; (void)ca;
    }
    free(fx); free(fpos); free(dx); free(dpos); free(o_s); free(o_v); free(o_a);
    return 0;
}
#endif
