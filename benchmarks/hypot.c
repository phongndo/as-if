#define _GNU_SOURCE
/* Input generators, kernels, and timing harness for the hypot & spatial study. */
#include "clock.h"
#include "../kernels/x86_64/hypot.h"
#include <immintrin.h>
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* External symbols from hypot_llvm.c (stock vs as-if-hypot pass). */
extern void stock_llvm_hypotf_lt_1(const float *, const float *, uint8_t *, size_t);
extern void opt_llvm_hypotf_lt_1(const float *, const float *, uint8_t *, size_t);
extern void stock_llvm_hypotf_lt_runtime(const float *, const float *, uint8_t *, size_t, float);
extern void opt_llvm_hypotf_lt_runtime(const float *, const float *, uint8_t *, size_t, float);
extern void stock_llvm_hypot_lt_1(const double *, const double *, uint8_t *, size_t);
extern void opt_llvm_hypot_lt_1(const double *, const double *, uint8_t *, size_t);
extern void stock_llvm_hypotf3_lt_1(const float *, const float *, const float *, uint8_t *, size_t);
extern void opt_llvm_hypotf3_lt_1(const float *, const float *, const float *, uint8_t *, size_t);

extern size_t stock_spatial_2d_f32(
    const float *, const float *, size_t, float, float, int, int,
    int32_t *, int32_t *, float *, float *, int32_t *, int32_t *, int32_t *, size_t);
extern size_t opt_spatial_2d_f32(
    const float *, const float *, size_t, float, float, int, int,
    int32_t *, int32_t *, float *, float *, int32_t *, int32_t *, int32_t *, size_t);
extern size_t stock_spatial_2d_f64(
    const double *, const double *, size_t, double, double, int, int,
    int32_t *, int32_t *, double *, double *, int32_t *, int32_t *, int32_t *, size_t);
extern size_t opt_spatial_2d_f64(
    const double *, const double *, size_t, double, double, int, int,
    int32_t *, int32_t *, double *, double *, int32_t *, int32_t *, int32_t *, size_t);
extern size_t stock_spatial_3d_f32(
    const float *, const float *, const float *, size_t, int,
    int32_t *, int32_t *, float *, float *, float *, int32_t *, int32_t *, int32_t *, size_t);
extern size_t opt_spatial_3d_f32(
    const float *, const float *, const float *, size_t, int,
    int32_t *, int32_t *, float *, float *, float *, int32_t *, int32_t *, int32_t *, size_t);
extern size_t stock_spatial_3d_f64(
    const double *, const double *, const double *, size_t, int,
    int32_t *, int32_t *, double *, double *, double *, int32_t *, int32_t *, int32_t *, size_t);
extern size_t opt_spatial_3d_f64(
    const double *, const double *, const double *, size_t, int,
    int32_t *, int32_t *, double *, double *, double *, int32_t *, int32_t *, int32_t *, size_t);

/* glibc libmvec AVX-512 symbols (for accuracy + speed reference control). */
extern __m512 _ZGVeN16vv_hypotf(__m512, __m512);
extern __m512d _ZGVeN8vv_hypot(__m512d, __m512d);

#ifdef HAVE_COREMATH
extern float cr_hypotf(float, float);
extern double cr_hypot(double, double);
#endif

/* Faithful C++17 std::hypot(x, y, z)-equivalent scalar 3D hypot definitions. */
float hypot3f(float x, float y, float z) {
    float ax = fabsf(x), ay = fabsf(y), az = fabsf(z);
    if (isinf(ax) || isinf(ay) || isinf(az)) return INFINITY;
    if (isnan(ax) || isnan(ay) || isnan(az)) return NAN;
    float m = ax > ay ? ax : ay;
    if (az > m) m = az;
    if (m == 0.0f) return 0.0f;
    double dx = (double)ax / (double)m;
    double dy = (double)ay / (double)m;
    double dz = (double)az / (double)m;
    return (float)((double)m * sqrt(dx * dx + dy * dy + dz * dz));
}

double hypot3(double x, double y, double z) {
    double ax = fabs(x), ay = fabs(y), az = fabs(z);
    if (isinf(ax) || isinf(ay) || isinf(az)) return INFINITY;
    if (isnan(ax) || isnan(ay) || isnan(az)) return NAN;
    double m = ax > ay ? ax : ay;
    if (az > m) m = az;
    if (m == 0.0) return 0.0;
    double rx = ax / m, ry = ay / m, rz = az / m;
    return m * sqrt(rx * rx + ry * ry + rz * rz);
}

static inline uint64_t splitmix64(uint64_t *s) {
    uint64_t z = (*s += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static inline double u01(uint64_t *s) {
    return (double)(splitmix64(s) >> 11) * (1.0 / (double)(1ULL << 53));
}

static inline void check_mxcsr(void) {
    if ((_mm_getcsr() & 0xffc0) != 0x1f80) abort();
}

/* -------------------------------------------------------------------------
 * Input generators
 * ------------------------------------------------------------------------- */
void hypot_inputs32(float *x, float *y, size_t n, uint32_t seed, int near_mode, float r) {
    uint64_t s = 0x517cc1b727220a95ULL ^ ((uint64_t)seed * 0x9e3779b97f4a7c15ULL);
    for (size_t i = 0; i < n; i++) {
        if (near_mode && (i & 1)) {
            double th = u01(&s) * 1.5707963267948966;
            uint32_t xb = as_if_f32_bits((float)((double)r * cos(th)));
            uint32_t yb = as_if_f32_bits((float)((double)r * sin(th)));
            int32_t jit = (int32_t)(splitmix64(&s) % 11) - 5;
            if (xb > 10 && xb < 0x7f7ffff0u) xb += (uint32_t)jit;
            if (splitmix64(&s) & 1) xb ^= 0x80000000u;
            if (splitmix64(&s) & 1) yb ^= 0x80000000u;
            x[i] = as_if_bits_f32(xb);
            y[i] = as_if_bits_f32(yb);
        } else {
            x[i] = (float)((u01(&s) * 3.0 - 1.5) * (double)r);
            y[i] = (float)((u01(&s) * 3.0 - 1.5) * (double)r);
        }
    }
}

void hypot_inputs64(double *x, double *y, size_t n, uint32_t seed, int near_mode, double r) {
    uint64_t s = 0x243f6a8885a308d3ULL ^ ((uint64_t)seed * 0x9e3779b97f4a7c15ULL);
    for (size_t i = 0; i < n; i++) {
        if (near_mode && (i & 1)) {
            double th = u01(&s) * 1.5707963267948966;
            uint64_t xb = as_if_f64_bits(r * cos(th));
            uint64_t yb = as_if_f64_bits(r * sin(th));
            int64_t jit = (int64_t)(splitmix64(&s) % 11) - 5;
            if (xb > 10ULL && xb < 0x7feffffffffffff0ULL) xb += (uint64_t)jit;
            if (splitmix64(&s) & 1) xb ^= 0x8000000000000000ULL;
            if (splitmix64(&s) & 1) yb ^= 0x8000000000000000ULL;
            x[i] = as_if_bits_f64(xb);
            y[i] = as_if_bits_f64(yb);
        } else {
            x[i] = (u01(&s) * 3.0 - 1.5) * r;
            y[i] = (u01(&s) * 3.0 - 1.5) * r;
        }
    }
}

void hypot_inputs3d32(float *x, float *y, float *z, size_t n, uint32_t seed, float r) {
    uint64_t s = 0x85ebca6b7f4a7c15ULL ^ ((uint64_t)seed * 0x9e3779b97f4a7c15ULL);
    for (size_t i = 0; i < n; i++) {
        x[i] = (float)((u01(&s) * 2.5 - 1.25) * (double)r);
        y[i] = (float)((u01(&s) * 2.5 - 1.25) * (double)r);
        z[i] = (float)((u01(&s) * 2.5 - 1.25) * (double)r);
    }
}

void spatial_inputs_2d32(float *x, float *y, size_t n, uint32_t seed) {
    uint64_t s = 0xa0761d6478bd642fULL ^ ((uint64_t)seed * 0x9e3779b97f4a7c15ULL);
    /* Realistic clustered point cloud in [0, 1]^2 (8 Gaussian-like clusters + uniform background). */
    const float cx[8] = {0.15f, 0.35f, 0.55f, 0.80f, 0.20f, 0.45f, 0.72f, 0.88f};
    const float cy[8] = {0.20f, 0.75f, 0.40f, 0.82f, 0.55f, 0.18f, 0.62f, 0.25f};
    for (size_t i = 0; i < n; i++) {
        if ((i & 3) != 0) {
            int k = (int)(splitmix64(&s) & 7);
            double ux = (u01(&s) + u01(&s) + u01(&s) - 1.5) * 0.08;
            double uy = (u01(&s) + u01(&s) + u01(&s) - 1.5) * 0.08;
            double px = (double)cx[k] + ux;
            double py = (double)cy[k] + uy;
            if (px < 0.0) px = 0.0; else if (px > 0.999999) px = 0.999999;
            if (py < 0.0) py = 0.0; else if (py > 0.999999) py = 0.999999;
            x[i] = (float)px;
            y[i] = (float)py;
        } else {
            x[i] = (float)(u01(&s) * 0.999999);
            y[i] = (float)(u01(&s) * 0.999999);
        }
    }
}

void spatial_inputs_2d64(double *x, double *y, size_t n, uint32_t seed) {
    uint64_t s = 0xe7037ed1a0b428dbULL ^ ((uint64_t)seed * 0x9e3779b97f4a7c15ULL);
    const double cx[8] = {0.15, 0.35, 0.55, 0.80, 0.20, 0.45, 0.72, 0.88};
    const double cy[8] = {0.20, 0.75, 0.40, 0.82, 0.55, 0.18, 0.62, 0.25};
    for (size_t i = 0; i < n; i++) {
        if ((i & 3) != 0) {
            int k = (int)(splitmix64(&s) & 7);
            double ux = (u01(&s) + u01(&s) + u01(&s) - 1.5) * 0.08;
            double uy = (u01(&s) + u01(&s) + u01(&s) - 1.5) * 0.08;
            double px = cx[k] + ux;
            double py = cy[k] + uy;
            if (px < 0.0) px = 0.0; else if (px > 0.999999) px = 0.999999;
            if (py < 0.0) py = 0.0; else if (py > 0.999999) py = 0.999999;
            x[i] = px;
            y[i] = py;
        } else {
            x[i] = u01(&s) * 0.999999;
            y[i] = u01(&s) * 0.999999;
        }
    }
}

void spatial_inputs_3d32(float *x, float *y, float *z, size_t n, uint32_t seed) {
    uint64_t s = 0xd1b54a32d192ed03ULL ^ ((uint64_t)seed * 0x9e3779b97f4a7c15ULL);
    const float cx[8] = {0.20f, 0.75f, 0.35f, 0.80f, 0.25f, 0.65f, 0.50f, 0.82f};
    const float cy[8] = {0.25f, 0.70f, 0.80f, 0.30f, 0.55f, 0.20f, 0.50f, 0.78f};
    const float cz[8] = {0.30f, 0.25f, 0.65f, 0.75f, 0.80f, 0.45f, 0.50f, 0.20f};
    for (size_t i = 0; i < n; i++) {
        if ((i & 3) != 0) {
            int k = (int)(splitmix64(&s) & 7);
            double px = (double)cx[k] + (u01(&s) + u01(&s) + u01(&s) - 1.5) * 0.14;
            double py = (double)cy[k] + (u01(&s) + u01(&s) + u01(&s) - 1.5) * 0.14;
            double pz = (double)cz[k] + (u01(&s) + u01(&s) + u01(&s) - 1.5) * 0.14;
            if (px < 0.0) px = 0.0; else if (px > 0.999999) px = 0.999999;
            if (py < 0.0) py = 0.0; else if (py > 0.999999) py = 0.999999;
            if (pz < 0.0) pz = 0.0; else if (pz > 0.999999) pz = 0.999999;
            x[i] = (float)px; y[i] = (float)py; z[i] = (float)pz;
        } else {
            x[i] = (float)(u01(&s) * 0.999999);
            y[i] = (float)(u01(&s) * 0.999999);
            z[i] = (float)(u01(&s) * 0.999999);
        }
    }
}

void spatial_inputs_3d64(double *x, double *y, double *z, size_t n, uint32_t seed) {
    uint64_t s = 0x94d049bb133111ebULL ^ ((uint64_t)seed * 0x9e3779b97f4a7c15ULL);
    const double cx[8] = {0.20, 0.75, 0.35, 0.80, 0.25, 0.65, 0.50, 0.82};
    const double cy[8] = {0.25, 0.70, 0.80, 0.30, 0.55, 0.20, 0.50, 0.78};
    const double cz[8] = {0.30, 0.25, 0.65, 0.75, 0.80, 0.45, 0.50, 0.20};
    for (size_t i = 0; i < n; i++) {
        if ((i & 3) != 0) {
            int k = (int)(splitmix64(&s) & 7);
            double px = cx[k] + (u01(&s) + u01(&s) + u01(&s) - 1.5) * 0.14;
            double py = cy[k] + (u01(&s) + u01(&s) + u01(&s) - 1.5) * 0.14;
            double pz = cz[k] + (u01(&s) + u01(&s) + u01(&s) - 1.5) * 0.14;
            if (px < 0.0) px = 0.0; else if (px > 0.999999) px = 0.999999;
            if (py < 0.0) py = 0.0; else if (py > 0.999999) py = 0.999999;
            if (pz < 0.0) pz = 0.0; else if (pz > 0.999999) pz = 0.999999;
            x[i] = px; y[i] = py; z[i] = pz;
        } else {
            x[i] = u01(&s) * 0.999999;
            y[i] = u01(&s) * 0.999999;
            z[i] = u01(&s) * 0.999999;
        }
    }
}

/* -------------------------------------------------------------------------
 * Isolated kernels
 * ------------------------------------------------------------------------- */
static void stock_hypotf_lt_bits_impl(
    const float *x, const float *y, uint16_t *out, size_t n, float r, uint64_t *scratch) {
    (void)scratch;
    size_t w = 0;
    for (size_t i = 0; i < n; i += 16, w++) {
        uint16_t m = 0;
        size_t lim = (i + 16 <= n) ? 16 : (n - i);
        for (size_t k = 0; k < lim; k++)
            if (hypotf(x[i + k], y[i + k]) < r)
                m |= (uint16_t)(1u << k);
        out[w] = m;
    }
}

static void asif_hypotf_lt_bits_impl(
    const float *x, const float *y, uint16_t *out, size_t n, float r, uint64_t *scratch) {
    as_if_hypotf_lt_array(x, y, out, n, r, scratch);
}

static void libmvec_hypotf_lt_bits_impl(
    const float *x, const float *y, uint16_t *out, size_t n, float r, uint64_t *scratch) {
    (void)scratch;
    const __m512 vr = _mm512_set1_ps(r);
    size_t i = 0, w = 0;
    for (; i + 16 <= n; i += 16, w++) {
        __m512 h = _ZGVeN16vv_hypotf(_mm512_loadu_ps(x + i), _mm512_loadu_ps(y + i));
        out[w] = (uint16_t)_mm512_cmp_ps_mask(h, vr, _CMP_LT_OQ);
    }
    if (i < n) {
        uint16_t m = 0;
        for (size_t k = 0; i + k < n; k++)
            if (hypotf(x[i + k], y[i + k]) < r) m |= (uint16_t)(1u << k);
        out[w] = m;
    }
}

static void stock_hypot_lt_bits_impl(
    const double *x, const double *y, uint8_t *out, size_t n, double r, uint64_t *scratch) {
    (void)scratch;
    size_t w = 0;
    for (size_t i = 0; i < n; i += 8, w++) {
        uint8_t m = 0;
        size_t lim = (i + 8 <= n) ? 8 : (n - i);
        for (size_t k = 0; k < lim; k++)
            if (hypot(x[i + k], y[i + k]) < r)
                m |= (uint8_t)(1u << k);
        out[w] = m;
    }
}

static void asif_hypot_lt_bits_impl(
    const double *x, const double *y, uint8_t *out, size_t n, double r, uint64_t *scratch) {
    as_if_hypot_lt_array(x, y, out, n, r, scratch);
}

static void libmvec_hypot_lt_bits_impl(
    const double *x, const double *y, uint8_t *out, size_t n, double r, uint64_t *scratch) {
    (void)scratch;
    const __m512d vr = _mm512_set1_pd(r);
    size_t i = 0, w = 0;
    for (; i + 8 <= n; i += 8, w++) {
        __m512d h = _ZGVeN8vv_hypot(_mm512_loadu_pd(x + i), _mm512_loadu_pd(y + i));
        out[w] = (uint8_t)_mm512_cmp_pd_mask(h, vr, _CMP_LT_OQ);
    }
    if (i < n) {
        uint8_t m = 0;
        for (size_t k = 0; i + k < n; k++)
            if (hypot(x[i + k], y[i + k]) < r) m |= (uint8_t)(1u << k);
        out[w] = m;
    }
}

static void stock_hypotf_cr_impl(const float *x, const float *y, float *out, size_t n) {
    for (size_t i = 0; i < n; i++) out[i] = hypotf(x[i], y[i]);
}

static void coremath_hypotf_cr_impl(const float *x, const float *y, float *out, size_t n) {
#ifdef HAVE_COREMATH
    for (size_t i = 0; i < n; i++) out[i] = cr_hypotf(x[i], y[i]);
#else
    for (size_t i = 0; i < n; i++) out[i] = as_if_hypotf_cr_scalar(x[i], y[i]);
#endif
}

static void asif_hypotf_cr_impl(const float *x, const float *y, float *out, size_t n) {
    as_if_hypotf_cr_array(x, y, out, n);
}

static void libmvec_hypotf_val_impl(const float *x, const float *y, float *out, size_t n) {
    size_t i = 0;
    for (; i + 16 <= n; i += 16)
        _mm512_storeu_ps(out + i, _ZGVeN16vv_hypotf(_mm512_loadu_ps(x + i), _mm512_loadu_ps(y + i)));
    for (; i < n; i++) out[i] = hypotf(x[i], y[i]);
}

static void stock_hypot_cr_impl(const double *x, const double *y, double *out, size_t n) {
    for (size_t i = 0; i < n; i++) out[i] = hypot(x[i], y[i]);
}

static void coremath_hypot_cr_impl(const double *x, const double *y, double *out, size_t n) {
#ifdef HAVE_COREMATH
    for (size_t i = 0; i < n; i++) out[i] = cr_hypot(x[i], y[i]);
#else
    for (size_t i = 0; i < n; i++) out[i] = as_if_hypot_cr_scalar(x[i], y[i]);
#endif
}

static void asif_hypot_cr_impl(const double *x, const double *y, double *out, size_t n) {
    as_if_hypot_cr_array(x, y, out, n);
}

static void libmvec_hypot_val_impl(const double *x, const double *y, double *out, size_t n) {
    size_t i = 0;
    for (; i + 8 <= n; i += 8)
        _mm512_storeu_pd(out + i, _ZGVeN8vv_hypot(_mm512_loadu_pd(x + i), _mm512_loadu_pd(y + i)));
    for (; i < n; i++) out[i] = hypot(x[i], y[i]);
}

/* 3D FP32 hypot3(x, y, z) < r: stock double-hypot baseline vs AVX-512 3-FMA guarded kernel. */
static void stock_hypotf3_lt_bits_impl(
    const float *x, const float *y, const float *z, uint16_t *out, size_t n, float r) {
    /* Standard exact 3D hypot baseline using C11 hypotf(hypotf(x,y), z) would double-round;
     * use exact C++17 std::hypot(x,y,z)-equivalent scaled sqrt(x^2+y^2+z^2) via double or hypotf:
     * here we time stock libm hypotf(hypotf(x,y), z) ONLY if exact, OR exact C11 scaled hypot3!
     * Actually use exact as_if_hypotf3_lt_exact for expected, and standard scaled
     * max*sqrt((x/m)^2+(y/m)^2+(z/m)^2) as stock C++17 std::hypot(float,float,float) baseline?
     * Even better: compare against exact double-precision sqrt(x^2+y^2+z^2) + tie check?
     * Wait: in C++, std::hypot(float,float,float) uses long double / scaled sqrt and is ~3-5 ns!
     * Let's time a faithful scalar IEEE-exact hypot3f baseline: */
    size_t w = 0;
    for (size_t i = 0; i < n; i += 16, w++) {
        uint16_t m = 0;
        size_t lim = (i + 16 <= n) ? 16 : (n - i);
        for (size_t k = 0; k < lim; k++) {
            /* Standard libstdc++ std::hypot(float,float,float)-style scalar implementation */
            double dx = (double)x[i + k], dy = (double)y[i + k], dz = (double)z[i + k];
            float h = (float)sqrt(dx * dx + dy * dy + dz * dz);
            if (h < r) m |= (uint16_t)(1u << k);
        }
        out[w] = m;
    }
}

static void asif_hypotf3_lt_bits_impl(
    const float *x, const float *y, const float *z, uint16_t *out, size_t n, float r) {
    as_if_hypotf3_lt_array(x, y, z, out, n, r);
}

/* -------------------------------------------------------------------------
 * End-to-end AVX-512 verified spatial radius-query kernels (2D FP32 & FP64)
 * Same grid build + same scan order -> bit-for-bit identical CSR neighbor graph!
 * ------------------------------------------------------------------------- */
size_t avx512_spatial_2d_f32(
    const float *restrict x, const float *restrict y, size_t n,
    float min_x, float min_y, int gx_cnt, int gy_cnt,
    int32_t *restrict cell_head, int32_t *restrict cell_cnt,
    float *restrict sx, float *restrict sy, int32_t *restrict sidx,
    int32_t *restrict offsets, int32_t *restrict neighbors, size_t max_edges) {
    const float r = 0.05f;
    const float inv_r = 20.0f;
    const size_t ncells = (size_t)gx_cnt * (size_t)gy_cnt;
    for (size_t c = 0; c < ncells; c++) cell_cnt[c] = 0;
    for (size_t i = 0; i < n; i++) {
        int cx = (int)((x[i] - min_x) * inv_r);
        int cy = (int)((y[i] - min_y) * inv_r);
        if (cx < 0) cx = 0; else if (cx >= gx_cnt) cx = gx_cnt - 1;
        if (cy < 0) cy = 0; else if (cy >= gy_cnt) cy = gy_cnt - 1;
        cell_cnt[(size_t)cy * (size_t)gx_cnt + (size_t)cx]++;
    }
    int32_t acc = 0;
    for (size_t c = 0; c < ncells; c++) {
        cell_head[c] = acc;
        acc += cell_cnt[c];
        cell_cnt[c] = cell_head[c];
    }
    cell_head[ncells] = acc;
    for (size_t i = 0; i < n; i++) {
        int cx = (int)((x[i] - min_x) * inv_r);
        int cy = (int)((y[i] - min_y) * inv_r);
        if (cx < 0) cx = 0; else if (cx >= gx_cnt) cx = gx_cnt - 1;
        if (cy < 0) cy = 0; else if (cy >= gy_cnt) cy = gy_cnt - 1;
        int32_t dst = cell_cnt[(size_t)cy * (size_t)gx_cnt + (size_t)cx]++;
        sx[dst] = x[i];
        sy[dst] = y[i];
        sidx[dst] = (int32_t)i;
    }
    const as_if_hypotf_plan plan = as_if_hypotf_make_plan(r);
    const __m512i absmask = _mm512_set1_epi32(0x7fffffff);
    const __m512 vc = _mm512_set1_ps(plan.neg_cut);
    const __m512 ve = _mm512_set1_ps(plan.eps);
    const __m512 vz = _mm512_setzero_ps();
    size_t edges = 0;
    for (size_t i = 0; i < n; i++) {
        offsets[i] = (int32_t)edges;
        float px = x[i], py = y[i];
        __m512 vpx = _mm512_set1_ps(px);
        __m512 vpy = _mm512_set1_ps(py);
        int cx = (int)((px - min_x) * inv_r);
        int cy = (int)((py - min_y) * inv_r);
        if (cx < 0) cx = 0; else if (cx >= gx_cnt) cx = gx_cnt - 1;
        if (cy < 0) cy = 0; else if (cy >= gy_cnt) cy = gy_cnt - 1;
        int y0 = (cy > 0) ? cy - 1 : 0;
        int y1 = (cy + 1 < gy_cnt) ? cy + 1 : gy_cnt - 1;
        int x0 = (cx > 0) ? cx - 1 : 0;
        int x1 = (cx + 1 < gx_cnt) ? cx + 1 : gx_cnt - 1;
        for (int ny = y0; ny <= y1; ny++) {
            int32_t q = cell_head[(size_t)ny * (size_t)gx_cnt + (size_t)x0];
            int32_t end = cell_head[(size_t)ny * (size_t)gx_cnt + (size_t)x1 + 1];
            for (; q + 16 <= end; q += 16) {
                __m512 dx = _mm512_sub_ps(_mm512_loadu_ps(sx + q), vpx);
                __m512 dy = _mm512_sub_ps(_mm512_loadu_ps(sy + q), vpy);
                __m512 d = _mm512_fmadd_ps(dy, dy, _mm512_fmadd_ps(dx, dx, vc));
                __m512 ad = _mm512_castsi512_ps(_mm512_and_si512(_mm512_castps_si512(d), absmask));
                __mmask16 amb = _mm512_cmp_ps_mask(ad, ve, _CMP_LE_OQ);
                __mmask16 res = _mm512_cmp_ps_mask(d, vz, _CMP_LT_OQ);
                if (__builtin_expect(amb != 0, 0)) {
                    uint32_t m = (uint32_t)amb;
                    while (m) {
                        unsigned lane = (unsigned)__builtin_ctz(m);
                        if (as_if_hypotf_lt_exact(sx[q + (int32_t)lane] - px,
                                                  sy[q + (int32_t)lane] - py, r))
                            res |= (__mmask16)(1u << lane);
                        else
                            res &= (__mmask16)~(1u << lane);
                        m &= m - 1u;
                    }
                }
                if (res) {
                    size_t cnt = (size_t)__builtin_popcount((uint32_t)res);
                    if (__builtin_expect(edges + 16 <= max_edges, 1)) {
                        __m512i vidx = _mm512_loadu_si512(sidx + q);
                        _mm512_mask_compressstoreu_epi32(neighbors + edges, res, vidx);
                        edges += cnt;
                    } else {
                        uint32_t hits = (uint32_t)res;
                        while (hits) {
                            unsigned lane = (unsigned)__builtin_ctz(hits);
                            if (edges < max_edges) neighbors[edges] = sidx[q + (int32_t)lane];
                            edges++;
                            hits &= hits - 1u;
                        }
                    }
                }
            }
            for (; q < end; q++) {
                if (as_if_hypotf_lt_exact(sx[q] - px, sy[q] - py, r)) {
                    if (edges < max_edges) neighbors[edges] = sidx[q];
                    edges++;
                }
            }
        }
    }
    offsets[n] = (int32_t)edges;
    return edges;
}

size_t avx512_spatial_2d_f64(
    const double *restrict x, const double *restrict y, size_t n,
    double min_x, double min_y, int gx_cnt, int gy_cnt,
    int32_t *restrict cell_head, int32_t *restrict cell_cnt,
    double *restrict sx, double *restrict sy, int32_t *restrict sidx,
    int32_t *restrict offsets, int32_t *restrict neighbors, size_t max_edges) {
    const double r = 0.05;
    const double inv_r = 20.0;
    const size_t ncells = (size_t)gx_cnt * (size_t)gy_cnt;
    for (size_t c = 0; c < ncells; c++) cell_cnt[c] = 0;
    for (size_t i = 0; i < n; i++) {
        int cx = (int)((x[i] - min_x) * inv_r);
        int cy = (int)((y[i] - min_y) * inv_r);
        if (cx < 0) cx = 0; else if (cx >= gx_cnt) cx = gx_cnt - 1;
        if (cy < 0) cy = 0; else if (cy >= gy_cnt) cy = gy_cnt - 1;
        cell_cnt[(size_t)cy * (size_t)gx_cnt + (size_t)cx]++;
    }
    int32_t acc = 0;
    for (size_t c = 0; c < ncells; c++) {
        cell_head[c] = acc;
        acc += cell_cnt[c];
        cell_cnt[c] = cell_head[c];
    }
    cell_head[ncells] = acc;
    for (size_t i = 0; i < n; i++) {
        int cx = (int)((x[i] - min_x) * inv_r);
        int cy = (int)((y[i] - min_y) * inv_r);
        if (cx < 0) cx = 0; else if (cx >= gx_cnt) cx = gx_cnt - 1;
        if (cy < 0) cy = 0; else if (cy >= gy_cnt) cy = gy_cnt - 1;
        int32_t dst = cell_cnt[(size_t)cy * (size_t)gx_cnt + (size_t)cx]++;
        sx[dst] = x[i];
        sy[dst] = y[i];
        sidx[dst] = (int32_t)i;
    }
    const as_if_hypot_plan plan = as_if_hypot_make_plan(r);
    const __m512i absmask = _mm512_set1_epi64(0x7fffffffffffffffLL);
    const __m512d vc = _mm512_set1_pd(plan.neg_cut);
    const __m512d ve = _mm512_set1_pd(plan.eps);
    const __m512d vz = _mm512_setzero_pd();
    size_t edges = 0;
    for (size_t i = 0; i < n; i++) {
        offsets[i] = (int32_t)edges;
        double px = x[i], py = y[i];
        __m512d vpx = _mm512_set1_pd(px);
        __m512d vpy = _mm512_set1_pd(py);
        int cx = (int)((px - min_x) * inv_r);
        int cy = (int)((py - min_y) * inv_r);
        if (cx < 0) cx = 0; else if (cx >= gx_cnt) cx = gx_cnt - 1;
        if (cy < 0) cy = 0; else if (cy >= gy_cnt) cy = gy_cnt - 1;
        int y0 = (cy > 0) ? cy - 1 : 0;
        int y1 = (cy + 1 < gy_cnt) ? cy + 1 : gy_cnt - 1;
        int x0 = (cx > 0) ? cx - 1 : 0;
        int x1 = (cx + 1 < gx_cnt) ? cx + 1 : gx_cnt - 1;
        for (int ny = y0; ny <= y1; ny++) {
            int32_t q = cell_head[(size_t)ny * (size_t)gx_cnt + (size_t)x0];
            int32_t end = cell_head[(size_t)ny * (size_t)gx_cnt + (size_t)x1 + 1];
            for (; q + 8 <= end; q += 8) {
                __m512d dx = _mm512_sub_pd(_mm512_loadu_pd(sx + q), vpx);
                __m512d dy = _mm512_sub_pd(_mm512_loadu_pd(sy + q), vpy);
                __m512d d = _mm512_fmadd_pd(dy, dy, _mm512_fmadd_pd(dx, dx, vc));
                __m512d ad = _mm512_castsi512_pd(_mm512_and_si512(_mm512_castpd_si512(d), absmask));
                __mmask8 amb = _mm512_cmp_pd_mask(ad, ve, _CMP_LE_OQ);
                __mmask8 res = _mm512_cmp_pd_mask(d, vz, _CMP_LT_OQ);
                if (__builtin_expect(amb != 0, 0)) {
                    uint32_t m = (uint32_t)amb;
                    while (m) {
                        unsigned lane = (unsigned)__builtin_ctz(m);
                        if (as_if_hypot_lt_exact(sx[q + (int32_t)lane] - px,
                                                 sy[q + (int32_t)lane] - py, r))
                            res |= (__mmask8)(1u << lane);
                        else
                            res &= (__mmask8)~(1u << lane);
                        m &= m - 1u;
                    }
                }
                if (res) {
                    size_t cnt = (size_t)__builtin_popcount((uint32_t)res);
                    if (__builtin_expect(edges + 8 <= max_edges, 1)) {
                        __m256i vidx = _mm256_loadu_si256((const __m256i *)(sidx + q));
                        _mm256_mask_compressstoreu_epi32(neighbors + edges, res, vidx);
                        edges += cnt;
                    } else {
                        uint32_t hits = (uint32_t)res;
                        while (hits) {
                            unsigned lane = (unsigned)__builtin_ctz(hits);
                            if (edges < max_edges) neighbors[edges] = sidx[q + (int32_t)lane];
                            edges++;
                            hits &= hits - 1u;
                        }
                    }
                }
            }
            for (; q < end; q++) {
                if (as_if_hypot_lt_exact(sx[q] - px, sy[q] - py, r)) {
                    if (edges < max_edges) neighbors[edges] = sidx[q];
                    edges++;
                }
            }
        }
    }
    offsets[n] = (int32_t)edges;
    return edges;
}

/* End-to-end 3D AVX-512 verified spatial radius-query (3-FMA + vpcompressd). */
size_t avx512_spatial_3d_f32(
    const float *restrict x, const float *restrict y, const float *restrict z, size_t n,
    int gcnt,
    int32_t *restrict cell_head, int32_t *restrict cell_cnt,
    float *restrict sx, float *restrict sy, float *restrict sz, int32_t *restrict sidx,
    int32_t *restrict offsets, int32_t *restrict neighbors, size_t max_edges) {
    const float r = 0.125f;
    const float inv_r = 8.0f;
    const size_t ncells = (size_t)gcnt * (size_t)gcnt * (size_t)gcnt;
    for (size_t c = 0; c < ncells; c++) cell_cnt[c] = 0;
    for (size_t i = 0; i < n; i++) {
        int cx = (int)(x[i] * inv_r);
        int cy = (int)(y[i] * inv_r);
        int cz = (int)(z[i] * inv_r);
        if (cx < 0) cx = 0; else if (cx >= gcnt) cx = gcnt - 1;
        if (cy < 0) cy = 0; else if (cy >= gcnt) cy = gcnt - 1;
        if (cz < 0) cz = 0; else if (cz >= gcnt) cz = gcnt - 1;
        cell_cnt[((size_t)cz * (size_t)gcnt + (size_t)cy) * (size_t)gcnt + (size_t)cx]++;
    }
    int32_t acc = 0;
    for (size_t c = 0; c < ncells; c++) {
        cell_head[c] = acc;
        acc += cell_cnt[c];
        cell_cnt[c] = cell_head[c];
    }
    cell_head[ncells] = acc;
    for (size_t i = 0; i < n; i++) {
        int cx = (int)(x[i] * inv_r);
        int cy = (int)(y[i] * inv_r);
        int cz = (int)(z[i] * inv_r);
        if (cx < 0) cx = 0; else if (cx >= gcnt) cx = gcnt - 1;
        if (cy < 0) cy = 0; else if (cy >= gcnt) cy = gcnt - 1;
        if (cz < 0) cz = 0; else if (cz >= gcnt) cz = gcnt - 1;
        int32_t dst = cell_cnt[((size_t)cz * (size_t)gcnt + (size_t)cy) * (size_t)gcnt + (size_t)cx]++;
        sx[dst] = x[i]; sy[dst] = y[i]; sz[dst] = z[i];
        sidx[dst] = (int32_t)i;
    }
    const as_if_hypotf_plan plan = as_if_hypotf_make_plan(r);
    const __m512i absmask = _mm512_set1_epi32(0x7fffffff);
    const __m512 vc = _mm512_set1_ps(plan.neg_cut);
    const __m512 ve = _mm512_set1_ps(plan.eps * 2.0f);
    const __m512 vz = _mm512_setzero_ps();
    size_t edges = 0;
    for (size_t i = 0; i < n; i++) {
        offsets[i] = (int32_t)edges;
        float px = x[i], py = y[i], pz = z[i];
        __m512 vpx = _mm512_set1_ps(px);
        __m512 vpy = _mm512_set1_ps(py);
        __m512 vpz = _mm512_set1_ps(pz);
        int cx = (int)(px * inv_r);
        int cy = (int)(py * inv_r);
        int cz = (int)(pz * inv_r);
        if (cx < 0) cx = 0; else if (cx >= gcnt) cx = gcnt - 1;
        if (cy < 0) cy = 0; else if (cy >= gcnt) cy = gcnt - 1;
        if (cz < 0) cz = 0; else if (cz >= gcnt) cz = gcnt - 1;
        int z0 = (cz > 0) ? cz - 1 : 0, z1 = (cz + 1 < gcnt) ? cz + 1 : gcnt - 1;
        int y0 = (cy > 0) ? cy - 1 : 0, y1 = (cy + 1 < gcnt) ? cy + 1 : gcnt - 1;
        int x0 = (cx > 0) ? cx - 1 : 0, x1 = (cx + 1 < gcnt) ? cx + 1 : gcnt - 1;
        for (int nz = z0; nz <= z1; nz++) {
            for (int ny = y0; ny <= y1; ny++) {
                size_t row = ((size_t)nz * (size_t)gcnt + (size_t)ny) * (size_t)gcnt;
                int32_t q = cell_head[row + (size_t)x0];
                int32_t end = cell_head[row + (size_t)x1 + 1];
                for (; q + 16 <= end; q += 16) {
                    __m512 dx = _mm512_sub_ps(_mm512_loadu_ps(sx + q), vpx);
                    __m512 dy = _mm512_sub_ps(_mm512_loadu_ps(sy + q), vpy);
                    __m512 dz = _mm512_sub_ps(_mm512_loadu_ps(sz + q), vpz);
                    __m512 t = _mm512_fmadd_ps(dx, dx, vc);
                    t = _mm512_fmadd_ps(dy, dy, t);
                    __m512 d = _mm512_fmadd_ps(dz, dz, t);
                    __m512 ad = _mm512_castsi512_ps(_mm512_and_si512(_mm512_castps_si512(d), absmask));
                    __mmask16 amb = _mm512_cmp_ps_mask(ad, ve, _CMP_LE_OQ);
                    __mmask16 res = _mm512_cmp_ps_mask(d, vz, _CMP_LT_OQ);
                    if (__builtin_expect(amb != 0, 0)) {
                        uint32_t m = (uint32_t)amb;
                        while (m) {
                            unsigned lane = (unsigned)__builtin_ctz(m);
                            int32_t idx = q + (int32_t)lane;
                            if (hypot3f(sx[idx] - px, sy[idx] - py, sz[idx] - pz) < r)
                                res |= (__mmask16)(1u << lane);
                            else
                                res &= (__mmask16)~(1u << lane);
                            m &= m - 1u;
                        }
                    }
                    if (res) {
                        size_t cnt = (size_t)__builtin_popcount((uint32_t)res);
                        if (__builtin_expect(edges + 16 <= max_edges, 1)) {
                            __m512i vidx = _mm512_loadu_si512(sidx + q);
                            _mm512_mask_compressstoreu_epi32(neighbors + edges, res, vidx);
                            edges += cnt;
                        } else {
                            uint32_t hits = (uint32_t)res;
                            while (hits) {
                                unsigned lane = (unsigned)__builtin_ctz(hits);
                                if (edges < max_edges) neighbors[edges] = sidx[q + (int32_t)lane];
                                edges++;
                                hits &= hits - 1u;
                            }
                        }
                    }
                }
                for (; q < end; q++) {
                    if (hypot3f(sx[q] - px, sy[q] - py, sz[q] - pz) < r) {
                        if (edges < max_edges) neighbors[edges] = sidx[q];
                        edges++;
                    }
                }
            }
        }
    }
    offsets[n] = (int32_t)edges;
    return edges;
}

size_t avx512_spatial_3d_f64(
    const double *restrict x, const double *restrict y, const double *restrict z, size_t n,
    int gcnt,
    int32_t *restrict cell_head, int32_t *restrict cell_cnt,
    double *restrict sx, double *restrict sy, double *restrict sz, int32_t *restrict sidx,
    int32_t *restrict offsets, int32_t *restrict neighbors, size_t max_edges) {
    const double r = 0.125;
    const double inv_r = 8.0;
    const size_t ncells = (size_t)gcnt * (size_t)gcnt * (size_t)gcnt;
    for (size_t c = 0; c < ncells; c++) cell_cnt[c] = 0;
    for (size_t i = 0; i < n; i++) {
        int cx = (int)(x[i] * inv_r);
        int cy = (int)(y[i] * inv_r);
        int cz = (int)(z[i] * inv_r);
        if (cx < 0) cx = 0; else if (cx >= gcnt) cx = gcnt - 1;
        if (cy < 0) cy = 0; else if (cy >= gcnt) cy = gcnt - 1;
        if (cz < 0) cz = 0; else if (cz >= gcnt) cz = gcnt - 1;
        cell_cnt[((size_t)cz * (size_t)gcnt + (size_t)cy) * (size_t)gcnt + (size_t)cx]++;
    }
    int32_t acc = 0;
    for (size_t c = 0; c < ncells; c++) {
        cell_head[c] = acc;
        acc += cell_cnt[c];
        cell_cnt[c] = cell_head[c];
    }
    cell_head[ncells] = acc;
    for (size_t i = 0; i < n; i++) {
        int cx = (int)(x[i] * inv_r);
        int cy = (int)(y[i] * inv_r);
        int cz = (int)(z[i] * inv_r);
        if (cx < 0) cx = 0; else if (cx >= gcnt) cx = gcnt - 1;
        if (cy < 0) cy = 0; else if (cy >= gcnt) cy = gcnt - 1;
        if (cz < 0) cz = 0; else if (cz >= gcnt) cz = gcnt - 1;
        int32_t dst = cell_cnt[((size_t)cz * (size_t)gcnt + (size_t)cy) * (size_t)gcnt + (size_t)cx]++;
        sx[dst] = x[i]; sy[dst] = y[i]; sz[dst] = z[i];
        sidx[dst] = (int32_t)i;
    }
    const as_if_hypot_plan plan = as_if_hypot_make_plan(r);
    const __m512i absmask = _mm512_set1_epi64(0x7fffffffffffffffLL);
    const __m512d vc = _mm512_set1_pd(plan.neg_cut);
    const __m512d ve = _mm512_set1_pd(plan.eps * 2.0);
    const __m512d vz = _mm512_setzero_pd();
    size_t edges = 0;
    for (size_t i = 0; i < n; i++) {
        offsets[i] = (int32_t)edges;
        double px = x[i], py = y[i], pz = z[i];
        __m512d vpx = _mm512_set1_pd(px);
        __m512d vpy = _mm512_set1_pd(py);
        __m512d vpz = _mm512_set1_pd(pz);
        int cx = (int)(px * inv_r);
        int cy = (int)(py * inv_r);
        int cz = (int)(pz * inv_r);
        if (cx < 0) cx = 0; else if (cx >= gcnt) cx = gcnt - 1;
        if (cy < 0) cy = 0; else if (cy >= gcnt) cy = gcnt - 1;
        if (cz < 0) cz = 0; else if (cz >= gcnt) cz = gcnt - 1;
        int z0 = (cz > 0) ? cz - 1 : 0, z1 = (cz + 1 < gcnt) ? cz + 1 : gcnt - 1;
        int y0 = (cy > 0) ? cy - 1 : 0, y1 = (cy + 1 < gcnt) ? cy + 1 : gcnt - 1;
        int x0 = (cx > 0) ? cx - 1 : 0, x1 = (cx + 1 < gcnt) ? cx + 1 : gcnt - 1;
        for (int nz = z0; nz <= z1; nz++) {
            for (int ny = y0; ny <= y1; ny++) {
                size_t row = ((size_t)nz * (size_t)gcnt + (size_t)ny) * (size_t)gcnt;
                int32_t q = cell_head[row + (size_t)x0];
                int32_t end = cell_head[row + (size_t)x1 + 1];
                for (; q + 8 <= end; q += 8) {
                    __m512d dx = _mm512_sub_pd(_mm512_loadu_pd(sx + q), vpx);
                    __m512d dy = _mm512_sub_pd(_mm512_loadu_pd(sy + q), vpy);
                    __m512d dz = _mm512_sub_pd(_mm512_loadu_pd(sz + q), vpz);
                    __m512d t = _mm512_fmadd_pd(dx, dx, vc);
                    t = _mm512_fmadd_pd(dy, dy, t);
                    __m512d d = _mm512_fmadd_pd(dz, dz, t);
                    __m512d ad = _mm512_castsi512_pd(_mm512_and_si512(_mm512_castpd_si512(d), absmask));
                    __mmask8 amb = _mm512_cmp_pd_mask(ad, ve, _CMP_LE_OQ);
                    __mmask8 res = _mm512_cmp_pd_mask(d, vz, _CMP_LT_OQ);
                    if (__builtin_expect(amb != 0, 0)) {
                        uint32_t m = (uint32_t)amb;
                        while (m) {
                            unsigned lane = (unsigned)__builtin_ctz(m);
                            int32_t idx = q + (int32_t)lane;
                            if (hypot3(sx[idx] - px, sy[idx] - py, sz[idx] - pz) < r)
                                res |= (__mmask8)(1u << lane);
                            else
                                res &= (__mmask8)~(1u << lane);
                            m &= m - 1u;
                        }
                    }
                    if (res) {
                        size_t cnt = (size_t)__builtin_popcount((uint32_t)res);
                        if (__builtin_expect(edges + 8 <= max_edges, 1)) {
                            __m256i vidx = _mm256_loadu_si256((const __m256i *)(sidx + q));
                            _mm256_mask_compressstoreu_epi32(neighbors + edges, res, vidx);
                            edges += cnt;
                        } else {
                            uint32_t hits = (uint32_t)res;
                            while (hits) {
                                unsigned lane = (unsigned)__builtin_ctz(hits);
                                if (edges < max_edges) neighbors[edges] = sidx[q + (int32_t)lane];
                                edges++;
                                hits &= hits - 1u;
                            }
                        }
                    }
                }
                for (; q < end; q++) {
                    if (hypot3(sx[q] - px, sy[q] - py, sz[q] - pz) < r) {
                        if (edges < max_edges) neighbors[edges] = sidx[q];
                        edges++;
                    }
                }
            }
        }
    }
    offsets[n] = (int32_t)edges;
    return edges;
}

/* -------------------------------------------------------------------------
 * Exported timing wrappers (each returns elapsed ns over `reps` runs)
 * ------------------------------------------------------------------------- */
uint64_t measure_f32_bits(int kind, const float *x, const float *y, uint16_t *out,
                          size_t n, float r, uint64_t *scratch, size_t reps) {
    check_mxcsr();
    void (*fn)(const float *, const float *, uint16_t *, size_t, float, uint64_t *) =
        (kind == 0) ? stock_hypotf_lt_bits_impl
                    : (kind == 1 ? asif_hypotf_lt_bits_impl : libmvec_hypotf_lt_bits_impl);
    uint64_t t0 = ns();
    for (size_t k = 0; k < reps; k++) {
        fn(x, y, out, n, r, scratch);
        __asm__ volatile("" : : "r"(out) : "memory");
    }
    uint64_t dt = ns() - t0;
    check_mxcsr();
    return dt;
}

uint64_t measure_f64_bits(int kind, const double *x, const double *y, uint8_t *out,
                          size_t n, double r, uint64_t *scratch, size_t reps) {
    check_mxcsr();
    void (*fn)(const double *, const double *, uint8_t *, size_t, double, uint64_t *) =
        (kind == 0) ? stock_hypot_lt_bits_impl
                    : (kind == 1 ? asif_hypot_lt_bits_impl : libmvec_hypot_lt_bits_impl);
    uint64_t t0 = ns();
    for (size_t k = 0; k < reps; k++) {
        fn(x, y, out, n, r, scratch);
        __asm__ volatile("" : : "r"(out) : "memory");
    }
    uint64_t dt = ns() - t0;
    check_mxcsr();
    return dt;
}

uint64_t measure_f32_llvm(int kind, const float *x, const float *y, uint8_t *out,
                          size_t n, size_t reps) {
    check_mxcsr();
    void (*fn)(const float *, const float *, uint8_t *, size_t) =
        (kind == 0) ? stock_llvm_hypotf_lt_1 : opt_llvm_hypotf_lt_1;
    uint64_t t0 = ns();
    for (size_t k = 0; k < reps; k++) {
        fn(x, y, out, n);
        __asm__ volatile("" : : "r"(out) : "memory");
    }
    uint64_t dt = ns() - t0;
    check_mxcsr();
    return dt;
}

uint64_t measure_f32_llvm_runtime(int kind, const float *x, const float *y, uint8_t *out,
                                  size_t n, float r, size_t reps) {
    check_mxcsr();
    void (*fn)(const float *, const float *, uint8_t *, size_t, float) =
        (kind == 0) ? stock_llvm_hypotf_lt_runtime : opt_llvm_hypotf_lt_runtime;
    uint64_t t0 = ns();
    for (size_t k = 0; k < reps; k++) {
        fn(x, y, out, n, r);
        __asm__ volatile("" : : "r"(out) : "memory");
    }
    uint64_t dt = ns() - t0;
    check_mxcsr();
    return dt;
}

uint64_t measure_f32_3d_llvm(int kind, const float *x, const float *y, const float *z,
                             uint8_t *out, size_t n, size_t reps) {
    check_mxcsr();
    void (*fn)(const float *, const float *, const float *, uint8_t *, size_t) =
        (kind == 0) ? stock_llvm_hypotf3_lt_1 : opt_llvm_hypotf3_lt_1;
    uint64_t t0 = ns();
    for (size_t k = 0; k < reps; k++) {
        fn(x, y, z, out, n);
        __asm__ volatile("" : : "r"(out) : "memory");
    }
    uint64_t dt = ns() - t0;
    check_mxcsr();
    return dt;
}

uint64_t measure_f64_llvm(int kind, const double *x, const double *y, uint8_t *out,
                          size_t n, size_t reps) {
    check_mxcsr();
    void (*fn)(const double *, const double *, uint8_t *, size_t) =
        (kind == 0) ? stock_llvm_hypot_lt_1 : opt_llvm_hypot_lt_1;
    uint64_t t0 = ns();
    for (size_t k = 0; k < reps; k++) {
        fn(x, y, out, n);
        __asm__ volatile("" : : "r"(out) : "memory");
    }
    uint64_t dt = ns() - t0;
    check_mxcsr();
    return dt;
}

uint64_t measure_f32_cr(int kind, const float *x, const float *y, float *out,
                        size_t n, size_t reps) {
    check_mxcsr();
    void (*fn)(const float *, const float *, float *, size_t) =
        (kind == 0) ? stock_hypotf_cr_impl
                    : (kind == 1 ? asif_hypotf_cr_impl
                                 : (kind == 2 ? libmvec_hypotf_val_impl : coremath_hypotf_cr_impl));
    uint64_t t0 = ns();
    for (size_t k = 0; k < reps; k++) {
        fn(x, y, out, n);
        __asm__ volatile("" : : "r"(out) : "memory");
    }
    uint64_t dt = ns() - t0;
    check_mxcsr();
    return dt;
}

uint64_t measure_f64_cr(int kind, const double *x, const double *y, double *out,
                        size_t n, size_t reps) {
    check_mxcsr();
    void (*fn)(const double *, const double *, double *, size_t) =
        (kind == 0) ? stock_hypot_cr_impl
                    : (kind == 1 ? asif_hypot_cr_impl
                                 : (kind == 2 ? libmvec_hypot_val_impl : coremath_hypot_cr_impl));
    uint64_t t0 = ns();
    for (size_t k = 0; k < reps; k++) {
        fn(x, y, out, n);
        __asm__ volatile("" : : "r"(out) : "memory");
    }
    uint64_t dt = ns() - t0;
    check_mxcsr();
    return dt;
}

uint64_t measure_f32_3d_bits(int kind, const float *x, const float *y, const float *z,
                             uint16_t *out, size_t n, float r, size_t reps) {
    check_mxcsr();
    void (*fn)(const float *, const float *, const float *, uint16_t *, size_t, float) =
        (kind == 0) ? stock_hypotf3_lt_bits_impl : asif_hypotf3_lt_bits_impl;
    uint64_t t0 = ns();
    for (size_t k = 0; k < reps; k++) {
        fn(x, y, z, out, n, r);
        __asm__ volatile("" : : "r"(out) : "memory");
    }
    uint64_t dt = ns() - t0;
    check_mxcsr();
    return dt;
}

uint64_t measure_spatial_f32(
    int kind, const float *x, const float *y, size_t n,
    int32_t *cell_head, int32_t *cell_cnt, float *sx, float *sy, int32_t *sidx,
    int32_t *offsets, int32_t *neighbors, size_t max_edges, size_t *out_edges, size_t reps) {
    check_mxcsr();
    size_t (*fn)(const float *, const float *, size_t, float, float, int, int,
                 int32_t *, int32_t *, float *, float *, int32_t *,
                 int32_t *, int32_t *, size_t) =
        (kind == 0) ? stock_spatial_2d_f32
                    : (kind == 1 ? opt_spatial_2d_f32 : avx512_spatial_2d_f32);
    size_t edges = 0;
    uint64_t t0 = ns();
    for (size_t k = 0; k < reps; k++) {
        edges = fn(x, y, n, 0.0f, 0.0f, 20, 20,
                   cell_head, cell_cnt, sx, sy, sidx, offsets, neighbors, max_edges);
        __asm__ volatile("" : : "r"(neighbors), "r"(offsets) : "memory");
    }
    uint64_t dt = ns() - t0;
    *out_edges = edges;
    check_mxcsr();
    return dt;
}

uint64_t measure_spatial_f64(
    int kind, const double *x, const double *y, size_t n,
    int32_t *cell_head, int32_t *cell_cnt, double *sx, double *sy, int32_t *sidx,
    int32_t *offsets, int32_t *neighbors, size_t max_edges, size_t *out_edges, size_t reps) {
    check_mxcsr();
    size_t (*fn)(const double *, const double *, size_t, double, double, int, int,
                 int32_t *, int32_t *, double *, double *, int32_t *,
                 int32_t *, int32_t *, size_t) =
        (kind == 0) ? stock_spatial_2d_f64
                    : (kind == 1 ? opt_spatial_2d_f64 : avx512_spatial_2d_f64);
    size_t edges = 0;
    uint64_t t0 = ns();
    for (size_t k = 0; k < reps; k++) {
        edges = fn(x, y, n, 0.0, 0.0, 20, 20,
                   cell_head, cell_cnt, sx, sy, sidx, offsets, neighbors, max_edges);
        __asm__ volatile("" : : "r"(neighbors), "r"(offsets) : "memory");
    }
    uint64_t dt = ns() - t0;
    *out_edges = edges;
    check_mxcsr();
    return dt;
}

uint64_t measure_spatial_3d_f32(
    int kind, const float *x, const float *y, const float *z, size_t n,
    int32_t *cell_head, int32_t *cell_cnt, float *sx, float *sy, float *sz, int32_t *sidx,
    int32_t *offsets, int32_t *neighbors, size_t max_edges, size_t *out_edges, size_t reps) {
    check_mxcsr();
    size_t (*fn)(const float *, const float *, const float *, size_t, int,
                 int32_t *, int32_t *, float *, float *, float *, int32_t *,
                 int32_t *, int32_t *, size_t) =
        (kind == 0) ? stock_spatial_3d_f32
                    : (kind == 1 ? opt_spatial_3d_f32 : avx512_spatial_3d_f32);
    size_t edges = 0;
    uint64_t t0 = ns();
    for (size_t k = 0; k < reps; k++) {
        edges = fn(x, y, z, n, 8, cell_head, cell_cnt, sx, sy, sz, sidx,
                   offsets, neighbors, max_edges);
        __asm__ volatile("" : : "r"(neighbors), "r"(offsets) : "memory");
    }
    uint64_t dt = ns() - t0;
    *out_edges = edges;
    check_mxcsr();
    return dt;
}

uint64_t measure_spatial_3d_f64(
    int kind, const double *x, const double *y, const double *z, size_t n,
    int32_t *cell_head, int32_t *cell_cnt, double *sx, double *sy, double *sz, int32_t *sidx,
    int32_t *offsets, int32_t *neighbors, size_t max_edges, size_t *out_edges, size_t reps) {
    check_mxcsr();
    size_t (*fn)(const double *, const double *, const double *, size_t, int,
                 int32_t *, int32_t *, double *, double *, double *, int32_t *,
                 int32_t *, int32_t *, size_t) =
        (kind == 0) ? stock_spatial_3d_f64
                    : (kind == 1 ? opt_spatial_3d_f64 : avx512_spatial_3d_f64);
    size_t edges = 0;
    uint64_t t0 = ns();
    for (size_t k = 0; k < reps; k++) {
        edges = fn(x, y, z, n, 8, cell_head, cell_cnt, sx, sy, sz, sidx,
                   offsets, neighbors, max_edges);
        __asm__ volatile("" : : "r"(neighbors), "r"(offsets) : "memory");
    }
    uint64_t dt = ns() - t0;
    *out_edges = edges;
    check_mxcsr();
    return dt;
}

int have_coremath(void) {
#ifdef HAVE_COREMATH
    return 1;
#else
    return 0;
#endif
}

/* Exact oracle reference helpers for verification before timing. */
void oracle_f32_bits(const float *x, const float *y, uint16_t *out, size_t n, float r) {
    size_t w = 0;
    for (size_t i = 0; i < n; i += 16, w++) {
        uint16_t m = 0;
        size_t lim = (i + 16 <= n) ? 16 : (n - i);
        for (size_t k = 0; k < lim; k++)
            if (as_if_hypotf_lt_exact(x[i + k], y[i + k], r)) m |= (uint16_t)(1u << k);
        out[w] = m;
    }
}

void oracle_f64_bits(const double *x, const double *y, uint8_t *out, size_t n, double r) {
    size_t w = 0;
    for (size_t i = 0; i < n; i += 8, w++) {
        uint8_t m = 0;
        size_t lim = (i + 8 <= n) ? 8 : (n - i);
        for (size_t k = 0; k < lim; k++)
            if (as_if_hypot_lt_exact(x[i + k], y[i + k], r)) m |= (uint8_t)(1u << k);
        out[w] = m;
    }
}

void oracle_f32_cr(const float *x, const float *y, float *out, size_t n) {
    for (size_t i = 0; i < n; i++) out[i] = as_if_hypotf_cr_scalar(x[i], y[i]);
}

void oracle_f64_cr(const double *x, const double *y, double *out, size_t n) {
    for (size_t i = 0; i < n; i++) out[i] = as_if_hypot_cr_scalar(x[i], y[i]);
}

void oracle_f32_3d_bits(const float *x, const float *y, const float *z, uint16_t *out, size_t n, float r) {
    size_t w = 0;
    for (size_t i = 0; i < n; i += 16, w++) {
        uint16_t m = 0;
        size_t lim = (i + 16 <= n) ? 16 : (n - i);
        for (size_t k = 0; k < lim; k++)
            if (as_if_hypotf3_lt_exact(x[i + k], y[i + k], z[i + k], r)) m |= (uint16_t)(1u << k);
        out[w] = m;
    }
}

/* Count exact rounding mismatches of libmvec vs exact RN-even (for transparent accuracy reporting). */
size_t count_libmvec_f32_errors(const float *x, const float *y, size_t n) {
    float *mv = malloc(n * sizeof(float));
    libmvec_hypotf_val_impl(x, y, mv, n);
    size_t errs = 0;
    for (size_t i = 0; i < n; i++)
        if (as_if_f32_bits(mv[i]) != as_if_f32_bits(as_if_hypotf_cr_scalar(x[i], y[i])))
            errs++;
    free(mv);
    return errs;
}

size_t count_libmvec_f64_errors(const double *x, const double *y, size_t n) {
    double *mv = malloc(n * sizeof(double));
    libmvec_hypot_val_impl(x, y, mv, n);
    size_t errs = 0;
    for (size_t i = 0; i < n; i++)
        if (as_if_f64_bits(mv[i]) != as_if_f64_bits(as_if_hypot_cr_scalar(x[i], y[i])))
            errs++;
    free(mv);
    return errs;
}
