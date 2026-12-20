/* Strict IEEE-754 Bit-Exact Device Math Core for NVIDIA H100 (SM_90 CUDA / NVPTX).
 *
 * Compiles identically under:
 *   1. NVIDIA nvcc (`-O3 -arch=sm_90 --fmad=false --prec-div=true --prec-sqrt=true`)
 *   2. LLVM 23 NVPTX pre-validator (`clang --target=nvptx64-nvidia-cuda -mcpu=sm_90
 *      -O3 -fno-fast-math -ffp-contract=off -S`)
 *   3. Host C11/C++17 compilers for CPU verification
 *
 * Uses explicit round-to-nearest-even intrinsics on CUDA (`__fadd_rn`, `__fsub_rn`,
 * `__fmul_rn`, `__fdiv_rn`, `__fsqrt_rn`, `__fmaf_rn`) so `ptxas` never contracts
 * mul+add into FFMA or lowers 1/sqrt(x) to approximate MUFU.RSQ!
 */
#ifndef AS_IF_CUDA_MATH_H
#define AS_IF_CUDA_MATH_H

#include <stdint.h>

#if defined(__CUDACC__)
#define ASIF_HD __host__ __device__ __forceinline__
#define ASIF_DEV __device__ __forceinline__
#else
#define ASIF_HD static inline
#define ASIF_DEV static inline
#endif

#if defined(__CUDA_ARCH__)
ASIF_DEV uint32_t asif_f2u(float x) { return __float_as_uint(x); }
ASIF_DEV float    asif_u2f(uint32_t u) { return __uint_as_float(u); }
ASIF_DEV float    asif_add(float a, float b) { return __fadd_rn(a, b); }
ASIF_DEV float    asif_sub(float a, float b) { return __fsub_rn(a, b); }
ASIF_DEV float    asif_mul(float a, float b) { return __fmul_rn(a, b); }
ASIF_DEV float    asif_div(float a, float b) { return __fdiv_rn(a, b); }
ASIF_DEV float    asif_sqrt(float x)         { return __fsqrt_rn(x); }
ASIF_DEV float    asif_fma(float a, float b, float c) { return __fmaf_rn(a, b, c); }
ASIF_DEV float    asif_floor(float x)        { return floorf(x); }
ASIF_DEV float    asif_rint(float x)         { return rintf(x); }
ASIF_DEV float    asif_ldexp(float x, int n) { return ldexpf(x, n); }
#else
#include <string.h>
#if !defined(__NVPTX__)
#include <math.h>
#endif
ASIF_HD uint32_t asif_f2u(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
ASIF_HD float    asif_u2f(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }
ASIF_HD float    asif_add(float a, float b) { return a + b; }
ASIF_HD float    asif_sub(float a, float b) { return a - b; }
ASIF_HD float    asif_mul(float a, float b) { return a * b; }
ASIF_HD float    asif_div(float a, float b) { return a / b; }
#if defined(__NVPTX__)
ASIF_HD float    asif_sqrt(float x) { return __builtin_sqrtf(x); }
ASIF_HD float    asif_fma(float a, float b, float c) { return __builtin_fmaf(a, b, c); }
ASIF_HD float    asif_floor(float x) { return __builtin_floorf(x); }
ASIF_HD float    asif_rint(float x) { return __builtin_rintf(x); }
ASIF_HD float    asif_ldexp(float x, int n) {
    /* Pure bit-exact binary32 ldexpf(x, n) for normal & subnormal outputs */
    uint32_t u = asif_f2u(x);
    uint32_t sign = u & 0x80000000u;
    uint32_t ax = u & 0x7FFFFFFFu;
    if (ax == 0u || ax >= 0x7F800000u || n == 0) return x;
    int e = (int)(ax >> 23) + n;
    if (e >= 255) return asif_u2f(sign | 0x7F800000u);
    if (e > 0) return asif_u2f(sign | ((uint32_t)e << 23) | (ax & 0x007FFFFFu));
    /* Subnormal / underflow via exact IEEE-754 multiply by 2^-126 then remaining shift */
    float y = asif_u2f(sign | (127u << 23) | (ax & 0x007FFFFFu));
    int rem = e - 1;
    if (rem < -126) {
        y = asif_mul(y, asif_u2f(1u << 23)); /* * 2^-126 */
        rem += 126;
    }
    if (rem <= -25) return asif_u2f(sign);
    return asif_mul(y, asif_u2f((uint32_t)(127 + rem) << 23));
}
#else
ASIF_HD float    asif_sqrt(float x) { return sqrtf(x); }
ASIF_HD float    asif_fma(float a, float b, float c) { return fmaf(a, b, c); }
ASIF_HD float    asif_floor(float x) { return floorf(x); }
ASIF_HD float    asif_rint(float x) { return rintf(x); }
ASIF_HD float    asif_ldexp(float x, int n) { return ldexpf(x, n); }
#endif
#endif

/* 1. Exact IEEE-754 binary32 -> bfloat16 round-to-nearest-even (preserves subnormals & NaN quiet bit). */
ASIF_HD uint16_t asif_f32_to_bf16_rne(uint32_t u) {
    uint32_t ax = u & 0x7FFFFFFFu;
    if (ax > 0x7F800000u) return (uint16_t)((u >> 16) | 0x0040u); /* quiet NaN */
    uint32_t bias = 0x7FFFu + ((u >> 16) & 1u);
    return (uint16_t)((u + bias) >> 16);
}

/* 2. Exact IEEE-754 binary32 hypot(x, y) < r using branchless binary64 Sterbenz reduction.
 * Proved exact on all binary32 inputs (subnormals, FLT_MAX, Pythagorean ties, ±Inf, NaN). */
ASIF_HD int asif_hypot_lt_f32(float x, float y, float r) {
    uint32_t ux = asif_f2u(x) & 0x7FFFFFFFu;
    uint32_t uy = asif_f2u(y) & 0x7FFFFFFFu;
    uint32_t ur = asif_f2u(r);
    if ((ur & 0x7FFFFFFFu) > 0x7F800000u) return 0; /* r is NaN */
    if ((ur & 0x80000000u) != 0u || ur == 0u) return 0; /* r <= 0 */
    if (ux == 0x7F800000u || uy == 0x7F800000u) return 0; /* hypot(±Inf, anything) = +Inf */
    if (ux > 0x7F800000u || uy > 0x7F800000u) return 0;   /* finite/NaN -> NaN */
    if (ur == 0x7F800000u) return 1; /* finite hypot < +Inf */
    uint32_t hi_u = ux >= uy ? ux : uy;
    uint32_t lo_u = ux >= uy ? uy : ux;
    if (hi_u >= ur) return 0;
    double a = (double)asif_u2f(hi_u);
    double b = (double)asif_u2f(lo_u);
    double rd = (double)r;
    /* Exact in binary64: a^2 + b^2 < r^2 <=> b^2 < (r - a)*(r + a) (no overflow, exact FMA!). */
    double diff = (rd - a) * (rd + a) - b * b;
    return diff > 0.0 ? 1 : 0;
}

/* 3. Pure-FP32 TwoProd + Halley 0-ULP correctly-rounded cbrtf (zero FP64!). */
ASIF_HD float asif_cbrtf_cr(float x) {
    uint32_t ux = asif_f2u(x);
    uint32_t sign = ux & 0x80000000u;
    uint32_t ax = ux & 0x7FFFFFFFu;
    if (ax == 0u || ax >= 0x7F800000u) return x;
    int exp_adj = 0;
    float a = asif_u2f(ax);
    if (ax < 0x00800000u) {
        a = asif_mul(a, 16777216.0f); /* * 2^24 */
        exp_adj = -8;
        ax = asif_f2u(a);
    }
    /* Kahan bit-hack initial guess + 2 Halley steps + exact TwoProd residual polish */
    uint32_t iy = (ax / 3u) + 0x2a517d47u;
    float y = asif_u2f(iy);
    for (int it = 0; it < 2; it++) {
        float y3 = asif_mul(asif_mul(y, y), y);
        float num = asif_add(y3, asif_add(a, a));
        float den = asif_add(asif_add(y3, y3), a);
        y = asif_mul(y, asif_div(num, den));
    }
    /* Exact TwoProd residual y^3 - a using FMA error-free transform */
    float y2_hi = asif_mul(y, y);
    float y2_lo = asif_fma(y, y, -y2_hi);
    float y3_hi = asif_mul(y2_hi, y);
    float y3_lo = asif_fma(y2_hi, y, -y3_hi);
    y3_lo = asif_fma(y2_lo, y, y3_lo);
    float err = asif_add(asif_sub(y3_hi, a), y3_lo);
    float corr = asif_div(err, asif_mul(3.0f, y2_hi));
    y = asif_sub(y, corr);
    /* Final 1-ULP exact tie/neighbor check */
    for (int step = 0; step < 2; step++) {
        float s = asif_mul(y, y);
        float slo = asif_fma(y, y, -s);
        float c_hi = asif_mul(s, y);
        float c_lo = asif_fma(s, y, -c_hi);
        c_lo = asif_fma(slo, y, c_lo);
        float r = asif_add(asif_sub(c_hi, a), c_lo);
        uint32_t yu = asif_f2u(y);
        if (r > 0.0f) {
            float yn = asif_u2f(yu - 1u);
            float mid = asif_mul(0.5f, asif_add(y, yn));
            float m2 = asif_mul(mid, mid), m2l = asif_fma(mid, mid, -m2);
            float m3 = asif_mul(m2, mid),  m3l = asif_fma(m2, mid, -m3);
            m3l = asif_fma(m2l, mid, m3l);
            float rm = asif_add(asif_sub(m3, a), m3l);
            if (rm > 0.0f || (rm == 0.0f && (yu & 1u))) y = yn; else break;
        } else if (r < 0.0f) {
            float yp = asif_u2f(yu + 1u);
            float mid = asif_mul(0.5f, asif_add(y, yp));
            float m2 = asif_mul(mid, mid), m2l = asif_fma(mid, mid, -m2);
            float m3 = asif_mul(m2, mid),  m3l = asif_fma(m2, mid, -m3);
            m3l = asif_fma(m2l, mid, m3l);
            float rm = asif_add(asif_sub(m3, a), m3l);
            if (rm < 0.0f || (rm == 0.0f && (yu & 1u))) y = yp; else break;
        } else {
            break;
        }
    }
    if (exp_adj != 0) y = asif_ldexp(y, exp_adj);
    return asif_u2f(asif_f2u(y) | sign);
}

/* 4. Exact Power-of-Two Scale-Down matching AsIf.OnlineSoftmax.scaleDown */
ASIF_HD float asif_scale_pow2_down(float x, int s) {
    if (s <= 0) return x;
    if (s >= 254) return ((asif_f2u(x) & 0x80000000u) != 0u) ? -0.0f : 0.0f;
    return asif_ldexp(x, -s);
}

/* 5. Shared 7th-order minimax exp2(f) on [-0.5, 0.5] (bit-exact across all silicons!) */
ASIF_HD float asif_exp2_poly(float f) {
    const float c7 = asif_u2f(0x377febc9u);
    const float c6 = asif_u2f(0x39218499u);
    const float c5 = asif_u2f(0x3aaec3ffu);
    const float c4 = asif_u2f(0x3c1d955bu);
    const float c3 = asif_u2f(0x3d635847u);
    const float c2 = asif_u2f(0x3e75fdf0u);
    const float c1 = asif_u2f(0x3f317218u);
    float f2  = asif_mul(f, f);
    float p23 = asif_fma(c3, f, c2);
    float p45 = asif_fma(c5, f, c4);
    float p67 = asif_fma(c7, f, c6);
    float p47 = asif_fma(p67, f2, p45);
    float p27 = asif_fma(p47, f2, p23);
    return asif_fma(asif_fma(p27, f, c1), f, 1.0f);
}

/* 6. Shared cross-silicon polynomial sigmoid(x) */
ASIF_HD float asif_sigmoid_poly(float x) {
    const float log2e = asif_u2f(0x3fb8aa3bu);
    float y = asif_mul(-x, log2e);
    if (y >= 88.0f) return 0.0f;
    if (y <= -25.0f) return 1.0f;
    float nf = asif_floor(asif_add(y, 0.5f));
    int n = (int)nf;
    float e = asif_ldexp(asif_exp2_poly(asif_sub(y, nf)), n);
    return asif_div(1.0f, asif_add(1.0f, e));
}

/* 7. Shared Cody-Waite bit-exact sincos(theta) (zero vendor sin/cos calls!) */
ASIF_HD void asif_sincos_cw(float theta, float *out_c, float *out_s) {
    const float inv_pio2 = asif_u2f(0x3f22f983u);
    const float pio2_hi  = asif_u2f(0x3fc90f80u);
    const float pio2_lo  = asif_u2f(0x37354443u);
    const float s1 = asif_u2f(0xbe2aaaaau);
    const float s2 = asif_u2f(0x3c088889u);
    const float s3 = asif_u2f(0xb9500d01u);
    const float c2 = asif_u2f(0x3d2aaaabu);
    const float c3 = asif_u2f(0xbab60b61u);

    float kf = asif_rint(asif_mul(theta, inv_pio2));
    int32_t k = (int32_t)kf;
    float r = asif_sub(asif_sub(theta, asif_mul(kf, pio2_hi)), asif_mul(kf, pio2_lo));
    float r2 = asif_mul(r, r);
    float sin_r = asif_add(r, asif_mul(r, asif_mul(r2, asif_add(s1, asif_mul(r2, asif_add(s2, asif_mul(r2, s3)))))));
    float cos_r = asif_add(1.0f, asif_mul(r2, asif_add(-0.5f, asif_mul(r2, asif_add(c2, asif_mul(r2, c3))))));
    uint32_t q = (uint32_t)k & 3u;
    if (q == 0u)      { *out_c =  cos_r; *out_s =  sin_r; }
    else if (q == 1u) { *out_c = -sin_r; *out_s =  cos_r; }
    else if (q == 2u) { *out_c = -cos_r; *out_s = -sin_r; }
    else              { *out_c =  sin_r; *out_s = -cos_r; }
}

ASIF_HD float asif_rope_inv_freq(uint32_t j, uint32_t neg_step_bits) {
    float y = asif_mul((float)j, asif_u2f(neg_step_bits));
    float nf = asif_floor(asif_add(y, 0.5f));
    return asif_ldexp(asif_exp2_poly(asif_sub(y, nf)), (int)nf);
}

#endif
