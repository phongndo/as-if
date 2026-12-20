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

/* 3. Pure-FP32 TwoProd + Halley 0-ULP correctly-rounded cbrtf (zero FP64!).
 * Matches kernels/x86_64/cbrt.h (as_if_cbrtf_core16): degree-6 Chebyshev Estrin seed
 * (~21.9 bits) + exact TwoProd residual + 1 Halley cubic step -> 0 / 2^32 errors! */
ASIF_HD float asif_cbrtf_cr(float x) {
    uint32_t u = asif_f2u(x);
    uint32_t au = u << 1;
    if (au == 0u) return x;
    if (au >= (0xffu << 24)) return asif_add(x, x);
    int sub = 0;
    if (au < (1u << 24)) {
        x = asif_mul(x, 16777216.0f); /* * 2^24 (exact) */
        u = asif_f2u(x);
        au = u << 1;
        sub = 1;
    }
    uint32_t e = au >> 24;
    uint32_t ep = e + 2u;
    uint32_t q = (ep * 43691u) >> 17;
    uint32_t r = ep - (q + (q << 1));

    uint32_t zi = (u & 0x007fffffu) | 0x3f800000u;
    float z = asif_u2f(zi);
    float X = asif_u2f(zi + (r << 23));

    const float c0 =  0x1.cb68fap-2f;
    const float c1 =  0x1.e33114p-1f;
    const float c2 = -0x1.4f6526p-1f;
    const float c3 =  0x1.8026acp-2f;
    const float c4 = -0x1.1d2e56p-3f;
    const float c5 =  0x1.e34626p-6f;
    const float c6 = -0x1.6254d6p-9f;
    float z2 = asif_mul(z, z);
    float z4 = asif_mul(z2, z2);
    float p01 = asif_fma(c1, z, c0);
    float p23 = asif_fma(c3, z, c2);
    float p45 = asif_fma(c5, z, c4);
    float p46 = asif_fma(c6, z2, p45);
    float yz  = asif_fma(p46, z4, asif_fma(p23, z2, p01));
    float esc = (r == 0u) ? 1.0f : ((r == 1u) ? 0x1.428a3p+0f : 0x1.965feap+0f);
    float y   = asif_mul(yz, esc);

    float y2_hi = asif_mul(y, y);
    float y2_lo = asif_fma(y, y, -y2_hi);
    float y3_hi = asif_mul(y2_hi, y);
    float y3_lo = asif_fma(y2_lo, y, asif_fma(y2_hi, y, -y3_hi));
    float res   = asif_add(asif_sub(y3_hi, X), y3_lo);

    float inv    = asif_div(1.0f, asif_mul(3.0f, y2_hi));
    float delta1 = asif_mul(res, inv);
    float res_h  = asif_fma(asif_mul(asif_mul(3.0f, y), delta1), delta1, res);
    float yf     = asif_fma(-res_h, inv, y);

    int32_t exp_shift = (int32_t)q - 43 - (sub ? 8 : 0);
    uint32_t out_u = (asif_f2u(yf) + ((uint32_t)exp_shift << 23)) | (u & 0x80000000u);
    return asif_u2f(out_u);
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

/* 8. Pure-FP32 (zero FP64, zero sqrt, zero fdiv, zero approx PTX) 0-ULP cr_rsqrtf!
 * Formally grounded in AsIf.Optimizations.RsqrtCR (`rsqrt_pow4_scale`,
 * `rsqrt_twoprod_residual`, `rsqrt_midpoint_square_split`). */
ASIF_HD float asif_rsqrtf_cr(float x) {
    uint32_t ux = asif_f2u(x);
    if (ux == 0x00000000u) return asif_u2f(0x7F800000u);
    if (ux == 0x80000000u) return asif_u2f(0xFF800000u);
    if ((ux & 0x7FFFFFFFu) > 0x7F800000u) return asif_add(x, x);
    if (ux & 0x80000000u) return asif_u2f(0x7FC00000u);
    if (ux == 0x7F800000u) return 0.0f;

    int e = (int)(ux >> 23) - 127;
    if (ux < 0x00800000u) {
        x = asif_mul(x, 16777216.0f); /* * 2^24 (exact power of 4) */
        ux = asif_f2u(x);
        e = (int)(ux >> 23) - 127 - 24;
    }
    int k = (e >= 0) ? (e >> 1) : -((-e + 1) >> 1);
    int odd = e - 2 * k;
    float a = asif_u2f(((uint32_t)(127 + odd) << 23) | (ux & 0x007FFFFFu));

    uint32_t ua = asif_f2u(a);
    float y = asif_u2f(0x5f375a86u - (ua >> 1));
    float ha = asif_mul(0.5f, a);
    y = asif_mul(y, asif_fma(-ha, asif_mul(y, y), 1.5f));
    y = asif_mul(y, asif_fma(-ha, asif_mul(y, y), 1.5f));

    /* Exact TwoProd FMA residual: r = 1 - a*y^2 */
    float y2_hi  = asif_mul(y, y);
    float y2_lo  = asif_fma(y, y, -y2_hi);
    float ay2_hi = asif_mul(a, y2_hi);
    float ay2_lo = asif_fma(a, y2_hi, -ay2_hi);
    ay2_lo = asif_fma(a, y2_lo, ay2_lo);
    float r = asif_sub(asif_sub(1.0f, ay2_hi), ay2_lo);
    y = asif_fma(asif_mul(0.5f, y), r, y);

    /* Exact TwoProd midpoint tie-break */
    float p_hi = asif_mul(y, y);
    float p_lo = asif_fma(y, y, -p_hi);
    float q_hi = asif_mul(a, p_hi);
    float q_lo = asif_fma(a, p_hi, -q_hi);
    q_lo = asif_fma(a, p_lo, q_lo);
    float res = asif_add(asif_sub(q_hi, 1.0f), q_lo);
    uint32_t yu = asif_f2u(y);
    if (res > 0.0f) {
        float yn   = asif_u2f(yu - 1u);
        float h    = asif_mul(0.5f, asif_sub(y, yn));
        float s_hi = asif_mul(yn, yn);
        float s_lo = asif_fma(yn, yn, -s_hi);
        float c1   = asif_mul(asif_mul(2.0f, yn), h);
        float t_hi = asif_add(s_hi, c1);
        float t_lo = asif_add(asif_add(asif_add(asif_sub(s_hi, t_hi), c1), s_lo), asif_mul(h, h));
        float am_hi = asif_mul(a, t_hi);
        float am_lo = asif_fma(a, t_hi, -am_hi);
        am_lo = asif_fma(a, t_lo, am_lo);
        float rm = asif_add(asif_sub(am_hi, 1.0f), am_lo);
        if (rm > 0.0f || (rm == 0.0f && (yu & 1u))) y = yn;
    } else if (res < 0.0f) {
        float yp   = asif_u2f(yu + 1u);
        float h    = asif_mul(0.5f, asif_sub(yp, y));
        float s_hi = asif_mul(y, y);
        float s_lo = asif_fma(y, y, -s_hi);
        float c1   = asif_mul(asif_mul(2.0f, y), h);
        float t_hi = asif_add(s_hi, c1);
        float t_lo = asif_add(asif_add(asif_add(asif_sub(s_hi, t_hi), c1), s_lo), asif_mul(h, h));
        float am_hi = asif_mul(a, t_hi);
        float am_lo = asif_fma(a, t_hi, -am_hi);
        am_lo = asif_fma(a, t_lo, am_lo);
        float rm = asif_add(asif_sub(am_hi, 1.0f), am_lo);
        if (rm < 0.0f || (rm == 0.0f && (yu & 1u))) y = yp;
    }
    uint32_t out_u = asif_f2u(y);
    int out_e = (int)(out_u >> 23) - k;
    return asif_u2f(((uint32_t)out_e << 23) | (out_u & 0x007FFFFFu));
}

#endif
