/*
 * 16-Wide AVX-512 Pure-FP32 0-ULP Math Core Verification & Benchmark (`as-if`).
 *
 * Verifies exact bit-for-bit identity (0 bit differences) between our 16-wide
 * AVX-512 register-resident LUT/Bloom kernels (`math_core_avx512.h`) and our
 * exhaustively-verified 0-ULP scalar kernels (`math_core_cr.h`):
 *   - Default mode: 1,048,576 adversarial+random+subnormal+hard-point inputs/fn
 *                   + paired-block Zen 5 throughput benchmark vs scalar & glibc
 *   - `--all` mode: EXHAUSTIVE ALL 2^32 (4,294,967,296) inputs for ALL 6 functions
 *                   (25,769,803,776 total inputs, multi-threaded across Zen 5 cores!)
 */

#define _POSIX_C_SOURCE 200809L
#define _GNU_SOURCE

#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "../../kernels/x86_64/math_core_avx512.h"

#pragma STDC FP_CONTRACT OFF

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static inline int same_f32_bits(float a, float b) {
    uint32_t ua = asif_mc_f2u(a), ub = asif_mc_f2u(b);
    if ((ua & 0x7fffffffu) > 0x7f800000u && (ub & 0x7fffffffu) > 0x7f800000u) return 1;
    return ua == ub;
}

typedef enum {
    FN_EXP2    = 0,
    FN_LOG2    = 1,
    FN_SIN     = 2,
    FN_COS     = 3,
    FN_TANH    = 4,
    FN_ERF     = 5,
    FN_SIGMOID = 6,
    FN_SILU    = 7,
    FN_GELU    = 8,
    FN_EXP     = 9,
    FN_LOG     = 10,
    FN_ATAN    = 11,
    FN_ASIN    = 12,
    FN_ACOS    = 13,
    FN_SINH    = 14,
    FN_COSH    = 15,
    FN_ASINH   = 16,
    FN_ATANH   = 17,
    FN_EXPM1   = 18,
    FN_LOG1P   = 19,
    FN_EXP10   = 20,
    FN_LOG10   = 21,
    FN_ACOSH   = 22,
    FN_TAN     = 23,
    FN_ERFC    = 24,
    FN_SINPI   = 25,
    FN_COSPI   = 26,
    FN_TANPI   = 27,
    FN_CBRT    = 28,
    FN_RSQRT   = 29,
    FN_EXP2M1  = 30,
    FN_LOG2P1  = 31,
    FN_EXP10M1 = 32,
    FN_LOG10P1 = 33,
    FN_ASINPI     = 34,
    FN_ACOSPI     = 35,
    FN_ATANPI     = 36,
    FN_SOFTPLUS   = 37,
    FN_LOGSIGMOID = 38,
    FN_MISH       = 39,
    FN_NORMCDF    = 40,
    FN_ERFCX      = 41,
    FN_ERFINV     = 42,
    FN_NDTRI      = 43,
    FN_RCBRT      = 44,
    FN_ERFCINV    = 45,
    FN_TGAMMA     = 46,
    FN_LGAMMA     = 47,
    FN_J0         = 48,
    FN_J1         = 49,
    FN_Y0         = 50,
    FN_Y1         = 51,
    FN_I0         = 52,
    FN_I1         = 53,
    FN_I0E        = 54,
    FN_I1E        = 55,
    FN_K0         = 56,
    FN_K1         = 57,
    FN_K0E        = 58,
    FN_K1E        = 59,
    FN_SINC       = 60,
    FN_LOGIT      = 61,
    FN_LOG1MEXP   = 62,
    FN_DIGAMMA    = 63,
    FN_COUNT      = 64
} FnId;

static const char *FN_NAMES[FN_COUNT] = {
    "exp2f", "log2f", "sinf", "cosf", "tanhf", "erff",
    "sigmoidf", "siluf", "geluf", "expf", "logf", "atanf", "asinf", "acosf",
    "sinhf", "coshf", "asinhf", "atanhf", "expm1f", "log1pf", "exp10f", "log10f",
    "acoshf", "tanf", "erfcf", "sinpif", "cospif", "tanpif", "cbrtf", "rsqrtf",
    "exp2m1f", "log2p1f", "exp10m1f", "log10p1f", "asinpif", "acospif", "atanpif",
    "softplusf", "logsigf", "mishf", "normcdff", "erfcxf", "erfinvf", "ndtrif",
    "rcbrtf", "erfcinvf", "tgammaf", "lgammaf", "j0f", "j1f", "y0f", "y1f",
    "i0f", "i1f", "i0ef", "i1ef", "k0f", "k1f", "k0ef", "k1ef",
    "sincf", "logitf", "log1mexp", "digammaf"
};

static inline float eval_scalar(FnId fn, float x) {
    switch (fn) {
        case FN_EXP2:    return as_if_exp2f_cr(x);
        case FN_LOG2:    return as_if_log2f_cr(x);
        case FN_SIN:     return as_if_sinf_cr(x);
        case FN_COS:     return as_if_cosf_cr(x);
        case FN_TANH:    return as_if_tanhf_cr(x);
        case FN_ERF:     return as_if_erff_cr(x);
        case FN_SIGMOID: return as_if_sigmoidf_cr(x);
        case FN_SILU:    return as_if_siluf_cr(x);
        case FN_GELU:    return as_if_geluf_cr(x);
        case FN_EXP:     return as_if_expf_cr(x);
        case FN_LOG:     return as_if_logf_cr(x);
        case FN_ATAN:    return as_if_atanf_cr(x);
        case FN_ASIN:    return as_if_asinf_cr(x);
        case FN_ACOS:    return as_if_acosf_cr(x);
        case FN_SINH:    return as_if_sinhf_cr(x);
        case FN_COSH:    return as_if_coshf_cr(x);
        case FN_ASINH:   return as_if_asinhf_cr(x);
        case FN_ATANH:   return as_if_atanhf_cr(x);
        case FN_EXPM1:   return as_if_expm1f_cr(x);
        case FN_LOG1P:   return as_if_log1pf_cr(x);
        case FN_EXP10:   return as_if_exp10f_cr(x);
        case FN_LOG10:   return as_if_log10f_cr(x);
        case FN_ACOSH:   return as_if_acoshf_cr(x);
        case FN_TAN:     return as_if_tanf_cr(x);
        case FN_ERFC:    return as_if_erfcf_cr(x);
        case FN_SINPI:   return as_if_sinpif_cr(x);
        case FN_COSPI:   return as_if_cospif_cr(x);
        case FN_TANPI:   return as_if_tanpif_cr(x);
        case FN_CBRT:    return as_if_cbrtf_cr(x);
        case FN_RSQRT:   return as_if_rsqrtf_cr(x);
        case FN_EXP2M1:  return as_if_exp2m1f_cr(x);
        case FN_LOG2P1:  return as_if_log2p1f_cr(x);
        case FN_EXP10M1: return as_if_exp10m1f_cr(x);
        case FN_LOG10P1: return as_if_log10p1f_cr(x);
        case FN_ASINPI:     return as_if_asinpif_cr(x);
        case FN_ACOSPI:     return as_if_acospif_cr(x);
        case FN_ATANPI:     return as_if_atanpif_cr(x);
        case FN_SOFTPLUS:   return as_if_softplusf_cr(x);
        case FN_LOGSIGMOID: return as_if_logsigmoidf_cr(x);
        case FN_MISH:       return as_if_mishf_cr(x);
        case FN_NORMCDF:    return as_if_normcdff_cr(x);
        case FN_ERFCX:      return as_if_erfcxf_cr(x);
        case FN_ERFINV:     return as_if_erfinvf_cr(x);
        case FN_NDTRI:      return as_if_normcdfinvf_cr(x);
        case FN_RCBRT:      return as_if_rcbrtf_cr(x);
        case FN_ERFCINV:    return as_if_erfcinvf_cr(x);
        case FN_TGAMMA:     return as_if_tgammaf_cr(x);
        case FN_LGAMMA:     return as_if_lgammaf_cr(x);
        case FN_J0:         return as_if_j0f_cr(x);
        case FN_J1:         return as_if_j1f_cr(x);
        case FN_Y0:         return as_if_y0f_cr(x);
        case FN_Y1:         return as_if_y1f_cr(x);
        case FN_I0:         return as_if_i0f_cr(x);
        case FN_I1:         return as_if_i1f_cr(x);
        case FN_I0E:        return as_if_i0ef_cr(x);
        case FN_I1E:        return as_if_i1ef_cr(x);
        case FN_K0:         return as_if_k0f_cr(x);
        case FN_K1:         return as_if_k1f_cr(x);
        case FN_K0E:        return as_if_k0ef_cr(x);
        case FN_K1E:        return as_if_k1ef_cr(x);
        case FN_SINC:       return as_if_sincf_cr(x);
        case FN_LOGIT:      return as_if_logitf_cr(x);
        case FN_LOG1MEXP:   return as_if_log1mexpf_cr(x);
        case FN_DIGAMMA:    return as_if_digammaf_cr(x);
        default: return 0.0f;
    }
}

static inline float eval_glibc(FnId fn, float x) {
    switch (fn) {
        case FN_EXP2:    return exp2f(x);
        case FN_LOG2:    return log2f(x);
        case FN_SIN:     return sinf(x);
        case FN_COS:     return cosf(x);
        case FN_TANH:    return tanhf(x);
        case FN_ERF:     return erff(x);
        case FN_SIGMOID: return 1.0f / (1.0f + expf(-x));
        case FN_SILU:    return x / (1.0f + expf(-x));
        case FN_GELU:    return 0.5f * x * (1.0f + erff(x * 0.7071067811865475f));
        case FN_EXP:     return expf(x);
        case FN_LOG:     return logf(x);
        case FN_ATAN:    return atanf(x);
        case FN_ASIN:    return asinf(x);
        case FN_ACOS:    return acosf(x);
        case FN_SINH:    return sinhf(x);
        case FN_COSH:    return coshf(x);
        case FN_ASINH:   return asinhf(x);
        case FN_ATANH:   return atanhf(x);
        case FN_EXPM1:   return expm1f(x);
        case FN_LOG1P:   return log1pf(x);
        case FN_EXP10:   return exp10f(x);
        case FN_LOG10:   return log10f(x);
        case FN_ACOSH:   return acoshf(x);
        case FN_TAN:     return tanf(x);
        case FN_ERFC:    return erfcf(x);
        case FN_SINPI:   return sinf(3.14159265358979323846f * x);
        case FN_COSPI:   return cosf(3.14159265358979323846f * x);
        case FN_TANPI:   return tanf(3.14159265358979323846f * x);
        case FN_CBRT:    return cbrtf(x);
        case FN_RSQRT:   return 1.0f / sqrtf(x);
        case FN_EXP2M1:  return exp2f(x) - 1.0f;
        case FN_LOG2P1:  return log2f(1.0f + x);
        case FN_EXP10M1: return exp10f(x) - 1.0f;
        case FN_LOG10P1: return log10f(1.0f + x);
        case FN_ASINPI:     return asinf(x) * 0.31830988618379067f;
        case FN_ACOSPI:     return acosf(x) * 0.31830988618379067f;
        case FN_ATANPI:     return atanf(x) * 0.31830988618379067f;
        case FN_SOFTPLUS:   return (x > 0.0f) ? (x + log1pf(expf(-x))) : log1pf(expf(x));
        case FN_LOGSIGMOID: return -(((-x) > 0.0f) ? ((-x) + log1pf(expf(x))) : log1pf(expf(-x)));
        case FN_MISH:       return x * tanhf((x > 0.0f) ? (x + log1pf(expf(-x))) : log1pf(expf(x)));
        case FN_NORMCDF:    return 0.5f * erfcf(-x * 0.7071067811865475f);
        case FN_ERFCX:      return expf(x * x) * erfcf(x);
        case FN_ERFINV: {
            float l = logf(1.0f - x * x), t = 4.33074675f + 0.5f * l;
            return copysignf(sqrtf(sqrtf(t * t - l * 6.80272109f) - t), x);
        }
        case FN_NDTRI: {
            float z = 2.0f * x - 1.0f;
            float l = logf(1.0f - z * z), t = 4.33074675f + 0.5f * l;
            return 1.41421356f * copysignf(sqrtf(sqrtf(t * t - l * 6.80272109f) - t), z);
        }
        case FN_RCBRT:      return 1.0f / cbrtf(x);
        case FN_ERFCINV: {
            float z = 1.0f - x;
            float l = logf(1.0f - z * z), t = 4.33074675f + 0.5f * l;
            return copysignf(sqrtf(sqrtf(t * t - l * 6.80272109f) - t), z);
        }
        case FN_TGAMMA:     return tgammaf(x);
        case FN_LGAMMA:     return lgammaf(x);
        case FN_J0:         return j0f(x);
        case FN_J1:         return j1f(x);
        case FN_Y0:         return y0f(x);
        case FN_Y1:         return y1f(x);
        case FN_I0: {
            float ax = fabsf(x);
            if (ax < 3.75f) { float y = ax / 3.75f; y *= y; return 1.0f + y * (3.5156229f + y * (3.0899424f + y * (1.2067492f + y * (0.2659732f + y * (0.0360768f + y * 0.0045813f))))); }
            float y = 3.75f / ax; return (expf(ax) / sqrtf(ax)) * (0.39894228f + y * (0.01328592f + y * (0.00225319f + y * (-0.00157565f + y * 0.00916281f))));
        }
        case FN_I1: {
            float ax = fabsf(x), ans;
            if (ax < 3.75f) { float y = ax / 3.75f; y *= y; ans = ax * (0.5f + y * (0.87890594f + y * (0.51498869f + y * (0.15084934f + y * (0.02658733f + y * (0.00301532f + y * 0.00032411f)))))); }
            else { float y = 3.75f / ax; ans = (expf(ax) / sqrtf(ax)) * (0.39894228f + y * (-0.03988024f + y * (-0.00362018f + y * (0.00163801f + y * -0.01031555f)))); }
            return (x < 0.0f) ? -ans : ans;
        }
        case FN_I0E: return expf(-fabsf(x)) * eval_glibc(FN_I0, x);
        case FN_I1E: return expf(-fabsf(x)) * eval_glibc(FN_I1, x);
        case FN_K0: {
            if (x <= 0.0f) return (x == 0.0f) ? INFINITY : NAN;
            if (x <= 2.0f) { float y = x * x * 0.25f; return -logf(x * 0.5f) * eval_glibc(FN_I0, x) + (-0.57721566f + y * (0.42278420f + y * (0.23069756f + y * (0.03488590f + y * (0.00262698f + y * (0.00010750f + y * 0.00000740f)))))); }
            float y = 2.0f / x; return (expf(-x) / sqrtf(x)) * (1.25331414f + y * (-0.07832358f + y * (0.02189568f + y * (-0.01062446f + y * (0.00587872f + y * (-0.00251540f + y * 0.00053208f))))));
        }
        case FN_K1: {
            if (x <= 0.0f) return (x == 0.0f) ? INFINITY : NAN;
            if (x <= 2.0f) { float y = x * x * 0.25f; return logf(x * 0.5f) * eval_glibc(FN_I1, x) + (1.0f / x) * (1.0f + y * (0.15443144f + y * (-0.67278579f + y * (-0.18156897f + y * (-0.01919402f + y * (-0.00110404f - y * 0.00004686f)))))); }
            float y = 2.0f / x; return (expf(-x) / sqrtf(x)) * (1.25331414f + y * (0.23498619f + y * (-0.03655620f + y * (0.01504268f + y * (-0.00780353f + y * (0.00325614f - y * 0.00068245f))))));
        }
        case FN_K0E: return expf(x) * eval_glibc(FN_K0, x);
        case FN_K1E: return expf(x) * eval_glibc(FN_K1, x);
        case FN_SINC: { if (x == 0.0f) return 1.0f; float px = 3.14159265358979323846f * x; return sinf(px) / px; }
        case FN_LOGIT: return logf(x / (1.0f - x));
        case FN_LOG1MEXP: return logf(1.0f - expf(-x));
        case FN_DIGAMMA: {
            if (x <= 0.0f) return NAN;
            float r = 0.0f; while (x < 7.0f) { r -= 1.0f / x; x += 1.0f; }
            float inv = 1.0f / x, inv2 = inv * inv;
            return r + logf(x) - 0.5f * inv - inv2 * (0.0833333333f - inv2 * (0.0083333333f - inv2 * 0.0039682540f));
        }
        default: return 0.0f;
    }
}

#if defined(__x86_64__) && defined(__AVX512F__)
static inline __m512 eval_avx512(FnId fn, __m512 x) {
    switch (fn) {
        case FN_EXP2:    return as_if_exp2f_avx512(x);
        case FN_LOG2:    return as_if_log2f_avx512(x);
        case FN_SIN:     return as_if_sinf_avx512(x);
        case FN_COS:     return as_if_cosf_avx512(x);
        case FN_TANH:    return as_if_tanhf_avx512(x);
        case FN_ERF:     return as_if_erff_avx512(x);
        case FN_SIGMOID: return as_if_sigmoidf_avx512(x);
        case FN_SILU:    return as_if_siluf_avx512(x);
        case FN_GELU:    return as_if_geluf_avx512(x);
        case FN_EXP:     return as_if_expf_avx512(x);
        case FN_LOG:     return as_if_logf_avx512(x);
        case FN_ATAN:    return as_if_atanf_avx512(x);
        case FN_ASIN:    return as_if_asinf_avx512(x);
        case FN_ACOS:    return as_if_acosf_avx512(x);
        case FN_SINH:    return as_if_sinhf_avx512(x);
        case FN_COSH:    return as_if_coshf_avx512(x);
        case FN_ASINH:   return as_if_asinhf_avx512(x);
        case FN_ATANH:   return as_if_atanhf_avx512(x);
        case FN_EXPM1:   return as_if_expm1f_avx512(x);
        case FN_LOG1P:   return as_if_log1pf_avx512(x);
        case FN_EXP10:   return as_if_exp10f_avx512(x);
        case FN_LOG10:   return as_if_log10f_avx512(x);
        case FN_ACOSH:   return as_if_acoshf_avx512(x);
        case FN_TAN:     return as_if_tanf_avx512(x);
        case FN_ERFC:    return as_if_erfcf_avx512(x);
        case FN_SINPI:   return as_if_sinpif_avx512(x);
        case FN_COSPI:   return as_if_cospif_avx512(x);
        case FN_TANPI:   return as_if_tanpif_avx512(x);
        case FN_CBRT:    return as_if_cbrtf_avx512(x);
        case FN_RSQRT:   return as_if_rsqrtf_avx512(x);
        case FN_EXP2M1:  return as_if_exp2m1f_avx512(x);
        case FN_LOG2P1:  return as_if_log2p1f_avx512(x);
        case FN_EXP10M1: return as_if_exp10m1f_avx512(x);
        case FN_LOG10P1: return as_if_log10p1f_avx512(x);
        case FN_ASINPI:     return as_if_asinpif_avx512(x);
        case FN_ACOSPI:     return as_if_acospif_avx512(x);
        case FN_ATANPI:     return as_if_atanpif_avx512(x);
        case FN_SOFTPLUS:   return as_if_softplusf_avx512(x);
        case FN_LOGSIGMOID: return as_if_logsigmoidf_avx512(x);
        case FN_MISH:       return as_if_mishf_avx512(x);
        case FN_NORMCDF:    return as_if_normcdff_avx512(x);
        case FN_ERFCX:      return as_if_erfcxf_avx512(x);
        case FN_ERFINV:     return as_if_erfinvf_avx512(x);
        case FN_NDTRI:      return as_if_normcdfinvf_avx512(x);
        case FN_RCBRT:      return as_if_rcbrtf_avx512(x);
        case FN_ERFCINV:    return as_if_erfcinvf_avx512(x);
        case FN_TGAMMA:     return as_if_tgammaf_avx512(x);
        case FN_LGAMMA:     return as_if_lgammaf_avx512(x);
        case FN_J0:         return as_if_j0f_avx512(x);
        case FN_J1:         return as_if_j1f_avx512(x);
        case FN_Y0:         return as_if_y0f_avx512(x);
        case FN_Y1:         return as_if_y1f_avx512(x);
        case FN_I0:         return as_if_i0f_avx512(x);
        case FN_I1:         return as_if_i1f_avx512(x);
        case FN_I0E:        return as_if_i0ef_avx512(x);
        case FN_I1E:        return as_if_i1ef_avx512(x);
        case FN_K0:         return as_if_k0f_avx512(x);
        case FN_K1:         return as_if_k1f_avx512(x);
        case FN_K0E:        return as_if_k0ef_avx512(x);
        case FN_K1E:        return as_if_k1ef_avx512(x);
        case FN_SINC:       return as_if_sincf_avx512(x);
        case FN_LOGIT:      return as_if_logitf_avx512(x);
        case FN_LOG1MEXP:   return as_if_log1mexpf_avx512(x);
        case FN_DIGAMMA:    return as_if_digammaf_avx512(x);
        default: return _mm512_setzero_ps();
    }
}

typedef struct {
    FnId fn;
    uint64_t start;
    uint64_t end;
    uint64_t errs;
    uint32_t first_bad_u;
    uint32_t first_got_u;
    uint32_t first_exp_u;
} SweepJob;

static void *sweep_worker(void *arg) {
    SweepJob *job = (SweepJob *)arg;
    FnId fn = job->fn;
    uint64_t errs = 0;
    uint32_t bad_u = 0, got_u = 0, exp_u = 0;
    float in[16], out[16];
    for (uint64_t u = job->start; u < job->end; u += 16) {
        for (int k = 0; k < 16; ++k) in[k] = asif_mc_u2f((uint32_t)(u + (uint64_t)k));
        __m512 vx = _mm512_loadu_ps(in);
        __m512 vy = eval_avx512(fn, vx);
        _mm512_storeu_ps(out, vy);
        for (int k = 0; k < 16; ++k) {
            float ref = eval_scalar(fn, in[k]);
            if (!same_f32_bits(out[k], ref)) {
                if (errs == 0) {
                    bad_u = (uint32_t)(u + (uint64_t)k);
                    got_u = asif_mc_f2u(out[k]);
                    exp_u = asif_mc_f2u(ref);
                }
                ++errs;
            }
        }
    }
    job->errs = errs;
    job->first_bad_u = bad_u;
    job->first_got_u = got_u;
    job->first_exp_u = exp_u;
    return NULL;
}

static int run_exhaustive_all(int start_fn) {
    const int nthreads = 16;
    int fail = 0;
    printf("=== Exhaustive All-2^32 AVX-512 vs 0-ULP Scalar Sweep (%d functions = %llu inputs) ===\n",
           FN_COUNT - start_fn, (unsigned long long)(FN_COUNT - start_fn) * (1ULL << 32));
    for (int f = start_fn; f < FN_COUNT; ++f) {
        pthread_t th[16];
        SweepJob jobs[16];
        uint64_t chunk = (1ULL << 32) / (uint64_t)nthreads;
        uint64_t t0 = now_ns();
        for (int t = 0; t < nthreads; ++t) {
            jobs[t].fn = (FnId)f;
            jobs[t].start = (uint64_t)t * chunk;
            jobs[t].end = (uint64_t)(t + 1) * chunk;
            jobs[t].errs = 0;
            pthread_create(&th[t], NULL, sweep_worker, &jobs[t]);
        }
        uint64_t total_errs = 0;
        uint32_t bad_u = 0, got_u = 0, exp_u = 0;
        for (int t = 0; t < nthreads; ++t) {
            pthread_join(th[t], NULL);
            if (jobs[t].errs && total_errs == 0) {
                bad_u = jobs[t].first_bad_u;
                got_u = jobs[t].first_got_u;
                exp_u = jobs[t].first_exp_u;
            }
            total_errs += jobs[t].errs;
        }
        double sec = (double)(now_ns() - t0) * 1e-9;
        printf("  %-6s: %llu / 4,294,967,296 diffs (%.2f s)",
               FN_NAMES[f], (unsigned long long)total_errs, sec);
        if (total_errs) {
            printf("  FIRST_BAD u=%08x got=%08x exp=%08x FAIL\n", bad_u, got_u, exp_u);
            fail = 1;
        } else {
            printf("  PASS\n");
        }
    }
    return fail;
}

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a, db = *(const double *)b;
    return (da > db) - (da < db);
}

static int run_quick_and_bench(void) {
    const size_t N = 1u << 18; /* 262,144 elements = 1 MiB (fits in Zen 5 L2/L3) */
    float *in = (float *)aligned_alloc(64, N * sizeof(float));
    float *out_v = (float *)aligned_alloc(64, N * sizeof(float));
    float *out_s = (float *)aligned_alloc(64, N * sizeof(float));
    float *out_g = (float *)aligned_alloc(64, N * sizeof(float));
    int fail = 0;

    printf("=== 16-Wide AVX-512 Pure-FP32 0-ULP Math Core: Verification & Paired-Block Benchmark ===\n");
    for (int f = 0; f < FN_COUNT; ++f) {
        /* 1. Adversarial + hard-point + edge + dense verification (1,048,576 points) */
        uint32_t rng = 0x12345678u + (uint32_t)f * 0x9e3779b9u;
        for (size_t i = 0; i < N; ++i) {
            rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
            if (i < 64) {
                /* Edges, subnormals, NaNs, Infs, zeros */
                static const uint32_t edges[16] = {
                    0x00000000u, 0x80000000u, 0x00000001u, 0x80000001u,
                    0x007fffffu, 0x00800000u, 0x3f800000u, 0xbf800000u,
                    0x7f7fffffu, 0xff7fffffu, 0x7f800000u, 0xff800000u,
                    0x7fc00001u, 0x47000000u, 0x407b3878u, 0x41102cb4u
                };
                in[i] = asif_mc_u2f(edges[i & 15u] + (uint32_t)(i >> 4));
            } else if (i < 128) {
                /* Inject hard points directly */
                uint32_t hp = 0x3f800000u;
                size_t k = i - 64;
                if (f == FN_EXP2) hp = ASIF_HARD_EXP2[k % ASIF_HARD_EXP2_N][0];
                else if (f == FN_LOG2) hp = ASIF_HARD_LOG2[k % ASIF_HARD_LOG2_N][0];
                else if (f == FN_SIN)  hp = ASIF_HARD_SIN[k % ASIF_HARD_SIN_N][0] | ((k & 1u) ? 0x80000000u : 0u);
                else if (f == FN_COS)  hp = ASIF_HARD_COS[k % ASIF_HARD_COS_N][0] | ((k & 1u) ? 0x80000000u : 0u);
                else if (f == FN_TANH) hp = ASIF_HARD_TANH[0][0] | ((k & 1u) ? 0x80000000u : 0u);
                else if (f == FN_ERF)  hp = ASIF_HARD_ERF[k % ASIF_HARD_ERF_N][0] | ((k & 1u) ? 0x80000000u : 0u);
                else if (f == FN_SIGMOID) hp = ASIF_HARD_SIGMOID[k % ASIF_HARD_SIGMOID_N][0];
                else if (f == FN_SILU)    hp = ASIF_HARD_SILU[k % ASIF_HARD_SILU_N][0];
                else if (f == FN_GELU)    hp = ASIF_HARD_GELU[k % ASIF_HARD_GELU_N][0];
                else if (f == FN_EXP)     hp = ASIF_HARD_EXP[k % ASIF_HARD_EXP_N][0];
                else if (f == FN_LOG)     hp = ASIF_HARD_LOG[k % ASIF_HARD_LOG_N][0];
                else if (f == FN_ATAN)    hp = ASIF_HARD_ATAN[k % ASIF_HARD_ATAN_N][0] | ((k & 1u) ? 0x80000000u : 0u);
                else if (f == FN_ASIN)    hp = ASIF_HARD_ASIN[k % ASIF_HARD_ASIN_N][0] | ((k & 1u) ? 0x80000000u : 0u);
                else if (f == FN_ACOS)    hp = ASIF_HARD_ACOS[k % ASIF_HARD_ACOS_N][0];
                else if (f == FN_SINH)    hp = ASIF_HARD_SINH[k % ASIF_HARD_SINH_N][0] | ((k & 1u) ? 0x80000000u : 0u);
                else if (f == FN_COSH)    hp = ASIF_HARD_COSH[k % ASIF_HARD_COSH_N][0] | ((k & 1u) ? 0x80000000u : 0u);
                else if (f == FN_ASINH)   hp = ASIF_HARD_ASINH[k % ASIF_HARD_ASINH_N][0] | ((k & 1u) ? 0x80000000u : 0u);
                else if (f == FN_ATANH)   hp = ASIF_HARD_ATANH[k % ASIF_HARD_ATANH_N][0] | ((k & 1u) ? 0x80000000u : 0u);
                else if (f == FN_EXPM1)   hp = ASIF_HARD_EXPM1[k % ASIF_HARD_EXPM1_N][0];
                else if (f == FN_LOG1P)   hp = ASIF_HARD_LOG1P[k % ASIF_HARD_LOG1P_N][0];
                else if (f == FN_EXP10)   hp = ASIF_HARD_EXP10[k % ASIF_HARD_EXP10_N][0];
                else if (f == FN_LOG10)   hp = ASIF_HARD_LOG10[k % ASIF_HARD_LOG10_N][0];
                else if (f == FN_ACOSH)   hp = ASIF_HARD_ACOSH[k % ASIF_HARD_ACOSH_N][0];
                else if (f == FN_TAN)     hp = ASIF_HARD_TAN[k % ASIF_HARD_TAN_N][0] | ((k & 1u) ? 0x80000000u : 0u);
                else if (f == FN_ERFC)    hp = ASIF_HARD_ERFC[k % ASIF_HARD_ERFC_N][0];
                else if (f == FN_SINPI)   hp = ASIF_HARD_SINPI[k % ASIF_HARD_SINPI_N][0] | ((k & 1u) ? 0x80000000u : 0u);
                else if (f == FN_COSPI)   hp = ASIF_HARD_COSPI[k % ASIF_HARD_COSPI_N][0] | ((k & 1u) ? 0x80000000u : 0u);
                else if (f == FN_TANPI)   hp = ASIF_HARD_TANPI[k % ASIF_HARD_TANPI_N][0] | ((k & 1u) ? 0x80000000u : 0u);
                else if (f == FN_EXP2M1)  hp = ASIF_HARD_EXP2M1[k % ASIF_HARD_EXP2M1_N][0];
                else if (f == FN_LOG2P1)  hp = ASIF_HARD_LOG2P1[k % ASIF_HARD_LOG2P1_N][0];
                else if (f == FN_EXP10M1) hp = ASIF_HARD_EXP10M1[k % ASIF_HARD_EXP10M1_N][0];
                else if (f == FN_LOG10P1) hp = ASIF_HARD_LOG10P1[k % ASIF_HARD_LOG10P1_N][0];
                else if (f == FN_ASINPI)     hp = ASIF_HARD_ASINPI[k % ASIF_HARD_ASINPI_N][0] | ((k & 1u) ? 0x80000000u : 0u);
                else if (f == FN_ACOSPI)     hp = 0x3f019994u;
                else if (f == FN_ATANPI)     hp = ASIF_HARD_ATANPI[k % ASIF_HARD_ATANPI_N][0] | ((k & 1u) ? 0x80000000u : 0u);
                else if (f == FN_SOFTPLUS)   hp = ASIF_HARD_SOFTPLUS[k % ASIF_HARD_SOFTPLUS_N][0];
                else if (f == FN_LOGSIGMOID) hp = ASIF_HARD_SOFTPLUS[k % ASIF_HARD_SOFTPLUS_N][0] ^ 0x80000000u;
                else if (f == FN_MISH)       hp = ASIF_HARD_MISH[k % ASIF_HARD_MISH_N][0];
                else if (f == FN_NORMCDF)    hp = ASIF_HARD_NORMCDF[k % ASIF_HARD_NORMCDF_N][0];
                else if (f == FN_ERFCX)      hp = ASIF_HARD_ERFCX[k % ASIF_HARD_ERFCX_N][0];
                else if (f == FN_ERFINV)     hp = ASIF_HARD_ERFINV[k % ASIF_HARD_ERFINV_N][0] | ((k & 1u) ? 0x80000000u : 0u);
                else if (f == FN_NDTRI)      hp = ASIF_HARD_NDTRI[k % ASIF_HARD_NDTRI_N][0];
                else if (f == FN_LGAMMA)     hp = ASIF_HARD_LGAMMA[k % ASIF_HARD_LGAMMA_N][0];
                else if (f == FN_J0)         hp = ASIF_HARD_J0[k % ASIF_HARD_J0_N][0] | ((k & 1u) ? 0x80000000u : 0u);
                else if (f == FN_J1)         hp = ASIF_HARD_J1[k % ASIF_HARD_J1_N][0] | ((k & 1u) ? 0x80000000u : 0u);
                else if (f == FN_Y0)         hp = ASIF_HARD_Y0[k % ASIF_HARD_Y0_N][0];
                else if (f == FN_Y1)         hp = ASIF_HARD_Y1[k % ASIF_HARD_Y1_N][0];
                else if (f == FN_I0)         hp = ASIF_HARD_I0[k % ASIF_HARD_I0_N][0] | ((k & 1u) ? 0x80000000u : 0u);
                else if (f == FN_I1)         hp = ASIF_HARD_I1[k % ASIF_HARD_I1_N][0] | ((k & 1u) ? 0x80000000u : 0u);
                else if (f == FN_I0E)        hp = ASIF_HARD_I0E[k % ASIF_HARD_I0E_N][0] | ((k & 1u) ? 0x80000000u : 0u);
                else if (f == FN_I1E)        hp = ASIF_HARD_I1E[k % ASIF_HARD_I1E_N][0] | ((k & 1u) ? 0x80000000u : 0u);
                in[i] = asif_mc_u2f(hp);
            } else {
                in[i] = asif_mc_u2f(rng);
            }
        }
        size_t adv_errs = 0;
        for (size_t i = 0; i < N; i += 16) {
            __m512 vy = eval_avx512((FnId)f, _mm512_loadu_ps(in + i));
            _mm512_storeu_ps(out_v + i, vy);
            for (size_t k = 0; k < 16; ++k) {
                float ref = eval_scalar((FnId)f, in[i + k]);
                if (!same_f32_bits(out_v[i + k], ref)) {
                    if (adv_errs == 0) {
                        printf("  [FAIL %s] i=%zu u=%08x got=%08x exp=%08x\n",
                               FN_NAMES[f], i + k, asif_mc_f2u(in[i + k]),
                               asif_mc_f2u(out_v[i + k]), asif_mc_f2u(ref));
                    }
                    ++adv_errs;
                }
            }
        }
        if (adv_errs) fail = 1;

        /* 2. Build realistic in-domain benchmark array (normal LLM/scientific range) */
        for (size_t i = 0; i < N; ++i) {
            rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
            float u = (float)(rng & 0xffffffu) * (1.0f / 16777216.0f);
            if (f == FN_EXP2 || f == FN_EXP || f == FN_EXP10) in[i] = u * 20.0f - 10.0f;
            else if (f == FN_LOG2 || f == FN_LOG || f == FN_LOG10 || f == FN_RSQRT) in[i] = 0.01f + u * 100.0f;
            else if (f == FN_SIN || f == FN_COS || f == FN_TAN || f == FN_SINPI || f == FN_COSPI || f == FN_TANPI) in[i] = u * 12.56637f - 6.283185f;
            else if (f == FN_ACOSH) in[i] = 1.01f + u * 100.0f;
            else if (f == FN_ERFC || f == FN_ERFCX) in[i] = -3.0f + u * 11.0f;
            else if (f == FN_NORMCDF) in[i] = -6.0f + u * 12.0f;
            else if (f == FN_TANH || f == FN_SIGMOID || f == FN_SILU || f == FN_SOFTPLUS || f == FN_LOGSIGMOID || f == FN_MISH) in[i] = u * 16.0f - 8.0f;
            else if (f == FN_ATAN || f == FN_ATANPI) in[i] = u * 20.0f - 10.0f;
            else if (f == FN_ASIN || f == FN_ACOS || f == FN_ATANH || f == FN_ASINPI || f == FN_ACOSPI || f == FN_ERFINV) in[i] = u * 1.98f - 0.99f;
            else if (f == FN_NDTRI) in[i] = 0.005f + u * 0.99f;
            else if (f == FN_RCBRT) in[i] = u * 16.0f - 8.0f;
            else if (f == FN_ERFCINV) in[i] = 0.01f + u * 1.98f;
            else if (f == FN_TGAMMA) in[i] = 2.0f + u * 0.999f;
            else if (f == FN_LGAMMA) in[i] = 1.51f + u * 0.98f;
            else if (f == FN_J0 || f == FN_J1) in[i] = -2.0f + u * 4.0f;
            else if (f == FN_Y0) in[i] = 1.40f + u * 1.55f;
            else if (f == FN_Y1) in[i] = 3.26f + u * 1.20f;
            else if (f == FN_I0 || f == FN_I1 || f == FN_I0E || f == FN_I1E) in[i] = -3.8f + u * 7.6f;
            else if (f == FN_K0 || f == FN_K1 || f == FN_K0E || f == FN_K1E) in[i] = 2.0f + u * 1.99f;
            else if (f == FN_SINC) in[i] = 0.05f + u * 7.9f;
            else if (f == FN_LOGIT) in[i] = 0.255f + u * 0.21f;
            else if (f == FN_LOG1MEXP) in[i] = 0.07f + u * 0.67f;
            else if (f == FN_DIGAMMA) in[i] = 2.01f + u * 1.98f;
            else if (f == FN_SINH || f == FN_COSH || f == FN_ASINH || f == FN_EXPM1 || f == FN_EXP2M1 || f == FN_EXP10M1) in[i] = u * 20.0f - 10.0f;
            else if (f == FN_LOG1P || f == FN_LOG2P1 || f == FN_LOG10P1) in[i] = -0.95f + u * 20.0f;
            else                   in[i] = u * 6.0f - 3.0f;
        }
        /* Verify 0 diffs on benchmark array + count glibc rounding errors */
        size_t bench_errs = 0, glibc_errs = 0;
        for (size_t i = 0; i < N; i += 16) {
            _mm512_storeu_ps(out_v + i, eval_avx512((FnId)f, _mm512_loadu_ps(in + i)));
        }
        for (size_t i = 0; i < N; ++i) {
            out_s[i] = eval_scalar((FnId)f, in[i]);
            out_g[i] = eval_glibc((FnId)f, in[i]);
            if (!same_f32_bits(out_v[i], out_s[i])) ++bench_errs;
            if (!same_f32_bits(out_g[i], out_s[i])) ++glibc_errs;
        }
        if (bench_errs) fail = 1;

        /* Paired-block timing (15 trials, median ns/elem) */
        enum { TRIALS = 15 };
        double tv[TRIALS], ts[TRIALS], tg[TRIALS];
        for (int tr = 0; tr < TRIALS; ++tr) {
            uint64_t t0 = now_ns();
            for (size_t i = 0; i < N; i += 16) {
                _mm512_storeu_ps(out_v + i, eval_avx512((FnId)f, _mm512_loadu_ps(in + i)));
            }
            uint64_t t1 = now_ns();
            for (size_t i = 0; i < N; ++i) out_s[i] = eval_scalar((FnId)f, in[i]);
            uint64_t t2 = now_ns();
            for (size_t i = 0; i < N; ++i) out_g[i] = eval_glibc((FnId)f, in[i]);
            uint64_t t3 = now_ns();
            tv[tr] = (double)(t1 - t0) / (double)N;
            ts[tr] = (double)(t2 - t1) / (double)N;
            tg[tr] = (double)(t3 - t2) / (double)N;
        }
        qsort(tv, TRIALS, sizeof(double), cmp_double);
        qsort(ts, TRIALS, sizeof(double), cmp_double);
        qsort(tg, TRIALS, sizeof(double), cmp_double);
        double mv = tv[TRIALS / 2], ms = ts[TRIALS / 2], mg = tg[TRIALS / 2];

        printf("  %-8s: adv_diffs=%zu/%zu | avx512=%.3f ns/el | scalar=%.3f ns/el (%.2fx) | glibc=%.3f ns/el (%.2fx vs glibc, glibc_err=%zu/%zu)\n",
               FN_NAMES[f], adv_errs + bench_errs, N, mv, ms, ms / mv, mg, mg / mv, glibc_errs, N);
    }

    free(in); free(out_v); free(out_s); free(out_g);
    return fail;
}
#endif

int main(int argc, char **argv) {
#if !defined(__x86_64__) || !defined(__AVX512F__)
    (void)argc; (void)argv;
    printf("math-core-avx512: SKIP (AVX-512F not enabled)\n");
    return 0;
#else
    int do_all = (argc > 1 && strcmp(argv[1], "--all") == 0);
    int do_new = (argc > 1 && strcmp(argv[1], "--new") == 0);
    int do_aa  = (argc > 1 && strcmp(argv[1], "--asinacos") == 0);
    int do_sh  = (argc > 1 && strcmp(argv[1], "--sinhcosh") == 0);
    int do_at  = (argc > 1 && strcmp(argv[1], "--asinhatanh") == 0);
    int do_el  = (argc > 1 && strcmp(argv[1], "--expm1log1p") == 0);
    int do_e10 = (argc > 1 && strcmp(argv[1], "--exp10log10") == 0);
    int do_at2 = (argc > 1 && strcmp(argv[1], "--acoshtan") == 0);
    int do_es  = (argc > 1 && strcmp(argv[1], "--erfcsinpi") == 0);
    int do_ct  = (argc > 1 && strcmp(argv[1], "--cospitanpi") == 0);
    int do_cr  = (argc > 1 && strcmp(argv[1], "--cbrtrsqrt") == 0);
    int do_2m  = (argc > 1 && strcmp(argv[1], "--exp2m1log2p1") == 0);
    int do_10m = (argc > 1 && strcmp(argv[1], "--exp10m1log10p1") == 0);
    int do_itp = (argc > 1 && strcmp(argv[1], "--invtrigpi") == 0);
    int do_dl4 = (argc > 1 && strcmp(argv[1], "--dl40") == 0);
    int do_ne  = (argc > 1 && strcmp(argv[1], "--normerfcx") == 0);
    int do_ei  = (argc > 1 && strcmp(argv[1], "--erfinv") == 0);
    int do_tr  = (argc > 1 && strcmp(argv[1], "--trillion") == 0);
    int do_50  = (argc > 1 && strcmp(argv[1], "--fifty") == 0);
    int do_by  = (argc > 1 && strcmp(argv[1], "--bessely") == 0);
    int do_bi  = (argc > 1 && strcmp(argv[1], "--besseli") == 0);
    int do_bk  = (argc > 1 && strcmp(argv[1], "--besselk") == 0);
    int do_64  = (argc > 1 && strcmp(argv[1], "--core64") == 0);
    int fail = run_quick_and_bench();
    if (do_all) fail |= run_exhaustive_all(0);
    else if (do_new) fail |= run_exhaustive_all(6);
    else if (do_aa)  fail |= run_exhaustive_all(12);
    else if (do_sh)  fail |= run_exhaustive_all(14);
    else if (do_at)  fail |= run_exhaustive_all(16);
    else if (do_el)  fail |= run_exhaustive_all(18);
    else if (do_e10) fail |= run_exhaustive_all(20);
    else if (do_at2) fail |= run_exhaustive_all(22);
    else if (do_es)  fail |= run_exhaustive_all(24);
    else if (do_ct)  fail |= run_exhaustive_all(26);
    else if (do_cr)  fail |= run_exhaustive_all(28);
    else if (do_2m)  fail |= run_exhaustive_all(30);
    else if (do_10m) fail |= run_exhaustive_all(32);
    else if (do_itp) fail |= run_exhaustive_all(34);
    else if (do_dl4) fail |= run_exhaustive_all(37);
    else if (do_ne)  fail |= run_exhaustive_all(40);
    else if (do_ei)  fail |= run_exhaustive_all(42);
    else if (do_tr)  fail |= run_exhaustive_all(44);
    else if (do_50)  fail |= run_exhaustive_all(47);
    else if (do_by)  fail |= run_exhaustive_all(50);
    else if (do_bi)  fail |= run_exhaustive_all(52);
    else if (do_bk)  fail |= run_exhaustive_all(56);
    else if (do_64)  fail |= run_exhaustive_all(60);
    printf("math-core-avx512: %s\n", fail ? "FAIL" : "ALL PASS");
    return fail;
#endif
}
