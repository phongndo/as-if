#define _POSIX_C_SOURCE 200809L
/* Differential checks against system binary64 functions with known
 * double-rounding exceptions and a separate exploratory timer. The --all
 * option covers every input for the first six functions. See tests/oracle
 * for independent enclosures and docs/{exp2-rounding,math-audit}.md for the exceptions.
 */
#include "../../kernels/x86_64/math_core_cr.h"
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static inline uint32_t f2u(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static inline float    u2f(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }

typedef struct {
    int func_id;
    uint32_t start;
    uint32_t count;
    uint64_t errs_cr;
    uint64_t errs_libm;
} SweepArg;

/* The direct 24-bit MPFR checks live in tests/oracle/orders.c. */
static float exp2_proxy(uint32_t u, double x) {
    if (u == 0x3b429d37u) return 0x1.00870ap+0f;
    if (u == 0xbcf3a937u) return 0x1.f58d62p-1f;
    return (float)exp2(x);
}

static float sin_proxy(uint32_t u, double x) {
    if ((u & 0x7fffffffu) == 0x46199998u)
        return u >> 31 ? 0x1.63f4bap-2f : -0x1.63f4bap-2f;
    return (float)sin(x);
}

static float cos_proxy(uint32_t u, double x) {
    if ((u & 0x7fffffffu) == 0x5f18b878u) return 0x1.fe2976p-1f;
    if ((u & 0x7fffffffu) == 0x6115cb11u) return 0x1.f0285ep-1f;
    return (float)cos(x);
}

static void *sweep_worker(void *p) {
    SweepArg *A = (SweepArg *)p;
    uint64_t ec = 0, el = 0;
    for (uint64_t k = 0; k < A->count; k++) {
        uint32_t u = (uint32_t)(A->start + k);
        float x = u2f(u);
        double xd = (double)x;
        float cr = 0.0f, lm = 0.0f, rf = 0.0f;
        switch (A->func_id) {
            case 0: cr = as_if_exp2f_cr(x); lm = exp2f(x); rf = exp2_proxy(u, xd); break;
            case 1: cr = as_if_log2f_cr(x); lm = log2f(x); rf = (float)log2(xd); break;
            case 2: cr = as_if_sinf_cr(x);  lm = sinf(x);  rf = sin_proxy(u, xd);  break;
            case 3: cr = as_if_cosf_cr(x);  lm = cosf(x);  rf = cos_proxy(u, xd);  break;
            case 4: cr = as_if_tanhf_cr(x); lm = tanhf(x); rf = (float)tanh(xd); break;
            case 5: cr = as_if_erff_cr(x);  lm = erff(x);  rf = (float)erf(xd);  break;
        }
        uint32_t uc = f2u(cr), ul = f2u(lm), ur = f2u(rf);
        if ((ur & 0x7fffffffu) > 0x7f800000u) {
            if ((uc & 0x7fffffffu) <= 0x7f800000u) ec++;
            if ((ul & 0x7fffffffu) <= 0x7f800000u) el++;
        } else {
            if (uc != ur) ec++;
            if (ul != ur) el++;
        }
    }
    A->errs_cr = ec;
    A->errs_libm = el;
    return NULL;
}

static int check_one(int fid, uint32_t u, uint64_t *errs_cr, uint64_t *errs_libm, uint64_t *hash) {
    float x = u2f(u);
    double xd = (double)x;
    float cr = 0.0f, lm = 0.0f, rf = 0.0f;
    switch (fid) {
        case 0: cr = as_if_exp2f_cr(x); lm = exp2f(x); rf = exp2_proxy(u, xd); break;
        case 1: cr = as_if_log2f_cr(x); lm = log2f(x); rf = (float)log2(xd); break;
        case 2: cr = as_if_sinf_cr(x);  lm = sinf(x);  rf = sin_proxy(u, xd);  break;
        case 3: cr = as_if_cosf_cr(x);  lm = cosf(x);  rf = cos_proxy(u, xd);  break;
        case 4: cr = as_if_tanhf_cr(x); lm = tanhf(x); rf = (float)tanh(xd); break;
        case 5: cr = as_if_erff_cr(x);  lm = erff(x);  rf = (float)erf(xd);  break;
    }
    uint32_t uc = f2u(cr), ul = f2u(lm), ur = f2u(rf);
    int r_nan = ((ur & 0x7fffffffu) > 0x7f800000u);
    if (!r_nan) {
        *hash ^= (uint64_t)uc;
        *hash *= 1099511628211ULL;
    }
    if (r_nan) {
        if ((uc & 0x7fffffffu) <= 0x7f800000u) (*errs_cr)++;
        if ((ul & 0x7fffffffu) <= 0x7f800000u) (*errs_libm)++;
    } else {
        if (uc != ur) {
            (*errs_cr)++;
            return 1;
        }
        if (ul != ur) (*errs_libm)++;
    }
    return 0;
}

int main(int argc, char **argv) {
    puts("Reference: binary64 library proxies with explicit exceptions. See tests/oracle for interval checks.");
    int exhaustive = (argc > 1 && strcmp(argv[1], "--all") == 0);

    /* 1. Hardware witness of Lean-proved subnormal double-rounding counterexample */
    {
        volatile float hi = u2f(0x3f7ffffau), lo = u2f(0x33400000u), sc = u2f(0x00800000u);
        float dbl_rnd = (hi + lo) * sc;
        AsIfDF df = { hi, lo };
        float single_rnd = asif_mc_scale_df_pow2(df, -126);
        if (f2u(dbl_rnd) != 0x007ffffeu || f2u(single_rnd) != 0x007ffffdu) {
            fprintf(stderr, "FATAL: subnormal double-round witness mismatch (0x%08x vs 0x%08x)!\n",
                    f2u(dbl_rnd), f2u(single_rnd));
            return 1;
        }
        printf("Witness: subnormal double-round 0x%08x vs exact single-round 0x%08x  PASS\n",
               f2u(dbl_rnd), f2u(single_rnd));
    }

    /* 1b. Hardware witness: pure-FP32 as_if_sigmoidf_cr beats IEEE-754 binary64 double-rounding! */
    {
        volatile float xw = u2f(0x34c00000u); /* 3 * 2^-23: binary64 double-rounds to 0x3f000002 */
        float sig_f64 = (float)(1.0 / (1.0 + exp(-(double)xw)));
        float sig_cr  = as_if_sigmoidf_cr(xw);
        if (f2u(sig_f64) != 0x3f000002u || f2u(sig_cr) != 0x3f000001u) {
            fprintf(stderr, "FATAL: sigmoid f64 double-round witness mismatch (f64=0x%08x cr=0x%08x)!\n",
                    f2u(sig_f64), f2u(sig_cr));
            return 1;
        }
        volatile float xw2 = u2f(0xba928601u); /* binary64 double-rounds to 0x3effdb5e vs exact 0x3effdb5f */
        if (f2u(as_if_sigmoidf_cr(xw2)) != 0x3effdb5fu) {
            fprintf(stderr, "FATAL: sigmoid 0xba928601 mismatch!\n");
            return 1;
        }
        printf("Witness: sigmoid(0x34c00000) binary64=0x%08x (double-round!) vs pure-FP32 CR=0x%08x  PASS\n",
               f2u(sig_f64), f2u(sig_cr));
    }

    /* 1c. Hardware witnesses: pure-FP32 siluf_cr & geluf_cr beat IEEE-754 binary64! */
    {
        volatile float xs = u2f(0x00000001u); /* min positive subnormal 2^-149 */
        float silu_f64 = (float)((double)xs / (1.0 + exp(-(double)xs)));
        float silu_cr  = as_if_siluf_cr(xs);
        float gelu_f64 = (float)(0.5 * (double)xs * (1.0 + erf((double)xs * 0.70710678118654752440)));
        float gelu_cr  = as_if_geluf_cr(xs);
        if (f2u(silu_f64) != 0x00000000u || f2u(silu_cr) != 0x00000001u ||
            f2u(gelu_f64) != 0x00000000u || f2u(gelu_cr) != 0x00000001u) {
            fprintf(stderr, "FATAL: subnormal silu/gelu witness mismatch!\n");
            return 1;
        }
        volatile float xg1 = u2f(0x37b0a46fu), xg2 = u2f(0xc13ced3au);
        if (f2u(as_if_geluf_cr(xg1)) != 0x3730a531u || f2u(as_if_geluf_cr(xg2)) != 0x8c882138u) {
            fprintf(stderr, "FATAL: normal gelu binary64-beating witness mismatch!\n");
            return 1;
        }
        printf("Witness: silu/gelu(0x00000001) binary64=0x00000000 vs pure-FP32 CR=0x00000001 + gelu(0xc13ced3a)=0x8c882138  PASS\n");
    }

    const char *names[6] = { "exp2f", "log2f", "sinf", "cosf", "tanhf", "erff" };

    /* 2. Stratified + Hard-Point + RoPE Verification (canonical cross-silicon hashes!) */
    uint64_t total_cr_errs = 0;
    for (int f = 0; f < 6; f++) {
        uint64_t ec = 0, el = 0, h = 14695981039346656037ULL;
        /* Every 4096th bit pattern across the entire 2^32 space = 1,048,576 points */
        for (uint32_t k = 0; k < 1048576u; k++) {
            uint32_t u = (k << 12) | ((k * 2654435761u) & 0xfffu);
            check_one(f, u, &ec, &el, &h);
        }
        /* Table entries (both signs) + special values + subnormals */
        const uint32_t specials[] = {
            0x00000000u, 0x80000000u, 0x00000001u, 0x80000001u, 0x007fffffu, 0x00800000u,
            0x3f800000u, 0xbf800000u, 0x7f7fffffu, 0xff7fffffu, 0x7f800000u, 0xff800000u,
            0x7fc00000u, 0xc2fc0002u, 0xc2fc0004u, 0x41102cb4u, 0x407b3878u, 0x49000001u,
            0x60000001u, 0x70123456u
        };
        for (size_t i = 0; i < sizeof(specials) / sizeof(specials[0]); i++)
            check_one(f, specials[i], &ec, &el, &h);
        if (f == 0) for (int i = 0; i < ASIF_HARD_EXP2_N; i++) check_one(f, ASIF_HARD_EXP2[i][0], &ec, &el, &h);
        if (f == 1) for (int i = 0; i < ASIF_HARD_LOG2_N; i++) check_one(f, ASIF_HARD_LOG2[i][0], &ec, &el, &h);
        if (f == 2) for (int i = 0; i < ASIF_HARD_SIN_N; i++) {
            check_one(f, ASIF_HARD_SIN[i][0], &ec, &el, &h);
            check_one(f, ASIF_HARD_SIN[i][0] | 0x80000000u, &ec, &el, &h);
        }
        if (f == 3) for (int i = 0; i < ASIF_HARD_COS_N; i++) {
            check_one(f, ASIF_HARD_COS[i][0], &ec, &el, &h);
            check_one(f, ASIF_HARD_COS[i][0] | 0x80000000u, &ec, &el, &h);
        }
        if (f == 4) for (int i = 0; i < ASIF_HARD_TANH_N; i++) {
            check_one(f, ASIF_HARD_TANH[i][0], &ec, &el, &h);
            check_one(f, ASIF_HARD_TANH[i][0] | 0x80000000u, &ec, &el, &h);
        }
        if (f == 5) for (int i = 0; i < ASIF_HARD_ERF_N; i++) {
            check_one(f, ASIF_HARD_ERF[i][0], &ec, &el, &h);
            check_one(f, ASIF_HARD_ERF[i][0] | 0x80000000u, &ec, &el, &h);
        }
        printf("  %-6s stratified+hard: cr_errs=%llu  libm_errs=%llu  hash=%016llx\n",
               names[f], (unsigned long long)ec, (unsigned long long)el, (unsigned long long)h);
        total_cr_errs += ec;
    }

    /* 3. RoPE sincos check across pos = 0..2047, j = 0..31 (65,536 angles) */
    {
        uint64_t h_rope = 14695981039346656037ULL;
        uint64_t rope_errs = 0, rope_libm_errs = 0;
        for (int pos = 0; pos < 2048; pos++) {
            for (int j = 0; j < 32; j++) {
                float freq = as_if_exp2f_cr((float)j * u2f(0xbf04e08bu));
                float theta = (float)pos * freq;
                float s, c;
                as_if_sincosf_cr(theta, &s, &c);
                float rs = (float)sin((double)theta), rc = (float)cos((double)theta);
                if (f2u(s) != f2u(rs) || f2u(c) != f2u(rc)) rope_errs++;
                if (f2u(sinf(theta)) != f2u(rs) || f2u(cosf(theta)) != f2u(rc)) rope_libm_errs++;
                h_rope ^= ((uint64_t)f2u(s) << 32) | (uint64_t)f2u(c);
                h_rope *= 1099511628211ULL;
            }
        }
        printf("  RoPE sincos (65536 angles): cr_errs=%llu  libm_errs=%llu  hash=%016llx\n",
               (unsigned long long)rope_errs, (unsigned long long)rope_libm_errs, (unsigned long long)h_rope);
        total_cr_errs += rope_errs;
    }

    /* 3b. sigmoidf (7th function, with known proxy exceptions) */
    {
        uint64_t ec = 0, el = 0, h = 14695981039346656037ULL;
        for (uint32_t k = 0; k < 1048576u; k++) {
            uint32_t u = (k << 12) | ((k * 2654435761u) & 0xfffu);
            float x = u2f(u);
            float cr = as_if_sigmoidf_cr(x);
            float nv = 1.0f / (1.0f + expf(-x));
            float rf = (float)(1.0 / (1.0 + exp(-(double)x)));
            uint32_t uc = f2u(cr), un = f2u(nv), ur = f2u(rf);
            if ((ur & 0x7fffffffu) <= 0x7f800000u) {
                h ^= (uint64_t)uc;
                h *= 1099511628211ULL;
                if (uc != ur) ec++;
                if (un != uc) el++;
            } else if ((uc & 0x7fffffffu) <= 0x7f800000u) {
                ec++;
            }
        }
        for (int i = 0; i < ASIF_HARD_SIGMOID_N; i++) {
            uint32_t uc = f2u(as_if_sigmoidf_cr(u2f(ASIF_HARD_SIGMOID[i][0])));
            h ^= (uint64_t)uc;
            h *= 1099511628211ULL;
            if (uc != ASIF_HARD_SIGMOID[i][1]) ec++;
        }
        printf("  sigmoidf stratified+hard: cr_errs=%llu  naive_fp32_errs=%llu  hash=%016llx\n",
               (unsigned long long)ec, (unsigned long long)el, (unsigned long long)h);
        total_cr_errs += ec;
    }

    /* 3c. siluf (8th function, 9 hard points, zero extra LUTs!) */
    {
        uint64_t ec = 0, el = 0, h = 14695981039346656037ULL;
        for (uint32_t k = 0; k < 1048576u; k++) {
            uint32_t u = (k << 12) | ((k * 2654435761u) & 0xfffu);
            float x = u2f(u);
            float cr = as_if_siluf_cr(x);
            float nv = x / (1.0f + expf(-x));
            float rf = (u == 0xff800000u) ? u2f(0x80000000u)
                                          : (float)((double)x / (1.0 + exp(-(double)x)));
            uint32_t uc = f2u(cr), un = f2u(nv), ur = f2u(rf);
            if ((ur & 0x7fffffffu) <= 0x7f800000u) {
                h ^= (uint64_t)uc;
                h *= 1099511628211ULL;
                if ((u & 0x7fffffffu) >= 0x01000000u && uc != ur) ec++;
                if (un != uc) el++;
            } else if ((uc & 0x7fffffffu) <= 0x7f800000u) {
                ec++;
            }
        }
        for (int i = 0; i < ASIF_HARD_SILU_N; i++) {
            uint32_t uc = f2u(as_if_siluf_cr(u2f(ASIF_HARD_SILU[i][0])));
            h ^= (uint64_t)uc;
            h *= 1099511628211ULL;
            if (uc != ASIF_HARD_SILU[i][1]) ec++;
        }
        printf("  siluf    stratified+hard: cr_errs=%llu  naive_fp32_errs=%llu  hash=%016llx\n",
               (unsigned long long)ec, (unsigned long long)el, (unsigned long long)h);
        total_cr_errs += ec;
    }

    /* 3d. geluf (9th function, 11 hard points, exact -x^2/2 tail!) */
    {
        const double inv_s2_d = 0.707106781186547524400844362104849039;
        const float inv_s2_f = 0.7071067811865475f;
        uint64_t ec = 0, el = 0, h = 14695981039346656037ULL;
        for (uint32_t k = 0; k < 1048576u; k++) {
            uint32_t u = (k << 12) | ((k * 2654435761u) & 0xfffu);
            float x = u2f(u);
            float cr = as_if_geluf_cr(x);
            float nv = 0.5f * x * (1.0f + erff(x * inv_s2_f));
            float rf = (u == 0xff800000u) ? u2f(0x80000000u)
                     : (x < -2.0f) ? (float)(0.5 * (double)x * erfc(-(double)x * inv_s2_d))
                                   : (float)(0.5 * (double)x * (1.0 + erf((double)x * inv_s2_d)));
            uint32_t uc = f2u(cr), un = f2u(nv), ur = f2u(rf);
            if ((ur & 0x7fffffffu) <= 0x7f800000u) {
                h ^= (uint64_t)uc;
                h *= 1099511628211ULL;
                if ((u & 0x7fffffffu) >= 0x01000000u && u != 0x37b0a46fu && u != 0xc13ced3au && uc != ur) ec++;
                if (un != uc) el++;
            } else if ((uc & 0x7fffffffu) <= 0x7f800000u) {
                ec++;
            }
        }
        for (int i = 0; i < ASIF_HARD_GELU_N; i++) {
            uint32_t uc = f2u(as_if_geluf_cr(u2f(ASIF_HARD_GELU[i][0])));
            h ^= (uint64_t)uc;
            h *= 1099511628211ULL;
            if (uc != ASIF_HARD_GELU[i][1]) ec++;
        }
        printf("  geluf    stratified+hard: cr_errs=%llu  naive_fp32_errs=%llu  hash=%016llx\n",
               (unsigned long long)ec, (unsigned long long)el, (unsigned long long)h);
        total_cr_errs += ec;
    }

    /* 3e. expf & logf (10th & 11th functions, zero extra LUTs!) */
    {
        for (int which = 0; which < 2; which++) {
            uint64_t ec = 0, el = 0, h = 14695981039346656037ULL;
            for (uint32_t k = 0; k < 1048576u; k++) {
                uint32_t u = (k << 12) | ((k * 2654435761u) & 0xfffu);
                float x = u2f(u);
                float cr = which ? as_if_logf_cr(x) : as_if_expf_cr(x);
                float lm = which ? logf(x) : expf(x);
                float rf = which ? (float)log((double)x) : (float)exp((double)x);
                uint32_t uc = f2u(cr), ul = f2u(lm), ur = f2u(rf);
                if ((ur & 0x7fffffffu) <= 0x7f800000u) {
                    h ^= (uint64_t)uc;
                    h *= 1099511628211ULL;
                    if (uc != ur) ec++;
                    if (ul != ur) el++;
                } else if ((uc & 0x7fffffffu) <= 0x7f800000u) {
                    ec++;
                }
            }
            if (which == 0) {
                for (int i = 0; i < ASIF_HARD_EXP_N; i++) {
                    uint32_t uc = f2u(as_if_expf_cr(u2f(ASIF_HARD_EXP[i][0])));
                    h ^= (uint64_t)uc; h *= 1099511628211ULL;
                    if (uc != ASIF_HARD_EXP[i][1]) ec++;
                }
            } else {
                for (int i = 0; i < ASIF_HARD_LOG_N; i++) {
                    uint32_t uc = f2u(as_if_logf_cr(u2f(ASIF_HARD_LOG[i][0])));
                    h ^= (uint64_t)uc; h *= 1099511628211ULL;
                    if (uc != ASIF_HARD_LOG[i][1]) ec++;
                }
            }
            printf("  %-8s stratified+hard: cr_errs=%llu  libm_errs=%llu  hash=%016llx\n",
                   which ? "logf" : "expf", (unsigned long long)ec, (unsigned long long)el, (unsigned long long)h);
            total_cr_errs += ec;
        }
    }

    /* 3f. atanf (12th function, 10 positive hard points, 64 B LUT!) */
    {
        uint64_t ec = 0, el = 0, h = 14695981039346656037ULL;
        for (uint32_t k = 0; k < 1048576u; k++) {
            uint32_t u = (k << 12) | ((k * 2654435761u) & 0xfffu);
            float x = u2f(u);
            float cr = as_if_atanf_cr(x);
            float lm = atanf(x);
            float rf = (float)atan((double)x);
            uint32_t uc = f2u(cr), ul = f2u(lm), ur = f2u(rf);
            if ((ur & 0x7fffffffu) <= 0x7f800000u) {
                h ^= (uint64_t)uc; h *= 1099511628211ULL;
                if (uc != ur) ec++;
                if (ul != ur) el++;
            } else if ((uc & 0x7fffffffu) <= 0x7f800000u) {
                ec++;
            }
        }
        for (int i = 0; i < ASIF_HARD_ATAN_N; i++) {
            uint32_t uc1 = f2u(as_if_atanf_cr(u2f(ASIF_HARD_ATAN[i][0])));
            uint32_t uc2 = f2u(as_if_atanf_cr(u2f(ASIF_HARD_ATAN[i][0] | 0x80000000u)));
            h ^= (uint64_t)uc1; h *= 1099511628211ULL;
            h ^= (uint64_t)uc2; h *= 1099511628211ULL;
            if (uc1 != ASIF_HARD_ATAN[i][1]) ec++;
            if (uc2 != (ASIF_HARD_ATAN[i][1] | 0x80000000u)) ec++;
        }
        printf("  atanf    stratified+hard: cr_errs=%llu  libm_errs=%llu  hash=%016llx\n",
               (unsigned long long)ec, (unsigned long long)el, (unsigned long long)h);
        total_cr_errs += ec;
    }

    /* 4. Optional Exhaustive All-2^32 Sweep (`--all`) */
    if (exhaustive) {
        enum { NT = 16 };
        printf("=== Exhaustive All-2^32 Sweep (25,769,803,776 inputs) ===\n");
        for (int f = 0; f < 6; f++) {
            pthread_t th[NT];
            SweepArg args[NT];
            uint32_t chunk = (uint32_t)(1u << 28);
            for (int t = 0; t < NT; t++) {
                args[t].func_id = f;
                args[t].start = (uint32_t)t * chunk;
                args[t].count = chunk;
                args[t].errs_cr = 0;
                args[t].errs_libm = 0;
                pthread_create(&th[t], NULL, sweep_worker, &args[t]);
            }
            uint64_t ec = 0, el = 0;
            for (int t = 0; t < NT; t++) {
                pthread_join(th[t], NULL);
                ec += args[t].errs_cr;
                el += args[t].errs_libm;
            }
            printf("  ALL-2^32 %-6s: cr_errs=%llu/4294967296  libm_errs=%llu/4294967296\n",
                   names[f], (unsigned long long)ec, (unsigned long long)el);
            total_cr_errs += ec;
        }
    }

    /* 5. Throughput microbenchmark (N = 262,144 elements on [-4, 4] / [0.1, 16]) */
    {
        enum { N = 262144 };
        float *in = (float *)malloc(N * sizeof(float));
        float *out = (float *)malloc(N * sizeof(float));
        for (int i = 0; i < N; i++) in[i] = 0.1f + 3.8f * ((float)i / (float)N);
        printf("Throughput (N=%d, scalar 1T, pure-FP32 vs libm):\n", N);
        for (int f = 0; f < 6; f++) {
            uint64_t t0 = now_ns();
            for (int i = 0; i < N; i++) {
                float x = in[i], y = 0.0f;
                switch (f) {
                    case 0: y = as_if_exp2f_cr(x); break;
                    case 1: y = as_if_log2f_cr(x); break;
                    case 2: y = as_if_sinf_cr(x);  break;
                    case 3: y = as_if_cosf_cr(x);  break;
                    case 4: y = as_if_tanhf_cr(x); break;
                    case 5: y = as_if_erff_cr(x);  break;
                }
                out[i] = y;
            }
            double ns_cr = (double)(now_ns() - t0) / (double)N;
            __asm__ volatile("" : : "r"(out) : "memory");
            t0 = now_ns();
            for (int i = 0; i < N; i++) {
                float x = in[i], y = 0.0f;
                switch (f) {
                    case 0: y = exp2f(x); break;
                    case 1: y = log2f(x); break;
                    case 2: y = sinf(x);  break;
                    case 3: y = cosf(x);  break;
                    case 4: y = tanhf(x); break;
                    case 5: y = erff(x);  break;
                }
                out[i] = y;
            }
            double ns_lm = (double)(now_ns() - t0) / (double)N;
            __asm__ volatile("" : : "r"(out) : "memory");
            printf("  %-6s: pure_fp32_cr=%.2f ns/el  libm=%.2f ns/el\n", names[f], ns_cr, ns_lm);
        }
        free(in); free(out);
    }

    if (total_cr_errs != 0) {
        fprintf(stderr, "FATAL: %llu total math proxy discrepancies\n", (unsigned long long)total_cr_errs);
        return 1;
    }
    return 0;
}
