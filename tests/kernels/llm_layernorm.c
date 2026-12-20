#define _POSIX_C_SOURCE 200809L
/* Cross-silicon verification & benchmark for bit-exact 32-lane canonical LayerNorm & GroupNorm.
 * Compiles cleanly on both AMD Zen 5 (x86-64 AVX-512, calling Lean-proved ELF loops)
 * and Apple M5 Pro (ARM64 NEON). */
#include "../../kernels/x86_64/llm_layernorm.h"
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#ifdef __x86_64__
extern const unsigned char as_if_layernorm_sum32_loop_end[];
extern const unsigned char as_if_layernorm_var32_loop_end[];
#endif

#pragma STDC FP_CONTRACT OFF

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static uint32_t f32_bits(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }

static uint64_t fnv1a_f32(const float *a, size_t n) {
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < n; i++) {
        uint32_t u = f32_bits(a[i]);
        h ^= (uint64_t)u;
        h *= 1099511628211ULL;
    }
    return h;
}

static void gen_ln_data(float *x, float *gamma, float *beta, size_t d, float mean_shift) {
    for (size_t i = 0; i < d; i++) {
        uint32_t s = (uint32_t)((i * 2654435761u) ^ 0x517cc1b7u);
        s ^= s >> 13; s *= 1274126177u; s ^= s >> 16;
        float v = mean_shift + ((float)(s & 0xffffu) / 32768.0f - 1.0f) * 3.0f;
        if ((i & 127) == 7) v += 18.0f;
        x[i] = v;

        uint32_t sg = (uint32_t)((i * 2246822519u) ^ 0x9e3779b9u);
        sg ^= sg >> 15; sg *= 3266489917u; sg ^= sg >> 13;
        gamma[i] = 0.5f + ((float)(sg & 0xffffu) / 65536.0f) * 1.5f;

        uint32_t sb = (uint32_t)((i * 3266489917u) ^ 0x165667b1u);
        sb ^= sb >> 13; sb *= 2246822519u; sb ^= sb >> 16;
        beta[i] = ((float)(sb & 0xffffu) / 32768.0f - 1.0f) * 0.25f;
    }
}

/* Non-canonical baselines to measure real IEEE-754 drift & cancellation: */
static void layernorm_onepass_baseline(float *out, const float *x, const float *gamma,
                                       const float *beta, size_t d, float eps) {
    float sum = 0.0f, sum_sq = 0.0f;
    for (size_t i = 0; i < d; i++) {
        sum = sum + x[i];
        sum_sq = fmaf(x[i], x[i], sum_sq);
    }
    float inv_d = 1.0f / (float)d;
    float mu = sum * inv_d;
    float var = sum_sq * inv_d - mu * mu;
    if (var < 0.0f) var = 0.0f;
    float inv_std = 1.0f / sqrtf(var + eps);
    for (size_t i = 0; i < d; i++)
        out[i] = fmaf((x[i] - mu) * inv_std, gamma[i], beta[i]);
}

static void layernorm_seq2pass_baseline(float *out, const float *x, const float *gamma,
                                        const float *beta, size_t d, float eps) {
    float sum = 0.0f;
    for (size_t i = 0; i < d; i++) sum = sum + x[i];
    float inv_d = 1.0f / (float)d;
    float mu = sum * inv_d;
    float vsum = 0.0f;
    for (size_t i = 0; i < d; i++) {
        float diff = x[i] - mu;
        vsum = fmaf(diff, diff, vsum);
    }
    float inv_std = 1.0f / sqrtf(fmaf(vsum, inv_d, eps));
    for (size_t i = 0; i < d; i++)
        out[i] = fmaf((x[i] - mu) * inv_std, gamma[i], beta[i]);
}

static void layernorm_welford_baseline(float *out, const float *x, const float *gamma,
                                       const float *beta, size_t d, float eps) {
    float mean = 0.0f, m2 = 0.0f;
    for (size_t i = 0; i < d; i++) {
        float delta = x[i] - mean;
        mean = mean + delta / (float)(i + 1);
        float delta2 = x[i] - mean;
        m2 = fmaf(delta, delta2, m2);
    }
    float inv_std = 1.0f / sqrtf(fmaf(m2, 1.0f / (float)d, eps));
    for (size_t i = 0; i < d; i++)
        out[i] = fmaf((x[i] - mean) * inv_std, gamma[i], beta[i]);
}

static void diff_report(const char *label, const float *ref, const float *got, size_t n) {
    size_t diffs = 0;
    uint32_t max_ulp = 0;
    double max_abs = 0.0;
    for (size_t i = 0; i < n; i++) {
        uint32_t a = f32_bits(ref[i]), b = f32_bits(got[i]);
        if (a != b) {
            diffs++;
            uint32_t d = (a > b) ? (a - b) : (b - a);
            if (d > max_ulp) max_ulp = d;
            double ad = fabs((double)ref[i] - (double)got[i]);
            if (ad > max_abs) max_abs = ad;
        }
    }
    printf("  %-26s %5zu/%zu bit diffs  max_ulp=%u  max_abs=%.3e\n",
           label, diffs, n, max_ulp, max_abs);
}

static int cmp_d(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

static double median_d(double *v, int n) {
    qsort(v, (size_t)n, sizeof(double), cmp_d);
    return (n & 1) ? v[n / 2] : 0.5 * (v[n / 2 - 1] + v[n / 2]);
}

int main(int argc, char **argv) {
#ifdef __x86_64__
    if (argc == 3 && strcmp(argv[1], "--text") == 0) {
        const unsigned char *s = NULL, *e = NULL;
        if (strcmp(argv[2], "as_if_layernorm_sum32_loop") == 0) {
            s = (const unsigned char *)(uintptr_t)as_if_layernorm_sum32_loop;
            e = as_if_layernorm_sum32_loop_end;
        } else if (strcmp(argv[2], "as_if_layernorm_var32_loop") == 0) {
            s = (const unsigned char *)(uintptr_t)as_if_layernorm_var32_loop;
            e = as_if_layernorm_var32_loop_end;
        } else {
            return 2;
        }
        return fwrite(s, 1, (size_t)(e - s), stdout) == (size_t)(e - s) ? 0 : 1;
    }
#else
    (void)argc; (void)argv;
#endif

    /* 1. Hardware witness of Lean-proved catastrophic cancellation & variance-order theorems */
    {
        volatile float x0 = 4096.0f, x1 = 4097.0f;
        float mu = 0.5f * (x0 + x1);
        float ex2 = 0.5f * (x0 * x0 + x1 * x1);
        float var_1pass = ex2 - mu * mu;
        float d0 = x0 - mu, d1 = x1 - mu;
        float var_2pass = 0.5f * (d0 * d0 + d1 * d1);
        if (f32_bits(mu) != 0x45800400u || f32_bits(var_1pass) != 0x00000000u ||
            f32_bits(var_2pass) != 0x3e800000u) {
            fprintf(stderr, "FATAL: catastrophic cancellation witness mismatch!\n");
            return 1;
        }
        volatile float big = 16777216.0f, one = 1.0f;
        float fwd = (big + one) + one;
        float rev = big + (one + one);
        if (f32_bits(fwd) != 0x4b800000u || f32_bits(rev) != 0x4b800001u) {
            fprintf(stderr, "FATAL: variance order drift witness mismatch!\n");
            return 1;
        }
        printf("Witnesses: 1-pass E[x^2]-E[x]^2([4096,4097])=%.1f (exact 2-pass=%.2f) | "
               "order drift 0x%08x vs 0x%08x  PASS\n",
               (double)var_1pass, (double)var_2pass, f32_bits(fwd), f32_bits(rev));
    }

    /* 2. Canonical 32-lane LayerNorm (D=4096, eps=1e-5) + Batch Invariance (B=1..64) */
    enum { D = 4096, BATCH = 64 };
    const float eps = 1e-5f;
    float *x = NULL, *gamma = NULL, *beta = NULL;
    float *y_sc = NULL, *y_hw = NULL, *y_alt = NULL;
    if (posix_memalign((void **)&x, 64, D * sizeof(float)) ||
        posix_memalign((void **)&gamma, 64, D * sizeof(float)) ||
        posix_memalign((void **)&beta, 64, D * sizeof(float)) ||
        posix_memalign((void **)&y_sc, 64, D * sizeof(float)) ||
        posix_memalign((void **)&y_hw, 64, D * sizeof(float)) ||
        posix_memalign((void **)&y_alt, 64, D * sizeof(float))) return 1;

    gen_ln_data(x, gamma, beta, D, 0.0f);
    as_if_layernorm32_scalar_row(y_sc, x, gamma, beta, D, eps);
    as_if_layernorm32_row(y_hw, x, gamma, beta, D, eps);
    uint64_t h_ln_sc = fnv1a_f32(y_sc, D);
    uint64_t h_ln_hw = fnv1a_f32(y_hw, D);
    printf("LayerNorm (d=%d, eps=%.1e) canonical hash=%016llx\n",
           D, (double)eps, (unsigned long long)h_ln_sc);
    if (h_ln_sc != h_ln_hw || memcmp(y_sc, y_hw, D * sizeof(float)) != 0) {
        fprintf(stderr, "FATAL: LayerNorm HW diverged from canonical spec!\n");
        return 1;
    }
    diff_report("as_if_layernorm32 (HW)", y_sc, y_hw, D);

    /* Batch invariance B=1..64 */
    float *xb = NULL, *yb = NULL;
    if (posix_memalign((void **)&xb, 64, BATCH * D * sizeof(float)) ||
        posix_memalign((void **)&yb, 64, BATCH * D * sizeof(float))) return 1;
    for (int b = 0; b < BATCH; b++) {
        memcpy(xb + (size_t)b * D, x, D * sizeof(float));
        as_if_layernorm32_row(yb + (size_t)b * D, xb + (size_t)b * D, gamma, beta, D, eps);
        if (memcmp(yb + (size_t)b * D, y_sc, D * sizeof(float)) != 0) {
            fprintf(stderr, "FATAL: LayerNorm batch divergence at row %d!\n", b);
            return 1;
        }
    }
    printf("  batch-invariance B=1..%d    0/%d bit diffs (EXACT)\n", BATCH, BATCH * D);

    /* Divergence vs non-canonical baselines (centered activations) */
    layernorm_onepass_baseline(y_alt, x, gamma, beta, D, eps);
    diff_report("1-pass E[x^2]-E[x]^2", y_sc, y_alt, D);
    layernorm_seq2pass_baseline(y_alt, x, gamma, beta, D, eps);
    diff_report("2-pass seq-1 accum", y_sc, y_alt, D);
    layernorm_welford_baseline(y_alt, x, gamma, beta, D, eps);
    diff_report("Welford online", y_sc, y_alt, D);

    /* Shifted-mean cancellation stress test (mean ~ 4096.0f) */
    {
        float *xs = NULL, *ys_sc = NULL, *ys_hw = NULL, *ys_1p = NULL;
        if (posix_memalign((void **)&xs, 64, D * sizeof(float)) ||
            posix_memalign((void **)&ys_sc, 64, D * sizeof(float)) ||
            posix_memalign((void **)&ys_hw, 64, D * sizeof(float)) ||
            posix_memalign((void **)&ys_1p, 64, D * sizeof(float))) return 1;
        gen_ln_data(xs, gamma, beta, D, 4096.0f);
        as_if_layernorm32_scalar_row(ys_sc, xs, gamma, beta, D, eps);
        as_if_layernorm32_row(ys_hw, xs, gamma, beta, D, eps);
        if (memcmp(ys_sc, ys_hw, D * sizeof(float)) != 0) {
            fprintf(stderr, "FATAL: Shifted LayerNorm HW mismatch!\n");
            return 1;
        }
        layernorm_onepass_baseline(ys_1p, xs, gamma, beta, D, eps);
        printf("Shifted-mean stress (mu~4096) hash=%016llx\n",
               (unsigned long long)fnv1a_f32(ys_sc, D));
        diff_report("1-pass (mu~4096 cancel!)", ys_sc, ys_1p, D);
        free(xs); free(ys_sc); free(ys_hw); free(ys_1p);
    }

    /* 3. Canonical 32-lane GroupNorm (N=4, C=128, G=32, HW=64 -> 256 el/group) */
    {
        enum { GN_N = 4, GN_C = 128, GN_G = 32, GN_HW = 64, GN_SAMPLE = GN_C * GN_HW };
        float *gx = NULL, *gg = NULL, *gb = NULL, *gy_sc = NULL, *gy_hw = NULL;
        if (posix_memalign((void **)&gx, 64, GN_N * GN_SAMPLE * sizeof(float)) ||
            posix_memalign((void **)&gg, 64, GN_C * sizeof(float)) ||
            posix_memalign((void **)&gb, 64, GN_C * sizeof(float)) ||
            posix_memalign((void **)&gy_sc, 64, GN_N * GN_SAMPLE * sizeof(float)) ||
            posix_memalign((void **)&gy_hw, 64, GN_N * GN_SAMPLE * sizeof(float))) return 1;
        for (size_t n = 0; n < GN_N; n++) {
            float dummy_g[GN_SAMPLE], dummy_b[GN_SAMPLE];
            gen_ln_data(gx + n * GN_SAMPLE, dummy_g, dummy_b, GN_SAMPLE, (float)n * 17.5f);
            if (n == 0) {
                memcpy(gg, dummy_g, GN_C * sizeof(float));
                memcpy(gb, dummy_b, GN_C * sizeof(float));
            }
        }
        for (size_t n = 0; n < GN_N; n++) {
            as_if_groupnorm32_scalar_sample(gy_sc + n * GN_SAMPLE, gx + n * GN_SAMPLE,
                                            gg, gb, GN_C, GN_G, GN_HW, eps);
            as_if_groupnorm32_sample(gy_hw + n * GN_SAMPLE, gx + n * GN_SAMPLE,
                                     gg, gb, GN_C, GN_G, GN_HW, eps);
        }
        uint64_t h_gn_sc = fnv1a_f32(gy_sc, GN_N * GN_SAMPLE);
        uint64_t h_gn_hw = fnv1a_f32(gy_hw, GN_N * GN_SAMPLE);
        printf("GroupNorm (N=%d, C=%d, G=%d, HW=%d) canonical hash=%016llx\n",
               GN_N, GN_C, GN_G, GN_HW, (unsigned long long)h_gn_sc);
        if (h_gn_sc != h_gn_hw || memcmp(gy_sc, gy_hw, GN_N * GN_SAMPLE * sizeof(float)) != 0) {
            fprintf(stderr, "FATAL: GroupNorm HW diverged from canonical spec!\n");
            return 1;
        }
        /* Reversed sample order invariance */
        float *gy_rev = NULL;
        if (posix_memalign((void **)&gy_rev, 64, GN_SAMPLE * sizeof(float))) return 1;
        for (int n = GN_N - 1; n >= 0; n--) {
            as_if_groupnorm32_sample(gy_rev, gx + (size_t)n * GN_SAMPLE,
                                     gg, gb, GN_C, GN_G, GN_HW, eps);
            if (memcmp(gy_rev, gy_sc + (size_t)n * GN_SAMPLE, GN_SAMPLE * sizeof(float)) != 0) {
                fprintf(stderr, "FATAL: GroupNorm batch-order divergence at sample %d!\n", n);
                return 1;
            }
        }
        printf("  as_if_groupnorm32 (HW)         0/%d bit diffs (EXACT)\n", GN_N * GN_SAMPLE);
        free(gx); free(gg); free(gb); free(gy_sc); free(gy_hw); free(gy_rev);
    }

    /* 4. Paired-block timing (40 alternating blocks, D=4096) */
    gen_ln_data(x, gamma, beta, D, 0.0f);
    enum { BLOCKS = 40, REPS = 800 };
    double t_seq[BLOCKS], t_1p[BLOCKS], t_hw[BLOCKS];
    for (int b = 0; b < BLOCKS; b++) {
        uint64_t t0 = now_ns();
        for (int r = 0; r < REPS; r++) {
            layernorm_seq2pass_baseline(y_alt, x, gamma, beta, D, eps);
            __asm__ volatile("" : : "r"(y_alt) : "memory");
        }
        t_seq[b] = (double)(now_ns() - t0) / (double)(D * REPS);

        t0 = now_ns();
        for (int r = 0; r < REPS; r++) {
            layernorm_onepass_baseline(y_alt, x, gamma, beta, D, eps);
            __asm__ volatile("" : : "r"(y_alt) : "memory");
        }
        t_1p[b] = (double)(now_ns() - t0) / (double)(D * REPS);

        t0 = now_ns();
        for (int r = 0; r < REPS * 8; r++) {
            as_if_layernorm32_row(y_hw, x, gamma, beta, D, eps);
            __asm__ volatile("" : : "r"(y_hw) : "memory");
        }
        t_hw[b] = (double)(now_ns() - t0) / (double)(D * REPS * 8);
    }
    double m_seq = median_d(t_seq, BLOCKS);
    double m_1p  = median_d(t_1p, BLOCKS);
    double m_hw  = median_d(t_hw, BLOCKS);
    printf("Timing (d=%d): seq2pass=%.4f ns/el  1pass=%.4f ns/el  "
           "as_if_32=%.4f ns/el (%.2fx vs seq2pass, %.2fx vs 1pass)\n",
           D, m_seq, m_1p, m_hw, m_seq / m_hw, m_1p / m_hw);

    free(x); free(gamma); free(beta); free(y_sc); free(y_hw); free(y_alt); free(xb); free(yb);
    return 0;
}
