#define _POSIX_C_SOURCE 200809L
/* Cross-silicon verification & benchmark for bit-exact 32-lane canonical RMSNorm.
 * Compiles cleanly on both AMD Zen 5 (x86-64 AVX-512, calling Lean-proved ELF loops)
 * and Apple M5 Pro (ARM64 NEON). */
#include "../../kernels/x86_64/llm_rmsnorm.h"
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#ifdef __x86_64__
#include <immintrin.h>
extern const unsigned char as_if_rmsnorm_sq32_loop_end[];
extern const unsigned char as_if_rmsnorm_scale32_loop_end[];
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

/* Deterministic Llama-3 style hidden-state & weight generator (shared with Vulkan & Metal!) */
static void gen_rmsnorm_data(float *x, float *w, size_t d) {
    for (size_t i = 0; i < d; i++) {
        uint32_t s = (uint32_t)((i * 2654435761u) ^ 0x517cc1b7u);
        s ^= s >> 13; s *= 1274126177u; s ^= s >> 16;
        /* Mix realistic activations in [-3, 3] plus occasional outlier channels (like LLM outliers!) */
        float v = ((float)(s & 0xffffu) / 32768.0f - 1.0f) * 3.0f;
        if ((i & 127) == 7) v *= 12.0f;
        x[i] = v;

        uint32_t sw = (uint32_t)((i * 2246822519u) ^ 0x9e3779b9u);
        sw ^= sw >> 15; sw *= 3266489917u; sw ^= sw >> 13;
        w[i] = 0.5f + ((float)(sw & 0xffffu) / 65536.0f) * 1.5f;
    }
}

/* Standard non-canonical baselines to measure real bit drift! */
static void rmsnorm_seq1_baseline(float *out, const float *x, const float *w, size_t d, float eps) {
    float sum = 0.0f;
    for (size_t i = 0; i < d; i++) sum = fmaf(x[i], x[i], sum);
    float inv_rms = 1.0f / sqrtf(fmaf(sum, 1.0f / (float)d, eps));
    for (size_t i = 0; i < d; i++) out[i] = (x[i] * inv_rms) * w[i];
}

static void rmsnorm_reassoc_baseline(float *out, const float *x, const float *w, size_t d, float eps) {
    float acc[32]; memset(acc, 0, sizeof(acc));
    for (size_t b = 0; b < d / 32; b++)
        for (int k = 0; k < 32; k++)
            acc[k] = fmaf(x[32 * b + k], x[32 * b + k], acc[k]);
    float total = as_if_tree_reduce32(acc);
    float inv_rms = 1.0f / sqrtf(fmaf(total, 1.0f / (float)d, eps));
    for (size_t i = 0; i < d; i++) out[i] = x[i] * (inv_rms * w[i]);
}

#ifdef __x86_64__
static void rmsnorm_avx512_rsqrt_approx(float *out, const float *x, const float *w, size_t d, float eps) {
    __m512 a0 = _mm512_setzero_ps(), a1 = _mm512_setzero_ps();
    for (size_t i = 0; i < d; i += 32) {
        __m512 v0 = _mm512_loadu_ps(x + i);
        __m512 v1 = _mm512_loadu_ps(x + i + 16);
        a0 = _mm512_fmadd_ps(v0, v0, a0);
        a1 = _mm512_fmadd_ps(v1, v1, a1);
    }
    float acc[32] __attribute__((aligned(64)));
    _mm512_storeu_ps(acc, a0);
    _mm512_storeu_ps(acc + 16, a1);
    float total = as_if_tree_reduce32(acc);
    float ms = fmaf(total, 1.0f / (float)d, eps);
    /* Hardware vrsqrt14ss + 1 Newton-Raphson step (common fast LLM inference trick) */
    __m128 mv = _mm_set_ss(ms);
    __m128 r0 = _mm_rsqrt14_ss(mv, mv);
    float r = _mm_cvtss_f32(r0);
    float inv_rms = r * (1.5f - 0.5f * ms * r * r);
    __m512 vinv = _mm512_set1_ps(inv_rms);
    for (size_t i = 0; i < d; i += 32) {
        __m512 x0 = _mm512_loadu_ps(x + i), x1 = _mm512_loadu_ps(x + i + 16);
        __m512 w0 = _mm512_loadu_ps(w + i), w1 = _mm512_loadu_ps(w + i + 16);
        _mm512_storeu_ps(out + i,      _mm512_mul_ps(_mm512_mul_ps(x0, vinv), w0));
        _mm512_storeu_ps(out + i + 16, _mm512_mul_ps(_mm512_mul_ps(x1, vinv), w1));
    }
}
#endif

static void diff_report(const char *label, const float *ref, const float *got, size_t n) {
    size_t diffs = 0;
    uint32_t max_ulp = 0;
    for (size_t i = 0; i < n; i++) {
        uint32_t a = f32_bits(ref[i]), b = f32_bits(got[i]);
        if (a != b) {
            diffs++;
            uint32_t u = (a > b) ? (a - b) : (b - a);
            if (u > max_ulp) max_ulp = u;
        }
    }
    printf("  %-28s hash=%016llx  diffs=%zu/%zu  max_ulp=%u\n",
           label, (unsigned long long)fnv1a_f32(got, n), diffs, n, max_ulp);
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
        if (strcmp(argv[2], "as_if_rmsnorm_sq32_loop") == 0) {
            s = (const unsigned char *)(uintptr_t)as_if_rmsnorm_sq32_loop;
            e = as_if_rmsnorm_sq32_loop_end;
        } else if (strcmp(argv[2], "as_if_rmsnorm_scale32_loop") == 0) {
            s = (const unsigned char *)(uintptr_t)as_if_rmsnorm_scale32_loop;
            e = as_if_rmsnorm_scale32_loop_end;
        } else {
            return 2;
        }
        return fwrite(s, 1, (size_t)(e - s), stdout) == (size_t)(e - s) ? 0 : 1;
    }
#else
    (void)argc; (void)argv;
#endif
    enum { D = 4096, BATCH = 64 };
    const float eps = 1e-5f;
    float *x = NULL, *w = NULL, *y_sc = NULL, *y_hw = NULL, *y_alt = NULL;
    if (posix_memalign((void **)&x, 64, D * sizeof(float)) ||
        posix_memalign((void **)&w, 64, D * sizeof(float)) ||
        posix_memalign((void **)&y_sc, 64, D * sizeof(float)) ||
        posix_memalign((void **)&y_hw, 64, D * sizeof(float)) ||
        posix_memalign((void **)&y_alt, 64, D * sizeof(float))) {
        return 1;
    }
    gen_rmsnorm_data(x, w, D);

    as_if_rmsnorm32_scalar_row(y_sc, x, w, D, eps);
    as_if_rmsnorm32_row(y_hw, x, w, D, eps);

    uint64_t h_sc = fnv1a_f32(y_sc, D);
    uint64_t h_hw = fnv1a_f32(y_hw, D);
    printf("RMSNorm (Llama-3 d=%d, eps=%.1e) canonical hash=%016llx\n",
           D, (double)eps, (unsigned long long)h_sc);
    if (h_sc != h_hw || memcmp(y_sc, y_hw, D * sizeof(float)) != 0) {
        fprintf(stderr, "FATAL: hardware kernel diverged from canonical spec!\n");
        return 1;
    }
    diff_report("as_if_rmsnorm32 (HW)", y_sc, y_hw, D);

    /* Batch invariance check (B=1 vs B=64) */
    float *xb = NULL, *yb = NULL;
    if (posix_memalign((void **)&xb, 64, BATCH * D * sizeof(float)) ||
        posix_memalign((void **)&yb, 64, BATCH * D * sizeof(float))) return 1;
    for (int b = 0; b < BATCH; b++) {
        memcpy(xb + (size_t)b * D, x, D * sizeof(float));
        as_if_rmsnorm32_row(yb + (size_t)b * D, xb + (size_t)b * D, w, D, eps);
        if (memcmp(yb + (size_t)b * D, y_sc, D * sizeof(float)) != 0) {
            fprintf(stderr, "FATAL: batch divergence at row %d!\n", b);
            return 1;
        }
    }
    printf("  batch-invariance B=1..%d    0/%d bit diffs (EXACT)\n", BATCH, BATCH * D);

    /* Divergence measurements vs standard non-canonical baselines */
    rmsnorm_seq1_baseline(y_alt, x, w, D, eps);
    diff_report("seq-1 accum baseline", y_sc, y_alt, D);
    rmsnorm_reassoc_baseline(y_alt, x, w, D, eps);
    diff_report("reassoc x*(inv*w)", y_sc, y_alt, D);
#ifdef __x86_64__
    rmsnorm_avx512_rsqrt_approx(y_alt, x, w, D, eps);
    diff_report("avx512 vrsqrt14+1NR", y_sc, y_alt, D);
#endif

    /* Paired-block timing (40 alternating blocks, D=4096) */
    enum { BLOCKS = 40, REPS = 1000 };
    double t_seq[BLOCKS], t_hw[BLOCKS];
#ifdef __x86_64__
    double t_approx[BLOCKS];
#endif
    for (int b = 0; b < BLOCKS; b++) {
        uint64_t t0 = now_ns();
        for (int r = 0; r < REPS; r++) {
            rmsnorm_seq1_baseline(y_alt, x, w, D, eps);
            __asm__ volatile("" : : "r"(y_alt) : "memory");
        }
        t_seq[b] = (double)(now_ns() - t0) / (double)(D * REPS);

        t0 = now_ns();
        for (int r = 0; r < REPS * 8; r++) {
            as_if_rmsnorm32_row(y_hw, x, w, D, eps);
            __asm__ volatile("" : : "r"(y_hw) : "memory");
        }
        t_hw[b] = (double)(now_ns() - t0) / (double)(D * REPS * 8);

#ifdef __x86_64__
        t0 = now_ns();
        for (int r = 0; r < REPS * 8; r++) {
            rmsnorm_avx512_rsqrt_approx(y_alt, x, w, D, eps);
            __asm__ volatile("" : : "r"(y_alt) : "memory");
        }
        t_approx[b] = (double)(now_ns() - t0) / (double)(D * REPS * 8);
#endif
    }
    double m_seq = median_d(t_seq, BLOCKS);
    double m_hw = median_d(t_hw, BLOCKS);
    printf("Timing (d=%d): seq1=%.4f ns/el  as_if_32=%.4f ns/el (%.2fx vs seq1)",
           D, m_seq, m_hw, m_seq / m_hw);
#ifdef __x86_64__
    double m_app = median_d(t_approx, BLOCKS);
    printf("  avx512_rsqrt_approx=%.4f ns/el (ratio=%.2fx)", m_app, m_app / m_hw);
#endif
    printf("\n");

    free(x); free(w); free(y_sc); free(y_hw); free(y_alt); free(xb); free(yb);
    return 0;
}
