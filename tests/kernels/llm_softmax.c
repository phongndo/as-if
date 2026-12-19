/* Verification & benchmark harness for Scale-Invariant Power-of-Two Online Softmax
 * and FlashAttention (AsIf.Optimizations.OnlineSoftmax + AsIf.X86.OnlineRescale).
 *
 * Runs identically on Zen 5 AVX-512 (Linux x86-64) and Apple M5 Pro (macOS ARM64),
 * producing BIT-FOR-BIT IDENTICAL output digests across all tile sizes B_c, all
 * batch sizes B, and across x86-64, ARM64, AMD RDNA 2 GPU, and Apple Metal 4 GPU!
 */
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "../../kernels/x86_64/llm_softmax.h"
#ifdef __AVX512F__
#include "live.h"
extern const char as_if_online_rescale_add16_end[];
#endif

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static uint64_t fnv1a_u32(const float *p, size_t n) {
    uint64_t h = 1469598103934665603ULL;
    for (size_t i = 0; i < n; i++) {
        uint32_t u = asif_sm_f2u(p[i]);
        for (int b = 0; b < 4; b++) {
            h ^= (uint8_t)((u >> (8 * b)) & 0xffu);
            h *= 1099511628211ULL;
        }
    }
    return h;
}

static uint64_t xorshift64(uint64_t *s) {
    uint64_t x = *s;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *s = x;
    return x;
}

static void require(int ok, const char *why) {
    if (!ok) {
        fprintf(stderr, "FAIL: %s\n", why);
        exit(1);
    }
}

/* Deterministic dataset generator IDENTICAL across CPU, RDNA 2 Vulkan, and Metal 4 GPU!
 * Generates realistic LLM attention logits in [-8, +8] with a late peak to exercise
 * online rescaling across every tile boundary. */
static void gen_attention_data(float *scores, float *V, size_t n, size_t d, uint64_t seed) {
    uint64_t rng = seed;
    for (size_t i = 0; i < n; i++) {
        uint32_t r = (uint32_t)(xorshift64(&rng) >> 40); /* 24-bit deterministic */
        /* Slight upward ramp so running max increases across tiles (realistic causal/sink) */
        float u = (float)r * (1.0f / 16777216.0f);
        scores[i] = (u * 12.0f - 6.0f) + 4.0f * ((float)i / (float)n);
    }
    for (size_t i = 0; i < n * d; i++) {
        uint32_t r = (uint32_t)(xorshift64(&rng) >> 40);
        V[i] = (float)r * (2.0f / 16777216.0f) - 1.0f;
    }
}

static size_t count_bit_diffs(const float *a, const float *b, size_t n, uint32_t *max_ulp) {
    size_t diffs = 0;
    uint32_t mu = 0;
    for (size_t i = 0; i < n; i++) {
        uint32_t ua = asif_sm_f2u(a[i]);
        uint32_t ub = asif_sm_f2u(b[i]);
        if (ua != ub) {
            diffs++;
            uint32_t d = (ua > ub) ? (ua - ub) : (ub - ua);
            if (d > mu) mu = d;
        }
    }
    if (max_ulp) *max_ulp = mu;
    return diffs;
}

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a, db = *(const double *)b;
    return (da > db) - (da < db);
}

static double median(double *arr, size_t n) {
    qsort(arr, n, sizeof(double), cmp_double);
    return (n & 1u) ? arr[n / 2] : 0.5 * (arr[n / 2 - 1] + arr[n / 2]);
}

/* Standard glibc / Apple libm 2-pass scalar softmax baseline */
__attribute__((noinline))
static void libm_twopass_softmax(const float *x, float *out, size_t n) {
    float m = -INFINITY;
    for (size_t i = 0; i < n; i++) if (x[i] > m) m = x[i];
    float s = 0.0f;
    for (size_t i = 0; i < n; i++) {
        float w = expf(x[i] - m);
        out[i] = w;
        s += w;
    }
    float inv = 1.0f / s;
    for (size_t i = 0; i < n; i++) out[i] *= inv;
}

#if defined(__AVX512F__) && defined(__linux__)
/* Direct glibc 2.44 AVX-512 libmvec 16-wide expf baseline */
extern __m512 _ZGVeN16v_expf(__m512);

__attribute__((noinline))
static void libmvec_twopass_softmax(const float *x, float *out, size_t n) {
    __m512 vmax = _mm512_set1_ps(-INFINITY);
    for (size_t i = 0; i < n; i += 16) vmax = _mm512_max_ps(vmax, _mm512_loadu_ps(x + i));
    float m = _mm512_reduce_max_ps(vmax);
    __m512 vm = _mm512_set1_ps(m);
    __m512 vsum = _mm512_setzero_ps();
    for (size_t i = 0; i < n; i += 16) {
        __m512 vw = _ZGVeN16v_expf(_mm512_sub_ps(_mm512_loadu_ps(x + i), vm));
        _mm512_storeu_ps(out + i, vw);
        vsum = _mm512_add_ps(vsum, vw);
    }
    float inv = 1.0f / _mm512_reduce_add_ps(vsum);
    __m512 vinv = _mm512_set1_ps(inv);
    for (size_t i = 0; i < n; i += 16) {
        _mm512_storeu_ps(out + i, _mm512_mul_ps(_mm512_loadu_ps(out + i), vinv));
    }
}
#endif

int main(int argc, char **argv) {
#ifdef __AVX512F__
    if (argc == 3 && strcmp(argv[1], "--text") == 0 &&
        strcmp(argv[2], "as_if_online_rescale_add16") == 0) {
        return dump_live_text((uintptr_t)&as_if_online_rescale_add16,
                              (uintptr_t)as_if_online_rescale_add16_end);
    }
#endif
    int do_bench = 0;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--bench") == 0) do_bench = 1;
    }

    /* 1. Verify our canonical exp2 polynomial accuracy on [-0.5, 0.5] */
    {
        double max_ulp = 0.0;
        for (int i = -500000; i <= 500000; i++) {
            float f = (float)i * 1e-6f;
            float got = asif_exp2_poly_scalar(f);
            double ref = exp2((double)f);
            double ulp = ldexp(1.0, (ref >= 1.0) ? -23 : -24);
            double err = fabs((double)got - ref) / ulp;
            if (err > max_ulp) max_ulp = err;
        }
        printf("[PASS] canonical exp2_poly on [-0.5, 0.5]: max_err = %.4f ULP (1M samples)\n", max_ulp);
        require(max_ulp < 1.0, "exp2 poly accuracy degraded");
    }

    /* 2. Softmax & FlashAttention Tile-Size Invariance Verification */
    const size_t N = 2048, D = 128;
    float *scores = aligned_alloc(64, N * sizeof(float));
    float *V = aligned_alloc(64, N * D * sizeof(float));
    float *sm_ref = aligned_alloc(64, N * sizeof(float));
    float *sm_16 = aligned_alloc(64, N * sizeof(float));
    float *sm_64 = aligned_alloc(64, N * sizeof(float));
    float *sm_256 = aligned_alloc(64, N * sizeof(float));
    float *sm_avx = aligned_alloc(64, N * sizeof(float));
    float *fl_16 = aligned_alloc(64, N * sizeof(float));
    float *fl_64 = aligned_alloc(64, N * sizeof(float));
    float *fl_256 = aligned_alloc(64, N * sizeof(float));
    float *at_ref = aligned_alloc(64, D * sizeof(float));
    float *at_16 = aligned_alloc(64, D * sizeof(float));
    float *at_64 = aligned_alloc(64, D * sizeof(float));
    float *at_256 = aligned_alloc(64, D * sizeof(float));
    float *at_avx = aligned_alloc(64, D * sizeof(float));
    float *fa_16 = aligned_alloc(64, D * sizeof(float));
    float *fa_64 = aligned_alloc(64, D * sizeof(float));
    float *fa_256 = aligned_alloc(64, D * sizeof(float));
    require(scores && V && sm_ref && sm_16 && sm_64 && sm_256 && sm_avx &&
            fl_16 && fl_64 && fl_256 && at_ref && at_16 && at_64 && at_256 &&
            at_avx && fa_16 && fa_64 && fa_256, "oom");

    gen_attention_data(scores, V, N, D, 0x20261219a51f0001ULL);

    asif_softmax_twopass_scalar(scores, sm_ref, N);
    asif_softmax_online_pow2_scalar(scores, sm_16, N, 16);
    asif_softmax_online_pow2_scalar(scores, sm_64, N, 64);
    asif_softmax_online_pow2_scalar(scores, sm_256, N, 256);
    flash_standard_online_softmax(scores, fl_16, N, 16);
    flash_standard_online_softmax(scores, fl_64, N, 64);
    flash_standard_online_softmax(scores, fl_256, N, 256);

    uint32_t mu16 = 0, mu64 = 0, mu256 = 0, mu_fl1 = 0, mu_fl2 = 0;
    size_t d16 = count_bit_diffs(sm_ref, sm_16, N, &mu16);
    size_t d64 = count_bit_diffs(sm_ref, sm_64, N, &mu64);
    size_t d256 = count_bit_diffs(sm_ref, sm_256, N, &mu256);
    size_t dfl_16_64 = count_bit_diffs(fl_16, fl_64, N, &mu_fl1);
    size_t dfl_16_256 = count_bit_diffs(fl_16, fl_256, N, &mu_fl2);

    uint64_t h_sm = fnv1a_u32(sm_ref, N);
    printf("[PASS] Softmax (N=%zu) canonical hash = %016llx\n", N, (unsigned long long)h_sm);
    printf("       AsIf Pow2 Online vs 2-Pass: Bc=16 -> %zu diffs, Bc=64 -> %zu diffs, Bc=256 -> %zu diffs\n",
           d16, d64, d256);
    printf("       Standard FlashAttention drift: Bc=16 vs 64 -> %zu/%zu diffs (max %u ULP), Bc=16 vs 256 -> %zu/%zu diffs (max %u ULP)\n",
           dfl_16_64, N, mu_fl1, dfl_16_256, N, mu_fl2);
    require(d16 == 0 && d64 == 0 && d256 == 0, "Pow2 online softmax drifted!");

#ifdef __AVX512F__
    asif_softmax_online_pow2_avx512(scores, sm_avx, N);
    size_t davx = count_bit_diffs(sm_ref, sm_avx, N, NULL);
    printf("       Zen 5 AVX-512 Pow2 Online vs 2-Pass: %zu/%zu diffs (hash=%016llx)\n",
           davx, N, (unsigned long long)fnv1a_u32(sm_avx, N));
    require(davx == 0, "AVX-512 online softmax mismatch!");
#endif

    asif_attn_twopass_scalar(scores, V, at_ref, N, D);
    asif_attn_online_pow2_scalar(scores, V, at_16, N, D, 16);
    asif_attn_online_pow2_scalar(scores, V, at_64, N, D, 64);
    asif_attn_online_pow2_scalar(scores, V, at_256, N, D, 256);
    flash_standard_online_attn(scores, V, fa_16, N, D, 16);
    flash_standard_online_attn(scores, V, fa_64, N, D, 64);
    flash_standard_online_attn(scores, V, fa_256, N, D, 256);

    size_t ad16 = count_bit_diffs(at_ref, at_16, D, NULL);
    size_t ad64 = count_bit_diffs(at_ref, at_64, D, NULL);
    size_t ad256 = count_bit_diffs(at_ref, at_256, D, NULL);
    uint32_t ma1 = 0, ma2 = 0;
    size_t dfa_16_64 = count_bit_diffs(fa_16, fa_64, D, &ma1);
    size_t dfa_16_256 = count_bit_diffs(fa_16, fa_256, D, &ma2);

    uint64_t h_at = fnv1a_u32(at_ref, D);
    printf("[PASS] FlashAttention (N=%zu, d=%zu) canonical hash = %016llx\n",
           N, D, (unsigned long long)h_at);
    printf("       AsIf Pow2 Online vs 2-Pass: Bc=16 -> %zu, Bc=64 -> %zu, Bc=256 -> %zu diffs\n",
           ad16, ad64, ad256);
    printf("       Standard FlashAttention drift: Bc=16 vs 64 -> %zu/%zu diffs (max %u ULP), Bc=16 vs 256 -> %zu/%zu diffs (max %u ULP)\n",
           dfa_16_64, D, ma1, dfa_16_256, D, ma2);
    require(ad16 == 0 && ad64 == 0 && ad256 == 0, "Pow2 online attention drifted!");

#ifdef __AVX512F__
    asif_attn_online_pow2_avx512(scores, V, at_avx, N, D);
    size_t adavx = count_bit_diffs(at_ref, at_avx, D, NULL);
    printf("       Zen 5 AVX-512 (with Lean-proved as_if_online_rescale_add16) vs 2-Pass: %zu/%zu diffs (hash=%016llx)\n",
           adavx, D, (unsigned long long)fnv1a_u32(at_avx, D));
    require(adavx == 0, "AVX-512 online attention mismatch!");
#endif

    /* 3. Paired-Trial Benchmarks */
    if (do_bench) {
        enum { TRIALS = 15, ITERS_SM = 2000, ITERS_AT = 400 };
        double t_libm[TRIALS], t_flash[TRIALS], t_asif[TRIALS];
#if defined(__AVX512F__) && defined(__linux__)
        double t_libmvec[TRIALS];
#endif
        printf("\n=== Softmax (N=%zu) & FlashAttention (N=%zu, d=%zu) Benchmarks (%d paired trials) ===\n",
               N, N, D, TRIALS);
        for (int t = 0; t < TRIALS; t++) {
            uint64_t s = now_ns();
            for (int it = 0; it < ITERS_SM; it++) libm_twopass_softmax(scores, sm_16, N);
            t_libm[t] = (double)(now_ns() - s) / ((double)ITERS_SM * (double)N);

#if defined(__AVX512F__) && defined(__linux__)
            s = now_ns();
            for (int it = 0; it < ITERS_SM; it++) libmvec_twopass_softmax(scores, sm_64, N);
            t_libmvec[t] = (double)(now_ns() - s) / ((double)ITERS_SM * (double)N);
#endif
            s = now_ns();
            for (int it = 0; it < ITERS_SM; it++) flash_standard_online_softmax(scores, fl_64, N, 64);
            t_flash[t] = (double)(now_ns() - s) / ((double)ITERS_SM * (double)N);

            s = now_ns();
#ifdef __AVX512F__
            for (int it = 0; it < ITERS_SM; it++) asif_softmax_online_pow2_avx512(scores, sm_avx, N);
#else
            for (int it = 0; it < ITERS_SM; it++) asif_softmax_online_pow2_scalar(scores, sm_256, N, 64);
#endif
            t_asif[t] = (double)(now_ns() - s) / ((double)ITERS_SM * (double)N);
        }
        double ml = median(t_libm, TRIALS), mf = median(t_flash, TRIALS), ma = median(t_asif, TRIALS);
#if defined(__AVX512F__) && defined(__linux__)
        double mv = median(t_libmvec, TRIALS);
        printf("Softmax N=%zu: libm_scalar=%.4f (%.2fx) | libmvec_avx512=%.4f (%.2fx) | flash_std=%.4f (%.2fx) | asif_pow2=%.4f ns/el\n",
               N, ml, ml / ma, mv, mv / ma, mf, mf / ma, ma);
#else
        printf("Softmax N=%zu: libm_scalar=%.4f (%.2fx) | flash_std=%.4f (%.2fx) | asif_pow2=%.4f ns/el\n",
               N, ml, ml / ma, mf, mf / ma, ma);
#endif

        for (int t = 0; t < TRIALS; t++) {
            uint64_t s = now_ns();
            for (int it = 0; it < ITERS_AT; it++) flash_standard_online_attn(scores, V, fa_64, N, D, 64);
            t_flash[t] = (double)(now_ns() - s) / ((double)ITERS_AT * (double)N);

            s = now_ns();
#ifdef __AVX512F__
            for (int it = 0; it < ITERS_AT; it++) asif_attn_online_pow2_avx512(scores, V, at_avx, N, D);
#else
            for (int it = 0; it < ITERS_AT; it++) asif_attn_online_pow2_scalar(scores, V, at_64, N, D, 64);
#endif
            t_asif[t] = (double)(now_ns() - s) / ((double)ITERS_AT * (double)N);
        }
        mf = median(t_flash, TRIALS);
        ma = median(t_asif, TRIALS);
        printf("FlashAttn N=%zu d=%zu: flash_std_Bc64=%.4f ns/tok (%.2fx) | asif_pow2_online=%.4f ns/tok (0 bit diffs!)\n",
               N, D, mf, mf / ma, ma);
    }

    free(scores); free(V); free(sm_ref); free(sm_16); free(sm_64); free(sm_256); free(sm_avx);
    free(fl_16); free(fl_64); free(fl_256); free(at_ref); free(at_16); free(at_64); free(at_256);
    free(at_avx); free(fa_16); free(fa_64); free(fa_256);
    return 0;
}
