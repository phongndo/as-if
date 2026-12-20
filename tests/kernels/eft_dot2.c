#define _POSIX_C_SOURCE 200809L
/* Live Hardware Verification, Byte-Pinning, & Benchmark Harness for the
 * Decoded 132-Byte Raw-ELF AVX-512 FMA Compensated Dot2 Kernel
 * (`kernels/x86_64/eft_dot2.S`, proved in `AsIf/X86/EFTDot2.lean`).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_dot2_avx512_loop(const float *a, const float *b, float *out32, size_t n);

static inline uint32_t f2u(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static void scalar_dot2_16(const float *a, const float *b, float out32[32], size_t n) {
    float s[16] = {0}, c[16] = {0};
    for (size_t k = 0; k < n; ++k) {
        for (int i = 0; i < 16; ++i) {
            float ai = a[k * 16 + (size_t)i], bi = b[k * 16 + (size_t)i];
            float p  = ai * bi;
            float pi = fmaf(ai, bi, -p);
            float sn = s[i] + p;
            float v  = sn - s[i];
            float sg = (s[i] - (sn - v)) + (p - v);
            c[i] = c[i] + (pi + sg);
            s[i] = sn;
        }
    }
    memcpy(out32, s, 16 * sizeof(float));
    memcpy(out32 + 16, c, 16 * sizeof(float));
}

/* Collapse 16 compensated (s_hi, c_lo) lanes via canonical Knuth TwoSum tree -> binary32 */
static float reduce_dot2_16(const float out32[32]) {
    float s[16], c[16];
    memcpy(s, out32, 16 * sizeof(float));
    memcpy(c, out32 + 16, 16 * sizeof(float));
    for (int st = 8; st >= 1; st >>= 1) {
        for (int i = 0; i < st; ++i) {
            float sn = s[i] + s[i + st];
            float v  = sn - s[i];
            float sg = (s[i] - (sn - v)) + (s[i + st] - v);
            c[i] = (c[i] + c[i + st]) + sg;
            s[i] = sn;
        }
    }
    return s[0] + c[0];
}

__attribute__((noinline))
static float scalar_dot2_1(const float *a, const float *b, size_t n_elems) {
    float s = 0.0f, c = 0.0f;
    for (size_t i = 0; i < n_elems; ++i) {
        float ai = a[i], bi = b[i];
        float p  = ai * bi;
        float pi = fmaf(ai, bi, -p);
        float sn = s + p;
        float v  = sn - s;
        float sg = (s - (sn - v)) + (p - v);
        c = c + (pi + sg);
        s = sn;
    }
    return s + c;
}

int main(int argc, char **argv) {
    if (argc == 3 && strcmp(argv[1], "--text") == 0 &&
        strcmp(argv[2], "as_if_dot2_avx512_loop") == 0) {
        fwrite((const void *)(uintptr_t)&as_if_dot2_avx512_loop, 1, 132, stdout);
        return 0;
    }

    /* 1. Exact bit-for-bit check across n = 0, 1, 2, 17, 256 chunks (all 32 outputs) */
    uint64_t rng = 0x9E3779B97F4A7C15ULL;
    size_t ns[5] = { 0, 1, 2, 17, 256 };
    int diffs = 0;
    for (int t = 0; t < 5; ++t) {
        size_t n = ns[t];
        float *a = (float *)aligned_alloc(64, (n ? n : 1) * 16 * sizeof(float));
        float *b = (float *)aligned_alloc(64, (n ? n : 1) * 16 * sizeof(float));
        for (size_t i = 0; i < n * 16; ++i) {
            rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27;
            a[i] = ((float)((rng * 0x2545F4914F6CDD1DULL) >> 40) / 16777216.0f) * 200.0f - 100.0f;
            rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27;
            b[i] = ((float)((rng * 0x2545F4914F6CDD1DULL) >> 40) / 16777216.0f) * 200.0f - 100.0f;
        }
        float got[32], ref[32];
        as_if_dot2_avx512_loop(a, b, got, n);
        scalar_dot2_16(a, b, ref, n);
        for (int i = 0; i < 32; ++i)
            if (f2u(got[i]) != f2u(ref[i])) ++diffs;
        free(a); free(b);
    }

    /* 2. Catastrophic-cancellation test (N = 4096 = 256 chunks, kappa ~ 1e8) */
    enum { N_ILL = 4096 };
    float *ia = (float *)aligned_alloc(64, N_ILL * sizeof(float));
    float *ib = (float *)aligned_alloc(64, N_ILL * sizeof(float));
    double exact_d = 0.0;
    float naive_f = 0.0f;
    for (int i = 0; i < N_ILL; ++i) {
        if (i == 0) { ia[i] = 1e7f; ib[i] = 1.0f; }
        else if (i == N_ILL - 1) { ia[i] = -1e7f; ib[i] = 1.0f; }
        else { ia[i] = 1.0f; ib[i] = (i & 1) ? 1.0001f : -0.9999f; }
        exact_d += (double)ia[i] * (double)ib[i];
        naive_f += ia[i] * ib[i];
    }
    float out_ill[32];
    as_if_dot2_avx512_loop(ia, ib, out_ill, N_ILL / 16);
    float dot2_f = reduce_dot2_16(out_ill);
    double rel_naive = fabs((double)naive_f - exact_d) / fabs(exact_d);
    double rel_dot2  = fabs((double)dot2_f  - exact_d) / fabs(exact_d);

    /* 3. Speed benchmark (N = 65,536 = 4096 chunks, L2-resident) */
    enum { N_B = 65536 };
    float *ba = (float *)aligned_alloc(64, N_B * sizeof(float));
    float *bb = (float *)aligned_alloc(64, N_B * sizeof(float));
    for (int i = 0; i < N_B; ++i) { ba[i] = 1.0f + 1e-4f * (float)(i & 1023); bb[i] = 0.5f - 1e-4f * (float)(i & 511); }
    float bout[32];
    volatile float sink = 0.0f;
    double best_asm = 1e9, best_sc = 1e9;
    for (int r = 0; r < 60; ++r) {
        uint64_t t0 = now_ns();
        as_if_dot2_avx512_loop(ba, bb, bout, N_B / 16);
        sink += bout[0];
        double ns_el = (double)(now_ns() - t0) / (double)N_B;
        if (ns_el < best_asm) best_asm = ns_el;

        t0 = now_ns();
        sink += scalar_dot2_1(ba, bb, N_B);
        ns_el = (double)(now_ns() - t0) / (double)N_B;
        if (ns_el < best_sc) best_sc = ns_el;
    }
    (void)sink;

    printf("eft-dot2 (raw-ELF 132B AVX-512 FMA): bit_diffs=%d/160 | "
           "ill_cond(N=4096): exact=%.4f dot2=%.4f(rel=%.2e) vs naive=%.4f(rel=%.2e) | "
           "bench(N=65536): avx512=%.3f ns/el vs scalar=%.3f ns/el (%.2fx)\n",
           diffs, exact_d, dot2_f, rel_dot2, naive_f, rel_naive,
           best_asm, best_sc, best_sc / best_asm);

    free(ia); free(ib); free(ba); free(bb);
    return (diffs == 0 && rel_dot2 < 1e-6) ? 0 : 1;
}
