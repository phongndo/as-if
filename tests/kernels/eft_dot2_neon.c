#define _POSIX_C_SOURCE 200809L
/* Live-pinned verification & benchmark for the 88-byte raw-binary ARM64 NEON
 * Hardware-FMA Compensated Dot2 kernel (`kernels/aarch64/eft_dot2_neon.S`),
 * proved in `AsIf/AArch64/EFTDot2NEON.lean` to be lane-for-lane bit-identical
 * to the 132-byte x86-64 AVX-512F binary (`AsIf.X86.EFTDot2`).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_dot2_neon_loop(const float *a, const float *b, float *out_sum_err, size_t n_vec4);

static inline uint32_t f2u(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static const uint8_t PROVED_88B[88] = {
    0x00, 0x04, 0x00, 0x4f, 0x01, 0x04, 0x00, 0x4f,
    0x23, 0x02, 0x00, 0xb4, 0x02, 0x04, 0xc1, 0x3c,
    0x23, 0x04, 0xc1, 0x3c, 0x44, 0xdc, 0x23, 0x6e,
    0x85, 0xf8, 0xa0, 0x6e, 0x45, 0xcc, 0x23, 0x4e,
    0x06, 0xd4, 0x24, 0x4e, 0xc7, 0xd4, 0xa0, 0x4e,
    0xd0, 0xd4, 0xa7, 0x4e, 0x10, 0xd4, 0xb0, 0x4e,
    0x87, 0xd4, 0xa7, 0x4e, 0x07, 0xd6, 0x27, 0x4e,
    0xa5, 0xd4, 0x27, 0x4e, 0x21, 0xd4, 0x25, 0x4e,
    0xc0, 0x1c, 0xa6, 0x4e, 0x63, 0x04, 0x00, 0xf1,
    0x21, 0xfe, 0xff, 0x54, 0x40, 0x00, 0x80, 0x3d,
    0x41, 0x04, 0x80, 0x3d, 0xc0, 0x03, 0x5f, 0xd6
};

static void scalar_dot2_4(const float *a, const float *b, float *out, size_t n_vec4) {
    float s[4] = {0, 0, 0, 0}, c[4] = {0, 0, 0, 0};
    for (size_t k = 0; k < n_vec4; k++) {
        for (int i = 0; i < 4; i++) {
            float x = a[4 * k + (size_t)i], y = b[4 * k + (size_t)i];
            float p = x * y;
            float pi = fmaf(x, y, -p);
            float t = s[i] + p;
            float v = t - s[i];
            float e = (s[i] - (t - v)) + (p - v);
            c[i] = c[i] + (pi + e);
            s[i] = t;
        }
    }
    for (int i = 0; i < 4; i++) { out[i] = s[i]; out[4 + i] = c[i]; }
}

int main(void) {
    /* 1. Live-pin mapped executable bytes against Lean-proved 88-byte sequence */
    const uint8_t *mapped = (const uint8_t *)(uintptr_t)&as_if_dot2_neon_loop;
    int byte_diffs = 0;
    for (int i = 0; i < 88; i++) {
        if (mapped[i] != PROVED_88B[i]) byte_diffs++;
    }

    /* 2. Differential bit-exact check across n = 0, 1, 2, 7, 32, 256 */
    const size_t ns[6] = { 0, 1, 2, 7, 32, 256 };
    int bit_diffs = 0;
    uint64_t h = 14695981039346656037ULL;
    float a[1024], b[1024];
    uint32_t rng = 0xCAFEBABEu;
    for (int i = 0; i < 1024; i++) {
        rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
        a[i] = ((float)(int32_t)rng) * (1.0f / 2147483648.0f);
        rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5;
        b[i] = ((float)(int32_t)rng) * (1.0f / 2147483648.0f);
    }
    for (int t = 0; t < 6; t++) {
        float got[8], ref[8];
        as_if_dot2_neon_loop(a, b, got, ns[t]);
        scalar_dot2_4(a, b, ref, ns[t]);
        for (int i = 0; i < 8; i++) {
            if (f2u(got[i]) != f2u(ref[i])) bit_diffs++;
            h ^= (uint64_t)f2u(got[i]);
            h *= 1099511628211ULL;
        }
    }

    /* 3. Ill-conditioned catastrophic cancellation test (N = 4096) */
    enum { N_ILL = 4096 };
    float *ia = (float *)malloc(N_ILL * sizeof(float));
    float *ib = (float *)malloc(N_ILL * sizeof(float));
    for (int i = 0; i < N_ILL; i++) {
        int m = i % 4;
        if (m == 0) { ia[i] = 1e6f; ib[i] = 1e6f; }
        else if (m == 1) { ia[i] = -1e6f; ib[i] = 1e6f; }
        else if (m == 2) { ia[i] = 1e-4f; ib[i] = 1.0f; }
        else { ia[i] = 3e-4f; ib[i] = 1.0f; }
    }
    float out_ill[8];
    as_if_dot2_neon_loop(ia, ib, out_ill, N_ILL / 4);
    double dot2_sum = 0.0;
    for (int i = 0; i < 4; i++) dot2_sum += (double)out_ill[i] + (double)out_ill[4 + i];
    float naive_s = 0.0f;
    for (int i = 0; i < N_ILL; i++) naive_s += ia[i] * ib[i];
    double exact = 1024.0 * (1e-4 + 3e-4);
    double rel_d2 = fabs(dot2_sum - exact) / exact;
    double rel_nv = fabs((double)naive_s - exact) / exact;
    free(ia); free(ib);

    /* 4. Throughput benchmark (N = 65,536 elements, 200 reps) */
    enum { N_B = 65536, REPS = 200 };
    float *ba = (float *)malloc(N_B * sizeof(float));
    float *bb = (float *)malloc(N_B * sizeof(float));
    for (int i = 0; i < N_B; i++) { ba[i] = a[i & 1023]; bb[i] = b[i & 1023]; }
    float bout[8];
    volatile float sink = 0.0f;
    uint64_t t0 = now_ns();
    for (int r = 0; r < REPS; r++) {
        as_if_dot2_neon_loop(ba, bb, bout, N_B / 4);
        sink += bout[0];
    }
    double ns_neon = (double)(now_ns() - t0) / ((double)N_B * REPS);
    t0 = now_ns();
    for (int r = 0; r < REPS; r++) {
        scalar_dot2_4(ba, bb, bout, N_B / 4);
        sink += bout[0];
    }
    double ns_scal = (double)(now_ns() - t0) / ((double)N_B * REPS);
    free(ba); free(bb);

    printf("eft-dot2-neon (raw-binary 88B ARM64 NEON FMA): mapped_88B_diffs=%d/88  bit_diffs=%d/48  hash=%016llx\n",
           byte_diffs, bit_diffs, (unsigned long long)h);
    printf("  ill_cond(N=4096): exact=%.4f dot2=%.4f(rel=%.2e) vs naive=%.4f(rel=%.2e)\n",
           exact, dot2_sum, rel_d2, naive_s, rel_nv);
    printf("  bench(N=65536): neon=%.3f ns/el vs scalar=%.3f ns/el (%.2fx) [sink=%.2f]\n",
           ns_neon, ns_scal, ns_scal / ns_neon, (double)sink);
    return (byte_diffs == 0 && bit_diffs == 0 && rel_d2 < 1e-6) ? 0 : 1;
}
