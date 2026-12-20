/* Live-Byte-Pinned Verification & Benchmark for `as_if_layernorm_bwd_neon_loop` (56 B) on Apple M5 Pro. */
#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_layernorm_bwd_neon_loop(float *dx, const float *g, const float *xhat,
                                          size_t n_vec4, float c1, float c2, float inv_std);
extern const uint8_t as_if_layernorm_bwd_neon_loop_end[];

static uint32_t f2u(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static float u2f(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a, db = *(const double *)b;
    return (da > db) - (da < db);
}

int main(void) {
    static const uint8_t expected[56] = {
        0xa3, 0x01, 0x00, 0xb4, 0x03, 0x04, 0x04, 0x4e, 0x24, 0x04, 0x04, 0x4e,
        0x45, 0x04, 0x04, 0x4e, 0x20, 0x04, 0xc1, 0x3c, 0x41, 0x04, 0xc1, 0x3c,
        0x00, 0xd4, 0xa3, 0x4e, 0x21, 0xdc, 0x24, 0x6e, 0x00, 0xd4, 0xa1, 0x4e,
        0x00, 0xdc, 0x25, 0x6e, 0x00, 0x04, 0x81, 0x3c, 0x63, 0x04, 0x00, 0xf1,
        0x01, 0xff, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6
    };
    const uint8_t *live = (const uint8_t *)(uintptr_t)&as_if_layernorm_bwd_neon_loop;
    size_t live_len = (size_t)(as_if_layernorm_bwd_neon_loop_end - live);
    size_t byte_diffs = (live_len != 56) ? 56 : 0;
    if (live_len == 56) {
        for (size_t i = 0; i < 56; i++) if (live[i] != expected[i]) byte_diffs++;
    }

    float ce_g[4], ce_x[4], ce_dx[4];
    float xh = u2f(0x3f800001u), gv = u2f(0x3f800002u);
    for (int i = 0; i < 4; i++) { ce_g[i] = gv; ce_x[i] = xh; }
    as_if_layernorm_bwd_neon_loop(ce_dx, ce_g, ce_x, 1, 0.0f, xh, 1.0f);
    float fma_leak = fmaf(-xh, xh, gv - 0.0f) * 1.0f;
    uint32_t u_unfused = f2u(ce_dx[0]), u_fma = f2u(fma_leak);

    enum { N = 2048 };
    float *g  = (float *)malloc(N * sizeof(float));
    float *x  = (float *)malloc(N * sizeof(float));
    float *dx = (float *)malloc(N * sizeof(float));
    uint32_t rng = 0x1ab0d25u;
    for (int i = 0; i < N; i++) {
        rng = rng * 1664525u + 1013904223u;
        g[i] = -3.0f + 6.0f * (float)(rng >> 8) * (1.0f / 16777216.0f);
        rng = rng * 1664525u + 1013904223u;
        x[i] = -2.0f + 4.0f * (float)(rng >> 8) * (1.0f / 16777216.0f);
    }
    float c1 = 0.1875f, c2 = -0.3125f, inv_std = 0.875f;
    as_if_layernorm_bwd_neon_loop(dx, g, x, N / 4, c1, c2, inv_std);
    int diffs = 0;
    uint64_t h = 14695981039346656037ULL;
    for (int i = 0; i < N; i++) {
        float ref = ((g[i] - c1) - (x[i] * c2)) * inv_std;
        uint32_t ug = f2u(dx[i]), ur = f2u(ref);
        if (ug != ur) diffs++;
        h ^= (uint64_t)ug; h *= 1099511628211ULL;
    }

    enum { BN = 65536, TRIALS = 25 };
    float *bg  = (float *)malloc(BN * sizeof(float));
    float *bx  = (float *)malloc(BN * sizeof(float));
    float *bdx = (float *)malloc(BN * sizeof(float));
    for (int i = 0; i < BN; i++) { bg[i] = g[i & 2047]; bx[i] = x[i & 2047]; }
    double t_ns[TRIALS];
    for (int tr = 0; tr < TRIALS; tr++) {
        uint64_t t0 = now_ns();
        for (int rep = 0; rep < 32; rep++) as_if_layernorm_bwd_neon_loop(bdx, bg, bx, BN / 4, c1, c2, inv_std);
        t_ns[tr] = (double)(now_ns() - t0) / (double)(32 * BN);
    }
    qsort(t_ns, TRIALS, sizeof(double), cmp_double);

    printf("layernorm-bwd-neon: live .text bytes=%zu/56 diffs=%zu | CE zero-grad dx unfused=0x%08x vs FMA=0x%08x | %d/%d diffs | hash=%016llx | %.4f ns/el\n",
           live_len, byte_diffs, u_unfused, u_fma, diffs, N, (unsigned long long)h, t_ns[TRIALS / 2]);
    free(g); free(x); free(dx); free(bg); free(bx); free(bdx);
    return (byte_diffs == 0 && u_unfused == 0x00000000u && u_fma == 0xa8800000u && diffs == 0) ? 0 : 1;
}
