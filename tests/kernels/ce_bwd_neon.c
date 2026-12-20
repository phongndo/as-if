/* Live-Byte-Pinned Verification & Benchmark for `as_if_ce_bwd_neon_loop` (40 B) on Apple M5 Pro. */
#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_ce_bwd_neon_loop(float *dx, const float *p, const float *y, size_t n_vec4, float scale);
extern const uint8_t as_if_ce_bwd_neon_loop_end[];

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
    static const uint8_t expected[40] = {
        0x23, 0x01, 0x00, 0xb4, 0x02, 0x04, 0x04, 0x4e, 0x20, 0x04, 0xc1, 0x3c,
        0x41, 0x04, 0xc1, 0x3c, 0x00, 0xd4, 0xa1, 0x4e, 0x00, 0xdc, 0x22, 0x6e,
        0x00, 0x04, 0x81, 0x3c, 0x63, 0x04, 0x00, 0xf1, 0x41, 0xff, 0xff, 0x54,
        0xc0, 0x03, 0x5f, 0xd6
    };
    const uint8_t *live = (const uint8_t *)(uintptr_t)&as_if_ce_bwd_neon_loop;
    size_t live_len = (size_t)(as_if_ce_bwd_neon_loop_end - live);
    size_t byte_diffs = (live_len != 40) ? 40 : 0;
    if (live_len == 40) {
        for (size_t i = 0; i < 40; i++) if (live[i] != expected[i]) byte_diffs++;
    }

    float ce_p[4], ce_y[4], ce_dx[4];
    float v = u2f(0x3f800001u);
    for (int i = 0; i < 4; i++) { ce_p[i] = v; ce_y[i] = v; }
    as_if_ce_bwd_neon_loop(ce_dx, ce_p, ce_y, 1, v);
    float fma_leak = fmaf(v, v, -(v * v));
    uint32_t u_unfused = f2u(ce_dx[0]), u_fma = f2u(fma_leak);

    enum { N = 2048 };
    float *p  = (float *)malloc(N * sizeof(float));
    float *y  = (float *)malloc(N * sizeof(float));
    float *dx = (float *)malloc(N * sizeof(float));
    uint32_t rng = 0xceb0d26u;
    for (int i = 0; i < N; i++) {
        rng = rng * 1664525u + 1013904223u;
        p[i] = (float)(rng >> 8) * (1.0f / 16777216.0f);
        rng = rng * 1664525u + 1013904223u;
        y[i] = ((rng & 31u) == 0u) ? 1.0f : 0.0f;
    }
    float scale = 0.015625f;
    as_if_ce_bwd_neon_loop(dx, p, y, N / 4, scale);
    int diffs = 0;
    uint64_t h = 14695981039346656037ULL;
    for (int i = 0; i < N; i++) {
        float ref = (p[i] - y[i]) * scale;
        uint32_t ug = f2u(dx[i]), ur = f2u(ref);
        if (ug != ur) diffs++;
        h ^= (uint64_t)ug; h *= 1099511628211ULL;
    }

    enum { BN = 65536, TRIALS = 25 };
    float *bp  = (float *)malloc(BN * sizeof(float));
    float *by  = (float *)malloc(BN * sizeof(float));
    float *bdx = (float *)malloc(BN * sizeof(float));
    for (int i = 0; i < BN; i++) { bp[i] = p[i & 2047]; by[i] = y[i & 2047]; }
    double t_ns[TRIALS];
    for (int tr = 0; tr < TRIALS; tr++) {
        uint64_t t0 = now_ns();
        for (int rep = 0; rep < 32; rep++) as_if_ce_bwd_neon_loop(bdx, bp, by, BN / 4, scale);
        t_ns[tr] = (double)(now_ns() - t0) / (double)(32 * BN);
    }
    qsort(t_ns, TRIALS, sizeof(double), cmp_double);

    printf("ce-bwd-neon: live .text bytes=%zu/40 diffs=%zu | CE zero-loss dx unfused=0x%08x vs FMA=0x%08x | %d/%d diffs | hash=%016llx | %.4f ns/el\n",
           live_len, byte_diffs, u_unfused, u_fma, diffs, N, (unsigned long long)h, t_ns[TRIALS / 2]);
    free(p); free(y); free(dx); free(bp); free(by); free(bdx);
    return (byte_diffs == 0 && u_unfused == 0x00000000u && u_fma == 0x28800000u && diffs == 0) ? 0 : 1;
}
