#define _POSIX_C_SOURCE 200809L
/* Live-silicon binary pinning & verification of `as_if_rmsnorm_bwd16_avx512`
 * (64-byte raw ELF `.text`, 23rd Complete 3-ISA Raw-ELF Equivalence Pillar!). */
#include "live.h"
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_rmsnorm_bwd16_avx512(float *dx, const float *dy, const float *g,
                                       const float *x, float c, float inv_rms);
extern const uint8_t as_if_rmsnorm_bwd16_avx512_end[];

static const uint8_t PROVED_BYTES[64] = {
    0x62, 0xf2, 0x7d, 0x48, 0x18, 0xe0, 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xe9,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x06, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0a,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x11, 0x62, 0xf1, 0x7c, 0x48, 0x59, 0xc1,
    0x62, 0xf1, 0x6c, 0x48, 0x59, 0xd4, 0x62, 0xf1, 0x7c, 0x48, 0x5c, 0xc2,
    0x62, 0xf1, 0x7c, 0x48, 0x59, 0xc5, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07,
    0xc5, 0xf8, 0x77, 0xc3
};

static uint32_t f2u(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static float    u2f(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc == 3 && strcmp(argv[1], "--text") == 0) {
        if (strcmp(argv[2], "as_if_rmsnorm_bwd16_avx512") == 0)
            return dump_live_text((uintptr_t)as_if_rmsnorm_bwd16_avx512,
                                  (uintptr_t)as_if_rmsnorm_bwd16_avx512_end);
        return 2;
    }
    const uint8_t *fn_ptr = (const uint8_t *)(uintptr_t)as_if_rmsnorm_bwd16_avx512;
    size_t sz = (size_t)(as_if_rmsnorm_bwd16_avx512_end - fn_ptr);
    size_t byte_diffs = (sz != sizeof(PROVED_BYTES)) ? sizeof(PROVED_BYTES) : 0;
    if (sz == sizeof(PROVED_BYTES)) {
        for (size_t i = 0; i < sz; ++i)
            if (fn_ptr[i] != PROVED_BYTES[i]) ++byte_diffs;
    }
    if (byte_diffs != 0) {
        fprintf(stderr, "FAIL: live .text byte mismatch (%zu/%zu, sz=%zu)\n",
                byte_diffs, sizeof(PROVED_BYTES), sz);
        return 1;
    }

    /* CE: FMA contraction breaks RMSNorm radial scale-invariance orthogonality! */
    float cdx[16], cdy[16], cg[16], cx[16];
    float xv = u2f(0x3f800001u), cv = u2f(0x3f800003u), one = 1.0f;
    for (int i = 0; i < 16; ++i) { cdy[i] = cv; cg[i] = xv; cx[i] = xv; cdx[i] = 1.0f; }
    as_if_rmsnorm_bwd16_avx512(cdx, cdy, cg, cx, cv, one);
    volatile float xc = xv * cv;
    float fma_grad = fmaf(cv, xv, -xc) * one;
    if (f2u(cdx[0]) != 0x00000000u || f2u(fma_grad) != 0x29400000u) {
        fprintf(stderr, "FAIL: orthogonality FMA CE mismatch unfused=0x%08x fma=0x%08x\n",
                f2u(cdx[0]), f2u(fma_grad));
        return 1;
    }

    enum { N = 2048 };
    float dx[N], dy[N], g[N], x[N], ref_dx[N];
    float c = u2f(0x3eaaaaabu), inv_rms = u2f(0x3f3504f3u);
    uint32_t rng = 0x7b4d7b4du;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        dy[i] = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 3.0f;
        rng = rng * 1664525u + 1013904223u;
        g[i]  = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 2.0f;
        rng = rng * 1664525u + 1013904223u;
        x[i]  = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 3.0f;
        volatile float p1 = dy[i] * g[i], p2 = x[i] * c;
        volatile float d = p1 - p2;
        ref_dx[i] = d * inv_rms;
    }
    for (int i = 0; i < N; i += 16)
        as_if_rmsnorm_bwd16_avx512(dx + i, dy + i, g + i, x + i, c, inv_rms);

    size_t diffs = 0;
    uint64_t h = 14695981039346656037ULL;
    for (int i = 0; i < N; ++i) {
        uint32_t u = f2u(dx[i]);
        if (u != f2u(ref_dx[i])) ++diffs;
        h ^= u; h *= 1099511628211ULL;
    }
    if (diffs != 0) {
        fprintf(stderr, "FAIL: %zu/%d diffs\n", diffs, N);
        return 1;
    }

    enum { REPS = 20000 };
    uint64_t t0 = now_ns();
    for (int rep = 0; rep < REPS; ++rep)
        for (int i = 0; i < N; i += 16)
            as_if_rmsnorm_bwd16_avx512(dx + i, dy + i, g + i, x + i, c, inv_rms);
    uint64_t dt = now_ns() - t0;
    double ns_el = (double)dt / ((double)REPS * (double)N);
    printf("rmsnorm-bwd-x86: PASS (live .text bytes=%zu/%zu diffs=%zu | CE radial dx unfused=0x%08x vs FMA=0x%08x | elems=%d diffs=%zu | hash=%016llx | %.4f ns/el)\n",
           sz, sizeof(PROVED_BYTES), byte_diffs, f2u(cdx[0]), f2u(fma_grad),
           N, diffs, (unsigned long long)h, ns_el);
    return 0;
}
