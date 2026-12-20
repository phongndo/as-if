#define _POSIX_C_SOURCE 200809L
/* Live-silicon binary pinning & verification of `as_if_rmsnorm_bwd_neon_loop`
 * (56-byte raw `.text`, 23rd Complete 3-ISA Raw-ELF Equivalence Pillar!). */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_rmsnorm_bwd_neon_loop(float *dx, const float *dy, const float *g,
                                        const float *x, size_t n_vec4, float c, float inv_rms);
extern const uint8_t as_if_rmsnorm_bwd_neon_loop_end[];

static const uint8_t PROVED_BYTES[56] = {
    0xa4, 0x01, 0x00, 0xb4, 0x04, 0x04, 0x04, 0x4e, 0x25, 0x04, 0x04, 0x4e,
    0x20, 0x04, 0xc1, 0x3c, 0x41, 0x04, 0xc1, 0x3c, 0x62, 0x04, 0xc1, 0x3c,
    0x00, 0xdc, 0x21, 0x6e, 0x42, 0xdc, 0x24, 0x6e, 0x00, 0xd4, 0xa2, 0x4e,
    0x00, 0xdc, 0x25, 0x6e, 0x00, 0x04, 0x81, 0x3c, 0x84, 0x04, 0x00, 0xf1,
    0xe1, 0xfe, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6
};

static uint32_t f2u(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static float    u2f(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

int main(void) {
    const uint8_t *fn_ptr = (const uint8_t *)(uintptr_t)as_if_rmsnorm_bwd_neon_loop;
    size_t sz = (size_t)(as_if_rmsnorm_bwd_neon_loop_end - fn_ptr);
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

    float cdx[4], cdy[4], cg[4], cx[4];
    float xv = u2f(0x3f800001u), cv = u2f(0x3f800003u), one = 1.0f;
    for (int i = 0; i < 4; ++i) { cdy[i] = cv; cg[i] = xv; cx[i] = xv; cdx[i] = 1.0f; }
    as_if_rmsnorm_bwd_neon_loop(cdx, cdy, cg, cx, 1, cv, one);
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
    as_if_rmsnorm_bwd_neon_loop(dx, dy, g, x, N / 4, c, inv_rms);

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
        as_if_rmsnorm_bwd_neon_loop(dx, dy, g, x, N / 4, c, inv_rms);
    uint64_t dt = now_ns() - t0;
    double ns_el = (double)dt / ((double)REPS * (double)N);
    printf("rmsnorm-bwd-neon: PASS (live .text bytes=%zu/%zu diffs=%zu | CE radial dx unfused=0x%08x vs FMA=0x%08x | elems=%d diffs=%zu | hash=%016llx | %.4f ns/el)\n",
           sz, sizeof(PROVED_BYTES), byte_diffs, f2u(cdx[0]), f2u(fma_grad),
           N, diffs, (unsigned long long)h, ns_el);
    return 0;
}
