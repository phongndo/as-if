#define _POSIX_C_SOURCE 200809L
/* Live-silicon binary pinning & verification of `as_if_res_add_scale_neon_loop`
 * (44-byte raw `.text`, 22nd Complete 3-ISA Raw-ELF Equivalence Pillar!). */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_res_add_scale_neon_loop(float *y, float *r, const float *x,
                                          size_t n_vec4, float s);
extern const uint8_t as_if_res_add_scale_neon_loop_end[];

static const uint8_t PROVED_BYTES[44] = {
    0x43, 0x01, 0x00, 0xb4, 0x02, 0x04, 0x04, 0x4e, 0x20, 0x00, 0xc0, 0x3d,
    0x41, 0x04, 0xc1, 0x3c, 0x00, 0xd4, 0x21, 0x4e, 0x20, 0x04, 0x81, 0x3c,
    0x00, 0xdc, 0x22, 0x6e, 0x00, 0x04, 0x81, 0x3c, 0x63, 0x04, 0x00, 0xf1,
    0x21, 0xff, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6
};

static uint32_t f2u(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static float    u2f(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

int main(void) {
    const uint8_t *fn_ptr = (const uint8_t *)(uintptr_t)as_if_res_add_scale_neon_loop;
    size_t sz = (size_t)(as_if_res_add_scale_neon_loop_end - fn_ptr);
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

    float cy[4], cr[4], cx[4];
    float rv = u2f(0x3f800000u), xv = u2f(0x3f800001u), sv = u2f(0x40400000u);
    for (int i = 0; i < 4; ++i) { cr[i] = rv; cx[i] = xv; cy[i] = 0.0f; }
    as_if_res_add_scale_neon_loop(cy, cr, cx, 1, sv);
    volatile float rs = rv * sv, xs = xv * sv;
    float dist_y = rs + xs;
    if (f2u(cy[0]) != 0x40c00000u || f2u(dist_y) != 0x40c00001u) {
        fprintf(stderr, "FAIL: distributive CE mismatch canon=0x%08x dist=0x%08x\n",
                f2u(cy[0]), f2u(dist_y));
        return 1;
    }

    enum { N = 2048 };
    float y[N], r[N], x[N], ref_r[N], ref_y[N];
    float scale = u2f(0x3eaaaaabu);
    uint32_t rng = 0x51a1e51au;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        r[i] = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 3.0f;
        rng = rng * 1664525u + 1013904223u;
        x[i] = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 3.0f;
        volatile float sum = r[i] + x[i];
        ref_r[i] = sum;
        ref_y[i] = sum * scale;
    }
    as_if_res_add_scale_neon_loop(y, r, x, N / 4, scale);

    size_t diffs = 0;
    uint64_t h = 14695981039346656037ULL;
    for (int i = 0; i < N; ++i) {
        uint32_t ur = f2u(r[i]), uy = f2u(y[i]);
        if (ur != f2u(ref_r[i]) || uy != f2u(ref_y[i])) ++diffs;
        h ^= ur; h *= 1099511628211ULL;
        h ^= uy; h *= 1099511628211ULL;
    }
    if (diffs != 0) {
        fprintf(stderr, "FAIL: %zu/%d diffs\n", diffs, N);
        return 1;
    }

    enum { REPS = 20000 };
    uint64_t t0 = now_ns();
    for (int rep = 0; rep < REPS; ++rep)
        as_if_res_add_scale_neon_loop(y, r, x, N / 4, scale);
    uint64_t dt = now_ns() - t0;
    double ns_el = (double)dt / ((double)REPS * (double)N);
    printf("res-add-scale-neon: PASS (live .text bytes=%zu/%zu diffs=%zu | CE (r+x)*s=0x%08x vs r*s+x*s=0x%08x | elems=%d diffs=%zu | hash=%016llx | %.4f ns/el)\n",
           sz, sizeof(PROVED_BYTES), byte_diffs, f2u(cy[0]), f2u(dist_y),
           N, diffs, (unsigned long long)h, ns_el);
    return 0;
}
