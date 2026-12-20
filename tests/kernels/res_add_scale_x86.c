#define _POSIX_C_SOURCE 200809L
/* Live-silicon binary pinning & verification of `as_if_res_add_scale16_avx512`
 * (46-byte raw ELF `.text`, 22nd Complete 3-ISA Raw-ELF Equivalence Pillar!). */
#include "live.h"
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_res_add_scale16_avx512(float *y, float *r, const float *x, float s);
extern const uint8_t as_if_res_add_scale16_avx512_end[];

static const uint8_t PROVED_BYTES[46] = {
    0x62, 0xf2, 0x7d, 0x48, 0x18, 0xd0, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x06,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0a, 0x62, 0xf1, 0x7c, 0x48, 0x58, 0xc1,
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x06, 0x62, 0xf1, 0x7c, 0x48, 0x59, 0xc2,
    0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07, 0xc5, 0xf8, 0x77, 0xc3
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
        if (strcmp(argv[2], "as_if_res_add_scale16_avx512") == 0)
            return dump_live_text((uintptr_t)as_if_res_add_scale16_avx512,
                                  (uintptr_t)as_if_res_add_scale16_avx512_end);
        return 2;
    }
    const uint8_t *fn_ptr = (const uint8_t *)(uintptr_t)as_if_res_add_scale16_avx512;
    size_t sz = (size_t)(as_if_res_add_scale16_avx512_end - fn_ptr);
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

    /* CE: distributive fusion (r*s)+(x*s) diverges from (r+x)*s even for exact s=3.0f! */
    float cy[16], cr[16], cx[16];
    float rv = u2f(0x3f800000u), xv = u2f(0x3f800001u), sv = u2f(0x40400000u);
    for (int i = 0; i < 16; ++i) { cr[i] = rv; cx[i] = xv; cy[i] = 0.0f; }
    as_if_res_add_scale16_avx512(cy, cr, cx, sv);
    volatile float rs = rv * sv, xs = xv * sv;
    float dist_y = rs + xs;
    if (f2u(cy[0]) != 0x40c00000u || f2u(dist_y) != 0x40c00001u) {
        fprintf(stderr, "FAIL: distributive CE mismatch canon=0x%08x dist=0x%08x\n",
                f2u(cy[0]), f2u(dist_y));
        return 1;
    }

    enum { N = 2048 };
    float y[N], r[N], x[N], ref_r[N], ref_y[N];
    float scale = u2f(0x3eaaaaabu); /* ~1/3 */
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
    for (int i = 0; i < N; i += 16)
        as_if_res_add_scale16_avx512(y + i, r + i, x + i, scale);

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
        for (int i = 0; i < N; i += 16)
            as_if_res_add_scale16_avx512(y + i, r + i, x + i, scale);
    uint64_t dt = now_ns() - t0;
    double ns_el = (double)dt / ((double)REPS * (double)N);
    printf("res-add-scale-x86: PASS (live .text bytes=%zu/%zu diffs=%zu | CE (r+x)*s=0x%08x vs r*s+x*s=0x%08x | elems=%d diffs=%zu | hash=%016llx | %.4f ns/el)\n",
           sz, sizeof(PROVED_BYTES), byte_diffs, f2u(cy[0]), f2u(dist_y),
           N, diffs, (unsigned long long)h, ns_el);
    return 0;
}
