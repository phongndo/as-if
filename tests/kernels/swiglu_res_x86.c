#define _POSIX_C_SOURCE 200809L
/* Live-silicon binary pinning & verification of `as_if_swiglu_res16_avx512`
 * (40-byte raw ELF `.text`, 16th Complete 3-ISA Raw-ELF Equivalence Pillar!). */
#include "live.h"
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_swiglu_res16_avx512(float *res, const float *gate, const float *up);
extern const uint8_t as_if_swiglu_res16_avx512_end[];

static const uint8_t PROVED_BYTES[40] = {
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x07, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0e,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x12, 0x62, 0xf1, 0x74, 0x48, 0x59, 0xca,
    0x62, 0xf1, 0x7c, 0x48, 0x58, 0xc1, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07,
    0xc5, 0xf8, 0x77, 0xc3
};

static uint32_t f2u(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static float    u2f(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static float ref_lane(float res, float gate, float up) {
    volatile float p = gate * up;
    return res + p;
}

int main(int argc, char **argv) {
    if (argc == 3 && strcmp(argv[1], "--text") == 0) {
        if (strcmp(argv[2], "as_if_swiglu_res16_avx512") == 0)
            return dump_live_text((uintptr_t)as_if_swiglu_res16_avx512,
                                  (uintptr_t)as_if_swiglu_res16_avx512_end);
        return 2;
    }
    const uint8_t *fn_ptr = (const uint8_t *)(uintptr_t)as_if_swiglu_res16_avx512;
    size_t sz = (size_t)(as_if_swiglu_res16_avx512_end - fn_ptr);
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

    float ce_r[16], ce_g[16], ce_u[16];
    float ce_gu = u2f(0x3f800002u);
    for (int i = 0; i < 16; ++i) { ce_r[i] = -1.0f; ce_g[i] = ce_gu; ce_u[i] = ce_gu; }
    as_if_swiglu_res16_avx512(ce_r, ce_g, ce_u);
    float fma_bad = fmaf(ce_gu, ce_gu, -1.0f);
    if (f2u(ce_r[0]) != 0x35000000u || f2u(fma_bad) != 0x35000001u) {
        fprintf(stderr, "FAIL: CE mismatch unfused=0x%08x fma=0x%08x\n",
                f2u(ce_r[0]), f2u(fma_bad));
        return 1;
    }

    enum { N = 2048 };
    float res[N], gate[N], up[N], ref[N];
    uint32_t rng = 0x9b4d1e73u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        res[i]  = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 4.0f;
        rng = rng * 1664525u + 1013904223u;
        gate[i] = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 2.0f;
        rng = rng * 1664525u + 1013904223u;
        up[i]   = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 2.0f;
        ref[i]  = ref_lane(res[i], gate[i], up[i]);
    }
    for (int i = 0; i < N; i += 16)
        as_if_swiglu_res16_avx512(res + i, gate + i, up + i);

    size_t diffs = 0;
    uint64_t h = 14695981039346656037ULL;
    for (int i = 0; i < N; ++i) {
        uint32_t u = f2u(res[i]);
        if (u != f2u(ref[i])) ++diffs;
        h ^= u; h *= 1099511628211ULL;
    }
    if (diffs != 0) {
        fprintf(stderr, "FAIL: %zu/%d diffs\n", diffs, N);
        return 1;
    }

    enum { REPS = 20000 };
    uint64_t t0 = now_ns();
    for (int r = 0; r < REPS; ++r) {
        for (int i = 0; i < N; i += 16)
            as_if_swiglu_res16_avx512(res + i, gate + i, up + i);
    }
    double ns_per_el = (double)(now_ns() - t0) / ((double)REPS * (double)N);
    printf("swiglu-res-x86: PASS (live .text bytes=%zu/%zu diffs=0 | "
           "CE unfused=0x%08x vs FMA=0x%08x | elems=%d diffs=0 | hash=%016llx | %.4f ns/el)\n",
           sz, sizeof(PROVED_BYTES), f2u(ce_r[0]), f2u(fma_bad),
           N, (unsigned long long)h, ns_per_el);
    return 0;
}
