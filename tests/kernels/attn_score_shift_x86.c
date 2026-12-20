#define _POSIX_C_SOURCE 200809L
/* Live-silicon binary pinning & verification of `as_if_attn_score_shift16_avx512`
 * (40-byte raw ELF `.text`, 14th Complete 3-ISA Raw-ELF Equivalence Pillar!). */
#include "live.h"
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_attn_score_shift16_avx512(float *dst, const float *qk,
                                            float inv_sqrt_d, float row_max);
extern const uint8_t as_if_attn_score_shift16_avx512_end[];

static const uint8_t PROVED_BYTES[40] = {
    0x62, 0xf2, 0x7d, 0x48, 0x18, 0xd0, 0x62, 0xf2, 0x7d, 0x48, 0x18, 0xd9,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x06, 0x62, 0xf1, 0x6c, 0x48, 0x59, 0xc0,
    0x62, 0xf1, 0x7c, 0x48, 0x5c, 0xc3, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07,
    0xc5, 0xf8, 0x77, 0xc3
};

static uint32_t f2u(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static float    u2f(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static float ref_lane(float inv_sqrt_d, float row_max, float qk) {
    volatile float p = inv_sqrt_d * qk;
    return p - row_max;
}

int main(int argc, char **argv) {
    if (argc == 3 && strcmp(argv[1], "--text") == 0) {
        if (strcmp(argv[2], "as_if_attn_score_shift16_avx512") == 0)
            return dump_live_text((uintptr_t)as_if_attn_score_shift16_avx512,
                                  (uintptr_t)as_if_attn_score_shift16_avx512_end);
        return 2;
    }
    const uint8_t *fn_ptr = (const uint8_t *)(uintptr_t)as_if_attn_score_shift16_avx512;
    size_t sz = (size_t)(as_if_attn_score_shift16_avx512_end - fn_ptr);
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

    /* 1. FlashAttention stability invariant FMA-contraction counterexample */
    float ce_qk[16], ce_dst[16];
    float ce_scale = u2f(0x3f800002u); /* 1 + 2^-22 */
    float ce_rmax  = u2f(0x3f800004u); /* fmul32(1+2^-22, 1+2^-22) = 1 + 2^-21 */
    for (int i = 0; i < 16; ++i) ce_qk[i] = ce_scale;
    as_if_attn_score_shift16_avx512(ce_dst, ce_qk, ce_scale, ce_rmax);
    float fma_bad = fmaf(ce_scale, ce_scale, -ce_rmax);
    if (f2u(ce_dst[0]) != 0x00000000u || f2u(fma_bad) != 0x29800000u) {
        fprintf(stderr, "FAIL: CE mismatch unfused=0x%08x fma=0x%08x\n",
                f2u(ce_dst[0]), f2u(fma_bad));
        return 1;
    }

    /* 2. Canonical 2,048-element cross-ISA verification + FNV-1a hash */
    enum { N = 2048 };
    float qk[N], dst[N], ref[N];
    float inv_sqrt_d = u2f(0x3e000000u); /* 1/sqrt(64) = 0.125 */
    float row_max    = u2f(0x3f95a2b3u);
    uint32_t rng = 0x51a7f3c9u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        qk[i] = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 16.0f;
        ref[i] = ref_lane(inv_sqrt_d, row_max, qk[i]);
    }
    for (int i = 0; i < N; i += 16)
        as_if_attn_score_shift16_avx512(dst + i, qk + i, inv_sqrt_d, row_max);

    size_t diffs = 0;
    uint64_t h = 14695981039346656037ULL;
    for (int i = 0; i < N; ++i) {
        uint32_t u = f2u(dst[i]);
        if (u != f2u(ref[i])) ++diffs;
        h ^= u; h *= 1099511628211ULL;
    }
    if (diffs != 0) {
        fprintf(stderr, "FAIL: %zu/%d diffs\n", diffs, N);
        return 1;
    }

    /* 3. Throughput benchmark (N = 2048 x 20000 reps) */
    enum { REPS = 20000 };
    uint64_t t0 = now_ns();
    for (int r = 0; r < REPS; ++r) {
        for (int i = 0; i < N; i += 16)
            as_if_attn_score_shift16_avx512(dst + i, qk + i, inv_sqrt_d, row_max);
    }
    double ns_per_el = (double)(now_ns() - t0) / ((double)REPS * (double)N);
    printf("attn-score-shift-x86: PASS (live .text bytes=%zu/%zu diffs=0 | "
           "CE unfused=0x%08x <= 0 vs FMA=+2^-44=0x%08x > 0 | "
           "elems=%d diffs=0 | hash=%016llx | %.4f ns/el)\n",
           sz, sizeof(PROVED_BYTES), f2u(ce_dst[0]), f2u(fma_bad),
           N, (unsigned long long)h, ns_per_el);
    return 0;
}
