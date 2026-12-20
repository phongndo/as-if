#define _POSIX_C_SOURCE 200809L
/* Live-silicon binary pinning & verification of `as_if_attn_score_shift_neon_loop`
 * (40-byte raw `.text`, 14th Complete 3-ISA Raw-ELF Equivalence Pillar!). */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_attn_score_shift_neon_loop(float *dst, const float *qk,
                                             size_t n_blocks,
                                             float inv_sqrt_d, float row_max);
extern const uint8_t as_if_attn_score_shift_neon_loop_end[];

static const uint8_t PROVED_BYTES[40] = {
    0x22, 0x01, 0x00, 0xb4, 0x02, 0x04, 0x04, 0x4e, 0x23, 0x04, 0x04, 0x4e,
    0x20, 0x04, 0xc1, 0x3c, 0x40, 0xdc, 0x20, 0x6e, 0x00, 0xd4, 0xa3, 0x4e,
    0x00, 0x04, 0x81, 0x3c, 0x42, 0x04, 0x00, 0xf1, 0x61, 0xff, 0xff, 0x54,
    0xc0, 0x03, 0x5f, 0xd6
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

int main(void) {
    const uint8_t *fn_ptr = (const uint8_t *)(uintptr_t)as_if_attn_score_shift_neon_loop;
    size_t sz = (size_t)(as_if_attn_score_shift_neon_loop_end - fn_ptr);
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

    float ce_qk[4], ce_dst[4];
    float ce_scale = u2f(0x3f800002u);
    float ce_rmax  = u2f(0x3f800004u);
    for (int i = 0; i < 4; ++i) ce_qk[i] = ce_scale;
    as_if_attn_score_shift_neon_loop(ce_dst, ce_qk, 1, ce_scale, ce_rmax);
    float fma_bad = fmaf(ce_scale, ce_scale, -ce_rmax);
    if (f2u(ce_dst[0]) != 0x00000000u || f2u(fma_bad) != 0x29800000u) {
        fprintf(stderr, "FAIL: CE mismatch unfused=0x%08x fma=0x%08x\n",
                f2u(ce_dst[0]), f2u(fma_bad));
        return 1;
    }

    enum { N = 2048 };
    float qk[N], dst[N], ref[N];
    float inv_sqrt_d = u2f(0x3e000000u);
    float row_max    = u2f(0x3f95a2b3u);
    uint32_t rng = 0x51a7f3c9u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        qk[i] = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 16.0f;
        ref[i] = ref_lane(inv_sqrt_d, row_max, qk[i]);
    }
    as_if_attn_score_shift_neon_loop(dst, qk, N / 4, inv_sqrt_d, row_max);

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

    enum { REPS = 20000 };
    uint64_t t0 = now_ns();
    for (int r = 0; r < REPS; ++r)
        as_if_attn_score_shift_neon_loop(dst, qk, N / 4, inv_sqrt_d, row_max);
    double ns_per_el = (double)(now_ns() - t0) / ((double)REPS * (double)N);
    printf("attn-score-shift-neon: PASS (live .text bytes=%zu/%zu diffs=0 | "
           "CE unfused=0x%08x <= 0 vs FMA=+2^-44=0x%08x > 0 | "
           "elems=%d diffs=0 | hash=%016llx | %.4f ns/el)\n",
           sz, sizeof(PROVED_BYTES), f2u(ce_dst[0]), f2u(fma_bad),
           N, (unsigned long long)h, ns_per_el);
    return 0;
}
