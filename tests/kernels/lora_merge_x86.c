#define _POSIX_C_SOURCE 200809L
/* Live-silicon binary pinning & verification of `as_if_lora_merge16_avx512`
 * (40-byte raw ELF `.text`, 18th Complete 3-ISA Raw-ELF Equivalence Pillar!). */
#include "live.h"
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_lora_merge16_avx512(float *dst, const float *base, const float *delta,
                                      float alpha);
extern const uint8_t as_if_lora_merge16_avx512_end[];

static const uint8_t PROVED_BYTES[40] = {
    0x62, 0xf2, 0x7d, 0x48, 0x18, 0xd0, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x06,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0a, 0x62, 0xf1, 0x6c, 0x48, 0x59, 0xc9,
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

static float ref_lane(float alpha, float base, float delta) {
    volatile float prod = alpha * delta;
    return base + prod;
}

int main(int argc, char **argv) {
    if (argc == 3 && strcmp(argv[1], "--text") == 0) {
        if (strcmp(argv[2], "as_if_lora_merge16_avx512") == 0)
            return dump_live_text((uintptr_t)as_if_lora_merge16_avx512,
                                  (uintptr_t)as_if_lora_merge16_avx512_end);
        return 2;
    }
    const uint8_t *fn_ptr = (const uint8_t *)(uintptr_t)as_if_lora_merge16_avx512;
    size_t sz = (size_t)(as_if_lora_merge16_avx512_end - fn_ptr);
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

    float ce_dst[16], ce_b[16], ce_d[16];
    float ce_alpha = u2f(0x3f800002u);
    for (int i = 0; i < 16; ++i) { ce_b[i] = -1.0f; ce_d[i] = ce_alpha; }
    as_if_lora_merge16_avx512(ce_dst, ce_b, ce_d, ce_alpha);
    float fma_bad = fmaf(ce_alpha, ce_alpha, -1.0f);
    if (f2u(ce_dst[0]) != 0x35000000u || f2u(fma_bad) != 0x35000001u) {
        fprintf(stderr, "FAIL: CE mismatch unfused=0x%08x fma=0x%08x\n",
                f2u(ce_dst[0]), f2u(fma_bad));
        return 1;
    }

    enum { N = 2048 };
    float dst[N], base[N], delta[N], ref[N];
    float alpha = u2f(0x3e800000u); /* 0.25 (lora_alpha=4, rank=16) */
    uint32_t rng = 0x91e4a73bu;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        base[i]  = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 3.0f;
        rng = rng * 1664525u + 1013904223u;
        delta[i] = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 2.0f;
        ref[i]   = ref_lane(alpha, base[i], delta[i]);
    }
    for (int i = 0; i < N; i += 16)
        as_if_lora_merge16_avx512(dst + i, base + i, delta + i, alpha);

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
    for (int r = 0; r < REPS; ++r) {
        for (int i = 0; i < N; i += 16)
            as_if_lora_merge16_avx512(dst + i, base + i, delta + i, alpha);
    }
    double ns_per_el = (double)(now_ns() - t0) / ((double)REPS * (double)N);
    printf("lora-merge-x86: PASS (live .text bytes=%zu/%zu diffs=0 | "
           "CE unfused=0x%08x vs FMA=0x%08x | elems=%d diffs=0 | hash=%016llx | %.4f ns/el)\n",
           sz, sizeof(PROVED_BYTES), f2u(ce_dst[0]), f2u(fma_bad),
           N, (unsigned long long)h, ns_per_el);
    return 0;
}
