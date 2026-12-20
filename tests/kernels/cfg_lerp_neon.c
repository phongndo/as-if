#define _POSIX_C_SOURCE 200809L
/* Live-silicon binary pinning & verification of `as_if_cfg_lerp_neon_loop`
 * (44-byte raw `.text`, 20th Complete 3-ISA Raw-ELF Equivalence Pillar!). */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_cfg_lerp_neon_loop(float *dst, const float *uncond, const float *cond,
                                     size_t n_blocks, float w);
extern const uint8_t as_if_cfg_lerp_neon_loop_end[];

static const uint8_t PROVED_BYTES[44] = {
    0x43, 0x01, 0x00, 0xb4, 0x02, 0x04, 0x04, 0x4e, 0x20, 0x04, 0xc1, 0x3c,
    0x41, 0x04, 0xc1, 0x3c, 0x21, 0xd4, 0xa0, 0x4e, 0x41, 0xdc, 0x21, 0x6e,
    0x00, 0xd4, 0x21, 0x4e, 0x00, 0x04, 0x81, 0x3c, 0x63, 0x04, 0x00, 0xf1,
    0x21, 0xff, 0xff, 0x54, 0xc0, 0x03, 0x5f, 0xd6
};

static uint32_t f2u(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
static float    u2f(uint32_t u) { float x; memcpy(&x, &u, 4); return x; }

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static float ref_lane(float w, float u, float c) {
    volatile float d = c - u;
    volatile float p = w * d;
    return u + p;
}

int main(void) {
    const uint8_t *fn_ptr = (const uint8_t *)(uintptr_t)as_if_cfg_lerp_neon_loop;
    size_t sz = (size_t)(as_if_cfg_lerp_neon_loop_end - fn_ptr);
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

    float ce_dst[4], ce_u[4], ce_c[4];
    float ce_w = u2f(0x3f800002u);
    for (int i = 0; i < 4; ++i) { ce_u[i] = -1.0f; ce_c[i] = u2f(0x34800000u); }
    as_if_cfg_lerp_neon_loop(ce_dst, ce_u, ce_c, 1, ce_w);
    float fma_bad = fmaf(ce_w, ce_c[0] - ce_u[0], ce_u[0]);
    if (f2u(ce_dst[0]) != 0x35000000u || f2u(fma_bad) != 0x35000001u) {
        fprintf(stderr, "FAIL: FMA CE mismatch unfused=0x%08x fma=0x%08x\n",
                f2u(ce_dst[0]), f2u(fma_bad));
        return 1;
    }
    float ep_w = u2f(0x3eaaaaabu), ep_a = u2f(0x3f800001u);
    for (int i = 0; i < 4; ++i) { ce_u[i] = ep_a; ce_c[i] = ep_a; }
    as_if_cfg_lerp_neon_loop(ce_dst, ce_u, ce_c, 1, ep_w);
    volatile float omw = 1.0f - ep_w;
    volatile float p0 = omw * ep_a, p1 = ep_w * ep_a;
    float naive_bad = p0 + p1;
    if (f2u(ce_dst[0]) != 0x3f800001u || f2u(naive_bad) != 0x3f800000u) {
        fprintf(stderr, "FAIL: Endpoint CE mismatch exact=0x%08x naive=0x%08x\n",
                f2u(ce_dst[0]), f2u(naive_bad));
        return 1;
    }

    enum { N = 2048 };
    float dst[N], uncond[N], cond[N], ref[N];
    float w = 7.5f;
    uint32_t rng = 0xcf61e295u;
    for (int i = 0; i < N; ++i) {
        rng = rng * 1664525u + 1013904223u;
        uncond[i] = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 2.5f;
        rng = rng * 1664525u + 1013904223u;
        cond[i]   = ((float)(int32_t)(rng >> 8) / 8388608.0f) * 2.5f;
        ref[i]    = ref_lane(w, uncond[i], cond[i]);
    }
    as_if_cfg_lerp_neon_loop(dst, uncond, cond, N / 4, w);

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
        as_if_cfg_lerp_neon_loop(dst, uncond, cond, N / 4, w);
    double ns_per_el = (double)(now_ns() - t0) / ((double)REPS * (double)N);
    printf("cfg-lerp-neon: PASS (live .text bytes=%zu/%zu diffs=0 | "
           "CE unfused=0x%08x vs FMA=0x%08x | EP exact=0x%08x vs naive=0x%08x | "
           "elems=%d diffs=0 | hash=%016llx | %.4f ns/el)\n",
           sz, sizeof(PROVED_BYTES), 0x35000000u, f2u(fma_bad),
           f2u(ce_dst[0]), f2u(naive_bad), N, (unsigned long long)h, ns_per_el);
    return 0;
}
