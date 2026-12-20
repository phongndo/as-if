/* Live-pinned Apple M5 Pro ARM64 NEON verification & benchmark for our 11th
 * 3-ISA Raw-ELF Equivalence Pillar: Strictly-Unfused TRSM / Cholesky Row-Update
 * (`as_if_trsm_update_neon_loop`, 40 B, `AsIf/AArch64/TRSMUpdateNEON.lean`).
 */
#define _POSIX_C_SOURCE 200809L
#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_trsm_update_neon_loop(float *a, const float *b, size_t n_blocks, float scale);

static const uint8_t EXPECTED_BYTES[40] = {
    0x22, 0x01, 0x00, 0xb4, 0x02, 0x04, 0x04, 0x4e, 0x00, 0x00, 0xc0, 0x3d,
    0x21, 0x04, 0xc1, 0x3c, 0x41, 0xdc, 0x21, 0x6e, 0x00, 0xd4, 0xa1, 0x4e,
    0x00, 0x04, 0x81, 0x3c, 0x42, 0x04, 0x00, 0xf1, 0x41, 0xff, 0xff, 0x54,
    0xc0, 0x03, 0x5f, 0xd6
};

static inline uint32_t f2u(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static inline float u2f(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static uint32_t rng_next(uint32_t *s) {
    uint32_t x = *s;
    x ^= x << 13; x ^= x >> 17; x ^= x << 5;
    *s = x;
    return x;
}

int main(void) {
    const uint8_t *mapped = (const uint8_t *)(uintptr_t)as_if_trsm_update_neon_loop;
    int byte_diffs = 0;
    for (int i = 0; i < 40; ++i)
        if (mapped[i] != EXPECTED_BYTES[i]) ++byte_diffs;

    float ta[4], tb[4];
    const float sc_trap = u2f(0x3f800002u);
    for (int i = 0; i < 4; ++i) { ta[i] = 1.0f; tb[i] = u2f(0x3f800002u); }
    as_if_trsm_update_neon_loop(ta, tb, 1, sc_trap);
    uint32_t got_trap = f2u(ta[0]);
    uint32_t fma_trap = f2u(fmaf(-sc_trap, tb[0], 1.0f));
    if (got_trap != 0xb5000000u || fma_trap != 0xb5000001u) {
        fprintf(stderr, "FAIL FNMADD trap: got=%08x fma=%08x\n", got_trap, fma_trap);
        return 1;
    }

    enum { N = 2048 };
    float a[N], a0[N], b[N];
    uint32_t seed = 0x71c92a5bu;
    for (int i = 0; i < N; ++i) {
        a0[i] = (float)((int32_t)(rng_next(&seed) & 0xffffu) - 32768) * 0.001953125f;
        b[i]  = (float)((int32_t)(rng_next(&seed) & 0xffffu) - 32768) * 0.001953125f;
        a[i]  = a0[i];
    }
    const float scale = 0.6181640625f;
    as_if_trsm_update_neon_loop(a, b, N / 4, scale);
    int diffs = 0;
    uint64_t h = 14695981039346656037ULL;
    for (int i = 0; i < N; ++i) {
        float prod = scale * b[i];
        float ref = a0[i] - prod;
        if (f2u(a[i]) != f2u(ref)) ++diffs;
        h ^= f2u(a[i]);
        h *= 1099511628211ULL;
    }

    uint64_t t0 = now_ns();
    for (int rep = 0; rep < 20000; ++rep)
        as_if_trsm_update_neon_loop(a, b, N / 4, scale);
    double ns_el = (double)(now_ns() - t0) / (20000.0 * (double)N);
    printf("trsm_update_neon_loop: mapped_diffs=%d/40 | bit_diffs=%d/%d | hash=%016llx | trap=0x%08x (vs FNMADD 0x%08x) | %.4f ns/el\n",
           byte_diffs, diffs, N, (unsigned long long)h, got_trap, fma_trap, ns_el);
    return (byte_diffs == 0 && diffs == 0) ? 0 : 1;
}
