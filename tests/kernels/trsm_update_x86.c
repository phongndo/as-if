/* Live-pinned AMD Zen 5 x86-64 AVX-512F verification & benchmark for our 11th
 * 3-ISA Raw-ELF Equivalence Pillar: Strictly-Unfused TRSM / Cholesky Row-Update
 * (`as_if_trsm_update16_avx512`, 40 B, `AsIf/X86/TRSMUpdate.lean`).
 */
#define _POSIX_C_SOURCE 200809L
#include "live.h"
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

#pragma STDC FP_CONTRACT OFF

extern void as_if_trsm_update16_avx512(float *a, const float *b, float scale);
extern char as_if_trsm_update16_avx512_end[];

static const uint8_t EXPECTED_BYTES[40] = {
    0x62, 0xf2, 0x7d, 0x48, 0x18, 0xd0, 0x62, 0xf1, 0x7c, 0x48, 0x10, 0x07,
    0x62, 0xf1, 0x7c, 0x48, 0x10, 0x0e, 0x62, 0xf1, 0x6c, 0x48, 0x59, 0xc9,
    0x62, 0xf1, 0x7c, 0x48, 0x5c, 0xc1, 0x62, 0xf1, 0x7c, 0x48, 0x11, 0x07,
    0xc5, 0xf8, 0x77, 0xc3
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

int main(int argc, char **argv) {
    if (argc == 3 && strcmp(argv[1], "--text") == 0) {
        if (strcmp(argv[2], "as_if_trsm_update16_avx512") == 0)
            return dump_live_text((uintptr_t)as_if_trsm_update16_avx512,
                                  (uintptr_t)as_if_trsm_update16_avx512_end);
        return 2;
    }

    const uint8_t *mapped = (const uint8_t *)(uintptr_t)as_if_trsm_update16_avx512;
    int byte_diffs = 0;
    for (int i = 0; i < 40; ++i)
        if (mapped[i] != EXPECTED_BYTES[i]) ++byte_diffs;

    /* 1. FNMADD contraction counterexample witness */
    float ta[16], tb[16];
    const float sc_trap = u2f(0x3f800002u);
    for (int i = 0; i < 16; ++i) { ta[i] = 1.0f; tb[i] = u2f(0x3f800002u); }
    as_if_trsm_update16_avx512(ta, tb, sc_trap);
    uint32_t got_trap = f2u(ta[0]);
    uint32_t fma_trap = f2u(fmaf(-sc_trap, tb[0], 1.0f));
    if (got_trap != 0xb5000000u || fma_trap != 0xb5000001u) {
        fprintf(stderr, "FAIL FNMADD trap: got=%08x fma=%08x\n", got_trap, fma_trap);
        return 1;
    }

    /* 2. Canonical 2,048-element cross-silicon bit-exact check */
    enum { N = 2048 };
    float a[N], a0[N], b[N];
    uint32_t seed = 0x71c92a5bu;
    for (int i = 0; i < N; ++i) {
        a0[i] = (float)((int32_t)(rng_next(&seed) & 0xffffu) - 32768) * 0.001953125f;
        b[i]  = (float)((int32_t)(rng_next(&seed) & 0xffffu) - 32768) * 0.001953125f;
        a[i]  = a0[i];
    }
    const float scale = 0.6181640625f;
    for (int i = 0; i < N; i += 16)
        as_if_trsm_update16_avx512(a + i, b + i, scale);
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
    for (int rep = 0; rep < 20000; ++rep) {
        for (int i = 0; i < N; i += 16)
            as_if_trsm_update16_avx512(a + i, b + i, scale);
    }
    double ns_el = (double)(now_ns() - t0) / (20000.0 * (double)N);
    printf("trsm_update16_avx512: mapped_diffs=%d/40 | bit_diffs=%d/%d | hash=%016llx | trap=0x%08x (vs FNMADD 0x%08x) | %.4f ns/el\n",
           byte_diffs, diffs, N, (unsigned long long)h, got_trap, fma_trap, ns_el);
    return (byte_diffs == 0 && diffs == 0) ? 0 : 1;
}
