/* Physical sweep. The independent integer certificate is a separate
 * program. This checks the actual estimate, exceptional dispatch and
 * agreement with native hardware across all exponents and bit patterns.
 * Build this file and the reference as separate translation units. */
#include "up_inverse.h"
#include <fenv.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void staged_baseline(const float *, float *, size_t);

void inverse_baseline(const float *, float *, size_t);

static void fail(const char *test, uint32_t x, uint32_t got, uint32_t want) {
    fprintf(stderr, "%s %08x returned %08x expected %08x\n", test, x, got, want);
    exit(1);
}

static inline void match(const char *test, uint32_t p, __m512 v, __m512i expected) {
    __m512i got = _mm512_castps_si512(v);
    unsigned wrong = _mm512_cmpneq_epi32_mask(got, expected);
    if (wrong) {
        int k = __builtin_ctz(wrong);
        fail(test, p + k, ((__v16si)got)[k], ((__v16si)expected)[k]);
    }
}

enum { BLOCK = 4096 };

int main(int argc, char **argv) {
    if (argc > 2 || (argc == 2 && strcmp(argv[1], "--full")))
        return 2;
    if (fegetround() != FE_TONEAREST || (_mm_getcsr() & 0xe040))
        return 3;
    float input[BLOCK], output[BLOCK], inverses[BLOCK];
    uint64_t direct = 0, plain = 0;
    const __m512i lane = _mm512_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15);
    uint64_t words = 0, eligible = 0, bumped = 0, nofix = 0;
    unsigned examples = 0;
    for (uint64_t b = 0; b < (UINT64_C(1) << 32); b += BLOCK) {
        if (argc == 1 && (b < 0x3f800000 || b >= 0x40800000) && (b & 0x7fffff) != 0 &&
            (b & 0x7fffff) != 0x800000 - BLOCK)
            continue;
        for (int j = 0; j < BLOCK; j += 16)
            _mm512_storeu_si512(input + j, _mm512_add_epi32(_mm512_set1_epi32((int)(b + j)), lane));
        staged_baseline(input, output, BLOCK);
        inverse_baseline(input, inverses, BLOCK);
        words += BLOCK;
        for (int j = 0; j < BLOCK; j += 16) {
            __m512 x = _mm512_loadu_ps(input + j);
            __m512i ref = _mm512_castps_si512(_mm512_loadu_ps(output + j));
            __m512i got = _mm512_castps_si512(asif_staged_root(x));
            unsigned wrong = _mm512_cmpneq_epi32_mask(got, ref);
            if (wrong) {
                int k = __builtin_ctz(wrong);
                fail("checked", (uint32_t)(b + j + k), ((__v16si)got)[k], ((__v16si)ref)[k]);
            }
            __m512i inv = _mm512_loadu_si512(inverses + j);
            uint32_t p = (uint32_t)(b + j);
            match("biased", p, asif_staged_bias(x), ref);
            match("fixup", p, asif_staged_fixup(x), ref);
            match("inverse", p, asif_inverse(x), inv);
            if (p < 0x7f800000) {
                /* Keep the first fifteen nonzero subnormals in the
                 * partial check. Replace just the out-of-domain lane. */
                __mmask16 zero = p == 0 ? 1 : 0;
                __m512 v = _mm512_mask_mov_ps(x, zero, _mm512_set1_ps(1));
                __m512i want = _mm512_mask_mov_epi32(ref, zero, _mm512_set1_epi32(0x3f800000));
                match("partial", p, asif_staged_partial(v), want);
            }
            if (p >= 0x00800000 && p < 0x7e800000) {
                match("positive inverse", p, asif_inverse_positive(x), inv);
                __m512 r = _mm512_rcp14_ps(x);
                const __m512 unit = _mm512_set1_ps(1.0f);
                __m512 g = _mm512_fmadd_ps(r, _mm512_fnmadd_ps(x, r, unit), r);
                __m512 z = _mm512_fmadd_ps(g, _mm512_fnmadd_ps(x, g, unit), g);
                unsigned miss = _mm512_cmpneq_epi32_mask(_mm512_castps_si512(z), inv);
                plain += __builtin_popcount(miss);
                direct += 16;
            }
            int fast = (b >= 0x0c800000 && b < 0x7f800000);
            if (asif_staged_exception(x) != (fast ? 0 : 0xffff))
                return 4;
            if (!fast)
                continue;
            eligible += 16;
            __m512 g;
            __m512 root = asif_root_update(x, _mm512_rsqrt14_ps(x), &g);
            __m512i expected = _mm512_castps_si512(_mm512_sqrt_ps(x));
            wrong = _mm512_cmpneq_epi32_mask(_mm512_castps_si512(root), expected);
            if (wrong) {
                int k = __builtin_ctz(wrong);
                fail("root", (uint32_t)(b + j + k), ((__v16si)_mm512_castps_si512(root))[k],
                     ((__v16si)expected)[k]);
            }
            const __m512 one = _mm512_set1_ps(1);
            __m512 q = _mm512_fmadd_ps(g, _mm512_fnmadd_ps(g, root, one), g);
            __m512i uncorrected = _mm512_castps_si512(q);
            unsigned miss = _mm512_cmpneq_epi32_mask(uncorrected, ref);
            if (miss) {
                if (b >= 0x3f800000 && b < 0x40800000) {
                    for (int k = 0; k < 16; k++)
                        if ((miss >> k) & 1) {
                            if (++examples <= 12)
                                printf("uncorrected %08x %08x %08x\n", (uint32_t)(b + j + k),
                                       ((__v16si)uncorrected)[k], ((__v16si)ref)[k]);
                        }
                }
                nofix += __builtin_popcount(miss);
                __m512i next = _mm512_add_epi32(uncorrected, _mm512_set1_epi32(1));
                bumped += __builtin_popcount(_mm512_cmpeq_epi32_mask(next, got));
            }
        }
    }
    if (argc == 2 && (words != (UINT64_C(1) << 32) || eligible != 0x73000000u))
        return 8;
    if (bumped != nofix || !nofix || !examples)
        return 5;
    /* One rejected lane must also select correct results for its peers. */
    for (int j = 0; j < 16; j++) {
        uint32_t set[16];
        for (int k = 0; k < 16; k++)
            set[k] = (k == j) ? 0x80000000 : 0x407fffff;
        memcpy(input, set, sizeof set);
        staged_baseline(input, output, 16);
        __m512 x = _mm512_loadu_ps(input);
        if (asif_staged_exception(x) != (1u << j))
            return 6;
        _mm512_storeu_ps(input, asif_staged_root(x));
        if (memcmp(input, output, sizeof set))
            return 7;
    }
    if (argc == 2 && direct != 0x7e000000u)
        return 9;
    printf("positive=%" PRIu64 " plain=%" PRIu64 " inverse biased fixup mismatches=0\n", direct,
           plain);
    printf("words=%" PRIu64 " fast=%" PRIu64 " uncorrected=%" PRIu64 " bumps=%" PRIu64
           " mismatches=0\n",
           words, eligible, nofix, bumped);
    return 0;
}
