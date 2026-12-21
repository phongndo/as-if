/* Forced estimate and heterogeneous-lane tests. The reference is a
 * separately compiled native divide. See AsIf/Optimizations/UpInverse.lean.
 * No fast math. All binary32 products used in the binary64 seed test fit
 * exactly. The subtraction from 1 is exact for the estimates under test. */
#include "up_inverse.h"
#include <fenv.h>
#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void inverse_baseline(const float *, float *, size_t);
void staged_baseline(const float *, float *, size_t);

static void mismatch(const char *test, uint32_t x, uint32_t r, uint32_t got, uint32_t expected) {
    fprintf(stderr, "%s x=%08x r=%08x got=%08x expected=%08x\n", test, x, r, got, expected);
    exit(1);
}

enum { BLOCK = 4096 };

static void mixed(int full) {
    float x[BLOCK], ref[BLOCK], staged[BLOCK];
    uint32_t words[BLOCK];
    /* Every word once when full. An odd multiplier permutes the 32-bit
     * ring. Exercise signed lanes and branch decisions shared by peers. */
    uint64_t stop = UINT64_C(1) << (full ? 32 : 21);
    for (uint64_t b = 0; b < stop; b += BLOCK) {
        for (unsigned k = 0; k < BLOCK; k++)
            words[k] = (uint32_t)(b + k) * 0x9e3779b1u + 0x7f800001u;
        memcpy(x, words, sizeof x);
        inverse_baseline(x, ref, BLOCK);
        staged_baseline(x, staged, BLOCK);
        for (unsigned j = 0; j < BLOCK; j += 16) {
            __m512 v = _mm512_loadu_ps(x + j);
            __m512i inv = _mm512_castps_si512(_mm512_loadu_ps(ref + j));
            __m512i s = _mm512_castps_si512(_mm512_loadu_ps(staged + j));
            __m512i a = _mm512_castps_si512(asif_inverse(v));
            __m512i z = _mm512_castps_si512(asif_staged_fixup(v));
            unsigned bad = _mm512_cmpneq_epi32_mask(a, inv);
            if (bad) {
                int k = __builtin_ctz(bad);
                mismatch("mixed inverse", words[j + k], 0, ((__v16si)a)[k], ((__v16si)inv)[k]);
            }
            bad = _mm512_cmpneq_epi32_mask(z, s);
            if (bad) {
                int k = __builtin_ctz(bad);
                mismatch("mixed staged", words[j + k], 0, ((__v16si)z)[k], ((__v16si)s)[k]);
            }
        }
    }
    printf("mixed=%" PRIu64 " mismatches=0\n", stop);
}

/* At the denominator 2−2/M, replay every binary32 seed on both
 * sides of the sharp bound out through a 1.5 * 2^-12 envelope.
 * A seed need not come from VRCP14PS to test the update. */
static void boundary(void) {
    const uint32_t word = 0x3fffffff;
    uint32_t xx[16], observed[16];
    float x[16], ref[16];
    for (int i = 0; i < 16; i++)
        xx[i] = word;
    memcpy(x, xx, sizeof xx);
    inverse_baseline(x, ref, 16);
    memcpy(observed, ref, sizeof ref);
    uint32_t best = 0;
    double nearest = INFINITY;
    const double u = 0x1p-24;
    const double limit = 4097 * u - 4098 * u * u;
    unsigned failures = 0;
    for (uint32_t b = 0x3effe000; b < 0x3f001000; b += 16) {
        uint32_t seeds[16], answers[16];
        float r[16];
        for (int k = 0; k < 16; k++)
            seeds[k] = b + k;
        memcpy(r, seeds, sizeof r);
        __m512 q = asif_inverse_update(_mm512_loadu_ps(x), _mm512_loadu_ps(r));
        _mm512_storeu_si512(answers, _mm512_castps_si512(q));
        for (int k = 0; k < 16; k++) {
            double error = fabs((double)x[k] * r[k] - 1.0);
            if (observed[k] != 0x3f000001)
                mismatch("reference", word, seeds[k], observed[k], 0x3f000001);
            if (answers[k] == observed[k])
                continue;
            if (error < limit || answers[k] != 0x3f000000)
                mismatch("update", word, seeds[k], answers[k], observed[k]);
            failures++;
            if (error < nearest) {
                best = seeds[k];
                nearest = error;
            }
        }
    }
    if (best != 0x3f000801 || nearest != limit)
        mismatch("first failing seed", word, 0, best, 0x3f000801);
    printf("x=%08x first_failed_seed=%08x error=%a failures=%u/12288\n", word, best, nearest,
           failures);
}

int main(int argc, char **argv) {
    if (argc > 2 || (argc == 2 && strcmp(argv[1], "--full")))
        return 2;
    if (fegetround() != FE_TONEAREST || (_mm_getcsr() & 0xe040))
        return 3;
    boundary();
    mixed(argc == 2);
    return 0;
}
