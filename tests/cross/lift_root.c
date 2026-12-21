/* Scale-adjusted staged square root. Require native equality on all
 * words, including special values in lanes beside the tiny numbers. */
#include "lift_root.h"
#include <fenv.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void staged_baseline(const float *, float *, size_t);
void root_baseline(const float *, float *, size_t);

static inline void compare(const char *name, __m512 x, __m512 actual, __m512 wanted) {
    __m512i a = _mm512_castps_si512(actual);
    __m512i b = _mm512_castps_si512(wanted);
    unsigned bad = _mm512_cmpneq_epi32_mask(a, b);
    if (bad) {
        int lane = __builtin_ctz(bad);
        fprintf(stderr, "%s lane %d x=%08x got=%08x expected=%08x\n", name, lane,
                ((__v16si)_mm512_castps_si512(x))[lane], ((__v16si)a)[lane], ((__v16si)b)[lane]);
        exit(1);
    }
}

static inline void check(__m512 x, __m512 ref, __m512 root) {
    compare("lift", x, asif_staged_lift(x), ref);
    compare("subtract", x, asif_staged_subtract(x), ref);
    compare("scale", x, asif_staged_scale(x), ref);
    compare("combined", x, asif_staged_combined(x), ref);
    compare("adaptive", x, asif_staged_adaptive(x), ref);
    compare("masked", x, asif_staged_masked(x), ref);
    compare("sqrt", x, asif_sqrt_lift(x), root);
}

enum { BLOCK = 4096 };

static void edges(void) {
    const uint32_t edge[16] = {0,          1,          2,          0x007ffffe,
                               0x007fffff, 0x00800000, 0x00800001, 0x7f800000,
                               0x80000000, 0x80000001, 0x80800000, 0xff800000,
                               0xffc12345, 0x7f800001, 0x407fffff, 0x7f7fffff};
    for (int base = 0; base < 16; base++) {
        float x[16], y[16], z[16];
        unsigned mask = 0;
        for (int i = 0; i < 16; i++) {
            uint32_t word = edge[(base + i) % 16];
            if (word && word < 0x800000)
                mask |= 1u << i;
            memcpy(x + i, &word, 4);
        }
        if (asif_tiny_root_lanes(_mm512_loadu_ps(x)) != mask)
            exit(4);
        staged_baseline(x, y, 16);
        root_baseline(x, z, 16);
        check(_mm512_loadu_ps(x), _mm512_loadu_ps(y), _mm512_loadu_ps(z));
    }
}

static void sweep(int full, int rotate) {
    float x[BLOCK], y[BLOCK], z[BLOCK];
    uint64_t end = UINT64_C(1) << (rotate ? 23 : 32);
    if (!full)
        end = UINT64_C(1) << 19;
    __m512i lanes = _mm512_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15);
    for (uint64_t b = 0; b < end; b += BLOCK) {
        for (unsigned j = 0; j < BLOCK; j++) {
            uint32_t u = (uint32_t)(b + j);
            if (!rotate)
                u = u * 0x9e3779b1u + 0x007fffffu;
            memcpy(x + j, &u, 4);
        }
        staged_baseline(x, y, BLOCK);
        root_baseline(x, z, BLOCK);
        for (int j = 0; j < BLOCK; j += 16) {
            __m512 v = _mm512_loadu_ps(x + j), a = _mm512_loadu_ps(y + j);
            __m512 c = _mm512_loadu_ps(z + j);
            if (rotate) {
                for (int k = 0; k < 16; k++) {
                    __m512i idx = _mm512_add_epi32(lanes, _mm512_set1_epi32(k));
                    check(_mm512_permutexvar_ps(idx, v), _mm512_permutexvar_ps(idx, a),
                          _mm512_permutexvar_ps(idx, c));
                }
            } else {
                check(v, a, c);
            }
        }
    }
    printf("%s words=%" PRIu64 " mismatches=0\n", rotate ? "all rotations" : "permuted", end);
}

int main(int argc, char **argv) {
    if (argc > 2 || (argc == 2 && strcmp(argv[1], "--full")))
        return 2;
    if (fegetround() != FE_TONEAREST || (_mm_getcsr() & 0xffc0) != 0x1f80)
        return 3;
    edges();
    sweep(argc == 2, 1);
    sweep(argc == 2, 0);
    return 0;
}
