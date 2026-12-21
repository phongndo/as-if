/* Binary inputs suffice for fixed comparator networks. Check each
 * merge independently on every pair of sorted binary runs. */
#include "../../kernels/x86_64/shifted_sort.h"
#include <stdio.h>

static void check(const __m512i *v, unsigned n, unsigned zeros) {
    uint32_t words[128];
    memcpy(words, v, n * sizeof(*words));
    for (unsigned i = 0; i < n; ++i) {
        if (words[i] != (i < zeros ? 1u : UINT32_MAX)) {
            fprintf(stderr, "sorting network n=%u zeros=%u index=%u value=%08x\n", n, zeros, i,
                    words[i]);
            exit(1);
        }
    }
}

static void merges(unsigned w) {
    unsigned half = 16 * w;
    for (unsigned a = 0; a <= half; ++a)
        for (unsigned b = 0; b <= half; ++b) {
            uint32_t x[128];
            for (unsigned i = 0; i < half; i++) {
                x[i] = i < a ? 1u : UINT32_MAX;
                x[i + half] = i < b ? 1u : UINT32_MAX;
            }
            __m512i v[8];
            memcpy(v, x, 2 * half * sizeof(*x));
            asif_merge16(v, w);
            check(v, 2 * half, a + b);
        }
}

static void ranks(void) {
    /* Cross bit 31 and test equality at every pivot in mixed lanes. */
    uint32_t a[128], h[128], k[16], count[16];
    const uint32_t origin = 0x7fffffc0u;
    for (unsigned i = 0; i < 128; ++i)
        a[i] = origin + i;
    asif_heap128(a, h);
    for (unsigned start = 0; start < 129; start += 16) {
        for (unsigned j = 0; j < 16; ++j)
            k[j] = origin + (start + j) % 129;
        _mm512_storeu_si512(count, asif_heap_lookup(_mm512_loadu_si512(k), h));
        for (unsigned j = 0; j < 16; ++j)
            if (count[j] != k[j] - origin) {
                fprintf(stderr, "lane %u expected rank %u actual %u\n", j, k[j] - origin, count[j]);
                exit(1);
            }
    }
}

int main(void) {
    ranks();
    for (unsigned i = 0; i <= 65535; i++) {
        const __m512i x =
            _mm512_mask_mov_epi32(_mm512_set1_epi32(-1), (__mmask16)i, _mm512_set1_epi32(1));
        __m512i sorted = asif_sort16(x);
        check(&sorted, 16, (unsigned)__builtin_popcount(i));
    }
    merges(1);
    merges(2);
    merges(4);
    uint32_t seed = 0x9381f41b;
    for (unsigned i = 0; i < 4096; ++i) {
        float y[64];
        for (unsigned j = 0; j < 64; ++j) {
            seed ^= seed << 13;
            seed ^= seed >> 17;
            seed ^= seed << 5;
            uint32_t u = i % 8 == 0 ? seed & 0x80000000u : i % 8 == 1 ? seed | 0x7f800000u : seed;
            memcpy(y + j, &u, 4);
        }
        uint32_t a[128], b[128], all[128], ordered[128];
        asif_count_prepare(y, a);
        asif_heap128(a, b);
        asif_network_heap(y, all, 0);
        asif_network_heap(y, ordered, 1);
        if (memcmp(all, b, sizeof b) || memcmp(ordered, b, sizeof b)) {
            fprintf(stderr, "table disagreement at trial %u\n", i);
            return 1;
        }
    }
    puts("Cutoff sorting passed all binary lanes, all sorted binary merges and random tables");
}
