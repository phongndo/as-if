/* Consume norm3.py records, testing strict and inclusive comparisons at
 * neighbors of the independently rounded norm and at fixed threshold words.
 * All input words may be arbitrary bit patterns. */
#include "../../kernels/norm3.h"
#include <fenv.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#if defined(__AVX512F__) && defined(__AVX512DQ__)
static unsigned unequal, tie_lt, tie_gt, tie_eq, sorted, inside, outside;
#define AS_IF_NORM3_NOTE(label, active) ((label) |= (unsigned)(active))
#include "../../kernels/x86_64/norm3.h"
#ifdef LEGACY
#include "../../kernels/x86_64/hypot.h"
#endif
#define SIMD 1
#else
#define SIMD 0
#endif

enum { INF = 0x7f800000u, N = 53 };
typedef struct {
    float x[N], y[N], z[N];
    uint32_t h[N];
} rows;

static uint64_t probes, checked;
static uint32_t nan_radius = 0x7f800001u;

static void fail(const rows *a, size_t i, uint32_t r, int le, const char *method) {
    fprintf(stderr, "norm3 %s failed %08x,%08x,%08x -> %08x %s %08x\n",
            method, as_if_norm3_word(a->x[i]), as_if_norm3_word(a->y[i]),
            as_if_norm3_word(a->z[i]), a->h[i], le ? "<=" : "<", r);
    exit(1);
}

#if SIMD
// Keep the data-dependent tail and the actual API call, even for a short fixture.
__attribute__((noinline)) static void test_masks(as_if_norm3_plan p, int method,
                                                 const rows *a, uint16_t *bits, size_t n) {
    as_if_norm3_masks(p, method, a->x, a->y, a->z, bits, n);
}
#endif

static void check(const rows *a, size_t n, uint32_t r, bool le) {
    float threshold = as_if_norm3_value(r);
    as_if_norm3_plan p = as_if_norm3_prepare(threshold, le);
    uint16_t expected[4] = {0};
    for (size_t i = 0; i < n; ++i) {
        float h = as_if_norm3_value(a->h[i]);
        bool want = le ? h <= threshold : h < threshold;
        if (as_if_norm3_split(p, a->x[i], a->y[i], a->z[i]) != want)
            fail(a, i, r, le, "split");
        if (as_if_norm3_sorted(p, a->x[i], a->y[i], a->z[i]) != want)
            fail(a, i, r, le, "sorted");
        expected[i/16] |= (uint16_t)((unsigned)want << (i % 16));
    }
#if SIMD
    size_t words = (n + 15) / 16;
    for (int j = 0; j < 3; ++j) {
        uint16_t answer[6];
        answer[0] = 0xbafe;
        for (size_t k = 0; k < words; k++) answer[1+k] = (uint16_t)~expected[k];
        answer[words+1] = 0xbeef;
        test_masks(p, j, a, answer+1, n);
        if (answer[0] != 0xbafe || answer[words+1] != 0xbeef) abort();
        for (size_t k = 0; k < words; k++) {
            unsigned diff = answer[1+k] ^ expected[k];
            if (diff) {
                size_t lane = 16*k + __builtin_ctz(diff);
                if (lane >= n) abort();
                fail(a, lane, r, le, (const char *[]){"pair8", "order8", "guard16"}[j]);
            }
        }
    }
#ifdef LEGACY
    if (!le) {
        uint16_t result[4];
        for (size_t k = 0; k < words; k++) result[k] = (uint16_t)~expected[k];
        as_if_hypotf3_lt_array(a->x, a->y, a->z, result, n, threshold);
        for (size_t k = 0; k < words; k++) {
            unsigned diff = result[k] ^ expected[k];
            if (diff) {
                size_t lane = 16*k + __builtin_ctz(diff);
                if (lane >= n) abort();
                fail(a, lane, r, le, "legacy");
            }
        }
    }
#endif
#endif
    probes += n;
}

static void group(const rows *a, size_t n) {
    static const uint32_t fixed[] = {0, 0x80000000u, 1, 2, 0x007fffffu, 0x00800000u,
        0x26000000u, 0x26800000u, 0x3f7fffffu, 0x3f800000u, 0x3f800001u, 0x3f800005u,
        0x5e800000u, 0x5f000000u, 0x7f7fffffu, INF, 0xff800000u, 0xbf800000u, 0xffc12345u};
    for (unsigned le = 0; le <= 1; le++) {
        check(a, n, nan_radius, le);
        for (size_t i = 0; i < sizeof fixed / sizeof *fixed; ++i)
            check(a, n, fixed[i], le);
        for (size_t i = 0; i < n; ++i) {
            uint32_t h = a->h[i];
            if (h > INF) continue;
            check(a, n, h, le);
            if (h > 0) check(a, n, h-1, le);
            if (h < INF) check(a, n, h+1, le);
        }
    }
    checked += n;
}

int main(int argc, char **argv) {
    uint32_t one = 1;
    if (*(const unsigned char *)&one != 1 || fegetround() != FE_TONEAREST) return 2;
    if (argc != 2) return 2;
    char *end;
    uint64_t count = strtoull(argv[1], &end, 10);
    if (!count || *end != '\0') return 2;
    rows a = {0};
    size_t j = 0;
    static const size_t sizes[] = {N, 16, 32, 33, 31, 47, 48, 49, 1, 2, 15, 17, 7, 8, 9};
    group(&a, 0);
    for (;;) {
        size_t n = 0;
        do {
            uint32_t data[4];
            size_t bytes = fread(data, 1, sizeof data, stdin);
            if (!bytes) break;
            if (bytes != sizeof data) return 2;
            a.x[n] = as_if_norm3_value(data[0]);
            a.y[n] = as_if_norm3_value(data[1]);
            a.z[n] = as_if_norm3_value(data[2]);
            a.h[n++] = data[3];
        } while (n < sizes[j]);
        if (!n) break;
        group(&a, n);
        j = (j+1) % (sizeof sizes / sizeof *sizes);
    }
    if (checked != count || !feof(stdin) || ferror(stdin)) return 2;
#if SIMD
    if (!unequal || !tie_lt || !tie_gt || !tie_eq || !sorted || !inside || !outside) {
        fputs("norm3 incomplete vector path coverage\n", stderr);
        return 1;
    }
#endif
    printf("norm3 simd=%u triples=%" PRIu64 " decisions=%" PRIu64 " wrong=0\n",
           SIMD, checked, probes);
    return 0;
}
