#include <immintrin.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "odd_oracle.h"
#include "../kernels/vectors.h"

typedef void row(const uint16_t *, const uint16_t *, const uint16_t *, uint16_t *, size_t);
extern row stock_half_fma, stock_bfloat_fma, opt_half_fma, opt_bfloat_fma;
enum { width = 1024 };
static uint16_t a[width], b[width], c[width], dst[width + 2], stock[width + 2];
static uint64_t count, changed, double_round, flushed;
static uint32_t seed = 0x3988c6a5;

static uint16_t random_word(void) {
    seed ^= seed << 13;
    seed ^= seed >> 17;
    seed ^= seed << 5;
    return (uint16_t)seed;
}

static void error(const char *what, int bf, size_t n, size_t i, uint16_t want, uint16_t got) {
    fprintf(stderr, "%s %s n=%zu i=%zu fma(%04x,%04x,%04x) expected=%04x got=%04x\n",
            bf ? "bf16" : "half", what, n, i, a[i], b[i], c[i], want, got);
    exit(1);
}

static float single(uint16_t x) {
    return __builtin_bit_cast(float, (uint32_t)x << 16);
}

static void check(int bf, size_t n) {
    row *before = bf ? stock_bfloat_fma : stock_half_fma;
    row *after = bf ? opt_bfloat_fma : opt_half_fma;
    memset(dst, 0x5a, sizeof dst);
    memset(stock, 0xa5, sizeof stock);
    before(a, b, c, stock + 1, n);
    after(a, b, c, dst + 1, n);
    if (dst[0] != 0x5a5a || dst[n + 1] != 0x5a5a ||
        stock[0] != 0xa5a5 || stock[n + 1] != 0xa5a5) abort();
    for (size_t i = 0; i < n; i++) {
        uint16_t want = exact_fma(bf, a[i], b[i], c[i]);
        if (!agrees(bf, dst[i + 1], want, a[i], b[i], c[i]))
            error("as-if-odd", bf, n, i, want, dst[i + 1]);
        uint16_t got = stock[i + 1];
        changed += !agrees(bf, got, want, a[i], b[i], c[i]);
        if (bf) {
            float v = __builtin_fmaf(single(a[i]), single(b[i]), single(c[i]));
            uint32_t raw = __builtin_bit_cast(uint32_t, v);
            uint16_t rn = expected_bf16(raw);
            uint16_t hw = (raw & 0x7f800000) ? rn : ((raw >> 16) & 0x8000);
            double_round += !agrees(bf, rn, want, a[i], b[i], c[i]);
            flushed += hw != rn;
            if (!agrees(bf, got, hw, a[i], b[i], c[i]))
                error("stock promotion model", bf, n, i, hw, got);
        } else if (!agrees(bf, got, want, a[i], b[i], c[i])) {
            error("stock", bf, n, i, want, got);
        }
    }
    count += n;
}

static void push(int bf, uint16_t x, uint16_t y, uint16_t z, size_t *n) {
    a[*n] = x;
    b[*n] = y;
    c[*n] = z;
    if (++*n == width) {
        check(bf, *n);
        *n = 0;
    }
}

static void test(int bf) {
    unsigned inf = bf ? 0x7f80 : 0x7c00, one = bf ? 0x3f80 : 0x3c00;
    unsigned normal = bf ? 128 : 1024;
    const uint16_t special[] = {
        0, 1, 2, normal / 2, normal - 1, normal, normal + 1, one - normal,
        one - 1, one, one + 1, one + 3, one + normal / 2, one + normal,
        inf - 2, inf - 1, inf, inf + 1, inf + normal / 2, 0x7fff,
    };
    enum { ns = sizeof special / sizeof special[0] };
    size_t n = 0;
    count = changed = double_round = flushed = 0;
    for (unsigned phase = 0; phase < 4; ++phase) {
        for (size_t len = 0; len <= 129; ++len) {
            for (size_t i = 0; i < len; ++i) {
                switch ((i + phase) & 3) {
                case 0:
                    a[i] = bf ? 0x3fc0 : 0x6e00;
                    b[i] = one + 3;
                    c[i] = bf ? 0x1780 : 0x0400;
                    break;
                case 1: a[i] = 1; b[i] = one; c[i] = 0; break;
                case 2: a[i] = one; b[i] = 1; c[i] = 0; break;
                case 3: a[i] = 0; b[i] = one; c[i] = 1; break;
                }
            }
            check(bf, len);
        }
    }
    for (unsigned i = 0; i < ns; i++)
        for (unsigned j = 0; j < ns; j++)
            for (unsigned k = 0; k < ns; k++)
                for (unsigned s = 0; s < 8; s++)
                    push(bf, special[i] | ((s & 1) << 15), special[j] | ((s & 2) << 14),
                         special[k] | ((s & 4) << 13), &n);
    for (uint32_t x = 0; x < 65536; ++x) {
        for (unsigned i = 0; i < ns; ++i) {
            unsigned y = special[i];
            push(bf, x, y, 1, &n);
            push(bf, y, x, 0x8001, &n);
            push(bf, y, one + 3, x, &n);
        }
        push(bf, x, one, x ^ 0x8000, &n);
    }
    for (uint32_t i = 0; i < (1u << 22); ++i) {
        uint16_t x = random_word(), y = random_word(), z = random_word();
        push(bf, x, y, z, &n);
    }
    if (n) check(bf, n);
    if (bf && (!changed || !double_round || !flushed)) abort();
    printf("odd %s: %" PRIu64 " triples passed, stock differed on %" PRIu64,
           bf ? "bf16" : "half", count, changed);
    if (bf) printf(", nearest-via-f32 differences=%" PRIu64 ", extra flush changes=%" PRIu64,
                   double_round, flushed);
    puts("");
}

int main(void) {
    if ((_mm_getcsr() & 0xffc0) != 0x1f80) return 2;
    test(0);
    test(1);
}
