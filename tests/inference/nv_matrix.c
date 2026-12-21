/* Test driver for one matrix. The witness stream contains, in order,
 * dimensions, raw weights, raw activation, exact 2^-20 counts, RN32 bits.
 * Only little-endian machines consume this private test interface.
 * The portable version checks input, packing, and precision decisions. */
#include "nvfp4_cert.h"
#ifdef NV_NATIVE
#include "x86_64/nvfp4.h"
#endif
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(expr)                                                                                \
    do {                                                                                           \
        if (!(expr)) {                                                                             \
            fprintf(stderr, "nv_matrix line %d failed %s\n", __LINE__, #expr);                     \
            exit(1);                                                                               \
        }                                                                                          \
    } while (0)

static void read_bytes(void *p, size_t n) {
    CHECK(fread(p, 1, n, stdin) == n);
}

/* A positive answer or either neighbor, in units of 2^-44. With
 * 1..256 blocks the nonzero magnitude is in [2^-20, 2^35). */
static __uint128_t point(uint32_t word) {
    unsigned e = word >> 23;
    CHECK(e >= 106 && e <= 162);
    return (__uint128_t)((word & 0x7fffff) | 0x800000) << (e - 106);
}

static int rounded(int64_t count, uint32_t word) {
    if (!count)
        return !word;
    if ((word >> 31) != (count < 0))
        return 0;
    uint64_t abs = count < 0 ? 0 - (uint64_t)count : (uint64_t)count;
    __uint128_t twice = (__uint128_t)abs << 25;
    word &= 0x7fffffff;
    if ((word >> 23) < 107 || (word >> 23) > 161)
        return 0;
    __uint128_t center = point(word), lo = point(word - 1) + center, hi = center + point(word + 1);
    return word & 1 ? lo < twice && twice < hi : lo <= twice && twice <= hi;
}

/* Reconstruct scale and lane magnitudes independently from the fields.
 * This code intentionally has no dependency on the kernel's tables. */
static uint32_t scale(unsigned s) {
    unsigned exp = s / 8;
    return exp ? (8 + s % 8) * (1u << (exp - 1)) : s;
}
static unsigned magnitude(unsigned q) {
    q %= 8;
    return q < 2 ? q : (2 + q % 2) * (1u << (q / 2 - 1));
}
static unsigned code(const uint8_t *p, unsigned i) {
    return (p[1 + i / 2] / (i % 2 ? 16 : 1)) % 16;
}
static unsigned valuation(uint64_t x, unsigned ceiling) {
    if (!x)
        return ceiling;
    unsigned d = 0;
    while (!(x & 1)) {
        x /= 2;
        ++d;
    }
    return d;
}

static void check_row(const uint8_t *w, const uint8_t *x, unsigned blocks, int64_t expected) {
    uint64_t sum = 0, small = UINT64_MAX, wsum = 0, wsmall = UINT64_MAX;
    unsigned d = 38, wd = 18;
    int64_t z = 0;
    for (unsigned b = 0; b < blocks; b++) {
        unsigned sw = scale(w[9 * b]), sa = scale(x[9 * b]), v = valuation(sw, 18);
        wsum += sw;
        if (sw && (v < wd || (v == wd && sw < wsmall))) {
            wd = v;
            wsmall = sw;
        }
        for (unsigned j = 0; j < 16; j++) {
            unsigned q = code(w + 9 * b, j), a = code(x + 9 * b, j);
            uint64_t c = (uint64_t)sw * sa * magnitude(q);
            int64_t product = (int64_t)(c * magnitude(a));
            z += ((a ^ q) & 8) ? -product : product;
            sum += c;
            unsigned t = valuation(c, 38);
            if (c && (t < d || (t == d && c < small))) {
                d = t;
                small = c;
            }
        }
    }
    CHECK(z == expected);
    /* Largest odd normalized sums, without the one-pass scan. An odd
     * binary64 witness spends an entire minimal scale block on an odd
     * product instead of a maximal activation block. */
    int fp32 = !sum || ((12 * sum - 9 * small) >> d) < (1u << 24);
    int fp64 = !wsum || ((wsum - wsmall) >> wd) <= 17043521;
    CHECK(asif_nv_fp32(w, x, blocks) == fp32);
    CHECK(asif_nv_fp64(w, blocks) == fp64);
}

/* Check the stored bytes against the logical matrix using a different
 * traversal. Include every row, quadrant and nibble. */
static unsigned check_pack(const AsIfNVMatrix *m, const AsIfNVVector *v, const uint8_t *w,
                           const uint8_t *x, const int64_t *counts) {
    unsigned blocks = m->blocks;
    uint64_t peak = 0, l1 = 0;
    unsigned dw = 14, dx = 14;
    for (size_t i = 0; i < m->rows; i++) {
        const uint8_t *row = w + 9 * blocks * i;
        check_row(row, x, blocks, counts[i]);
        uint64_t absrow = 0;
        for (unsigned b = 0; b < blocks; b++) {
            const uint8_t *p = row + 9 * b;
            const uint8_t *tile = m->packed + (i - i % 16) * blocks * 9;
            unsigned stored = tile[128 * blocks + 16 * b + i % 16];
            unsigned shift = *p < 16 ? 0 : *p / 8 - 1;
            if (*p && shift < dw)
                dw = shift;
            CHECK(stored / 16 == shift && (stored % 16) * (1u << shift) == scale(*p));
            for (unsigned j = 0; j < 16; j++) {
                uint8_t pair = tile[128 * b + 64 * (j / 8) + 4 * (i % 16) + j % 4];
                unsigned value = (pair / (j & 4 ? 16 : 1)) % 16;
                CHECK(value == code(p, j));
                absrow += magnitude(value) * scale(*p);
            }
        }
        if (absrow > l1)
            l1 = absrow;
    }
    for (unsigned b = 0; b < blocks; b++) {
        const uint8_t *p = x + 9 * b;
        const AsIfNVGroup *g = v->group + b;
        unsigned shift = *p < 16 ? 0 : *p / 8 - 1;
        if (*p && shift < dx)
            dx = shift;
        CHECK(g->shift == shift);
        for (unsigned j = 0; j < 16; j++) {
            unsigned q = code(p, j), a = magnitude(q) * scale(*p);
            unsigned s = (g->sign[j / 4] >> (8 * (j % 4))) & 255;
            unsigned u = (g->mag[j / 4] >> (8 * (j % 4))) & 255;
            CHECK(s == (q & 8) && (u << shift) == a);
            if (a > peak)
                peak = a;
        }
    }
    CHECK(m->drop == dw && v->drop == dx && m->l1 == (l1 >> dw) && v->peak == (peak >> dx));
    int use32 = l1 * peak < (UINT64_C(1) << (31 + dw + dx));
    CHECK(asif_nv_narrow(m, v) == use32);
    return (unsigned)use32;
}

#ifdef NV_NATIVE
static unsigned check_result(const AsIfNVMatrix *m, const AsIfNVVector *v, const int64_t *counts,
                         const uint32_t *words, int use32) {
    size_t rows = m->rows;
    float *out = malloc((rows + 2) * 4);
    int64_t *got = malloc((rows + 2) * 8);
    CHECK(out && got && (_mm_getcsr() & 0xffc0) == 0x1f80);
    unsigned paths = 0, writes = 0;
    for (int path = ASIF_NV_AUTO; path <= ASIF_NV_WIDE + 1; path++) {
        int expected = path <= ASIF_NV_WIDE && (path != ASIF_NV_NARROW || use32);
        for (int raw = 0; raw <= 1; raw++) {
            for (size_t i = 0; i < rows + 2; ++i) {
                uint32_t poison = (i && i <= rows) ? ~words[i - 1] : 0xa5a5a5a5u;
                memcpy(out + i, &poison, 4);
                got[i] = INT64_MIN;
            }
            CHECK(!asif_nv_matvec(m, v, out + 1, got + 1, rows - 1, (AsIfNVPath)path));
            /* A successful second call must not erase evidence of a
             * write through the rejected length. */
            for (size_t i = 0; i < rows + 2; ++i) {
                uint32_t poison = (i && i <= rows) ? ~words[i - 1] : 0xa5a5a5a5u;
                CHECK(!memcmp(out + i, &poison, 4) && got[i] == INT64_MIN);
            }
            CHECK(asif_nv_matvec(m, v, out + 1, raw ? got + 1 : NULL, rows, (AsIfNVPath)path) ==
                  expected);
            size_t checked = 0;
            for (size_t i = 0; i < rows + 2; i++) {
                int active = expected && i && i <= rows;
                if (active) {
                    uint32_t bits;
                    memcpy(&bits, out + i, 4);
                    if (bits != words[i - 1] || (raw && got[i] != counts[i - 1]))
                        fprintf(stderr, "path=%d row=%zu bits=%08x expected=%08x\n", path, i - 1,
                                bits, words[i - 1]);
                    CHECK(bits == words[i - 1]);
                    ++checked;
                } else {
                    uint32_t poison = (i && i <= rows) ? ~words[i - 1] : 0xa5a5a5a5u;
                    CHECK(!memcmp(out + i, &poison, 4));
                }
                CHECK(got[i] == (active && raw ? counts[i - 1] : INT64_MIN));
            }
            CHECK(checked == (expected ? rows : 0));
            unsigned bit = 1u << (path * 2 + raw);
            CHECK(!(paths & bit));
            paths |= bit;
            if (checked)
                writes |= bit;
        }
    }
    free(got);
    free(out);
    CHECK(paths == 0x3ff && writes == (use32 ? 0xffu : 0xf3u));
    return (paths << 8) | writes;
}
#endif

int main(void) {
    uint32_t dims[2];
    read_bytes(dims, sizeof dims);
    size_t rows = dims[0];
    unsigned blocks = dims[1];
    CHECK(rows && rows <= 4096 && rows % 16 == 0 && blocks && blocks <= 256);
    size_t n = rows * blocks * 9, k = blocks * 9;
    uint8_t *storage = malloc(n + 2), *w = malloc(n), *x = malloc(k);
    int64_t *counts = malloc(rows * 8);
    uint32_t *words = malloc(rows * 4);
    CHECK(storage && w && x && counts && words);
    read_bytes(w, n);
    read_bytes(x, k);
    read_bytes(counts, rows * 8);
    read_bytes(words, rows * 4);
    CHECK(getchar() == EOF && !ferror(stdin));
    AsIfNVMatrix m;
    AsIfNVVector v;
    memset(storage, 0xa5, n + 2);
    CHECK(asif_nv_pack(&m, storage + 1, n, w, n, rows, blocks));
    CHECK(asif_nv_prepare(&v, x, k));
    CHECK(m.rows == rows && m.blocks == blocks && m.packed == storage + 1 && v.blocks == blocks);
    unsigned use32 = check_pack(&m, &v, w, x, counts);
#ifdef NV_NATIVE
    unsigned checked = check_result(&m, &v, counts, words, (int)use32);
#endif
    for (size_t i = 0; i < rows; ++i) {
        CHECK(rounded(counts[i], words[i]));
        CHECK(!rounded(counts[i], words[i] - 1) && !rounded(counts[i], words[i] + 1));
    }
    CHECK(!asif_nv_prepare(&v, x, k - 1) && !v.blocks);
    x[k - 9] = 127;
    CHECK(!asif_nv_prepare(&v, x, k) && !v.blocks && !asif_nv_fp32(w, x, blocks));
    CHECK(!asif_nv_pack(&m, storage + 1, n - 1, w, n, rows, blocks) && !m.packed);
    w[n - 9] = 255;
    CHECK(!asif_nv_pack(&m, storage + 1, n, w, n, rows, blocks) && !m.packed);
    CHECK(!asif_nv_fp64(w + n - k, blocks));
    CHECK(!asif_nv_bytes(SIZE_MAX - 15, blocks) && !asif_nv_bytes(rows - 1, blocks));
    CHECK(!asif_nv_bytes(rows, 0) && !asif_nv_bytes(rows, 257));
    CHECK(storage[0] == 0xa5 && storage[n + 1] == 0xa5);
    free(words);
    free(counts);
    free(x);
    free(w);
    free(storage);
#ifdef NV_NATIVE
    printf("vnni %zu %u %u %x\n", rows, blocks, use32, checked);
#else
    printf("portable %zu %u %u\n", rows, blocks, use32);
#endif
}
