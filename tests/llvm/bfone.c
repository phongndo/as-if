/* Differential checks of complete rows. The oracle shares no floating
 * arithmetic, bit correction, or midpoint tests with the candidates. */
#define _GNU_SOURCE
#include "odd_oracle.h"
#include "../kernels/vectors.h"
#include <immintrin.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef void row(const uint16_t *, const uint16_t *, const uint16_t *, uint16_t *, size_t);
extern row bfone_bfloat_fma, zen_opt_bfloat_fma, zen_late_bfloat_fma;
extern row v3_opt_bfloat_fma, v3_late_bfloat_fma, v3_stock_bfloat_fma, zen_stock_bfloat_fma;
extern row v3_two_bfloat_fma, zen_two_bfloat_fma;
extern row v3_pack_bfloat_fma, v3_test_bfloat_fma;
extern row zen_pack_bfloat_fma, zen_test_bfloat_fma, zen_dual_bfloat_fma;
extern row v3_force_bfloat_fma, v3_vec_bfloat_fma, v3_words_bfloat_fma, v3_clean_bfloat_fma;
extern row zen_words_bfloat_fma, zen_clean_bfloat_fma;
extern row opt_bfloat_fma, pair_bfloat_fma, integer_bfloat_fma, screen_bfloat_fma;

enum contract { exact, gradual, flush };
static const struct variant {
    const char *name;
    row *run;
    enum contract how;
} variants[] = {
#define ROW(name, how) {#name, name##_bfloat_fma, how}
    ROW(bfone, exact), ROW(zen_opt, exact), ROW(zen_late, exact),
    ROW(v3_opt, exact), ROW(v3_late, exact),
    ROW(v3_pack, exact), ROW(v3_test, exact),
    ROW(zen_pack, exact), ROW(zen_test, exact), ROW(zen_dual, exact),
    ROW(v3_vec, exact), ROW(v3_words, exact), ROW(v3_clean, exact),
    ROW(zen_words, exact), ROW(zen_clean, exact), ROW(v3_force, gradual),
    ROW(v3_stock, gradual), ROW(zen_stock, flush),
    ROW(v3_two, exact), ROW(zen_two, exact),
    ROW(opt, exact), ROW(pair, exact), ROW(integer, exact), ROW(screen, exact),
#undef ROW
};
enum { rows = sizeof variants / sizeof *variants, width = 1024, isa_rows = 15 };

// Each witness appears at every offset in the short forwarded rows.
static const uint16_t witness[][3] = {
    {0x7f60,0x3f92,0x8001}, {0x0940,0x3f81,0x8001}, {0x0003,0x4b01,0x8001},
    {0x3f81,0x3fff,0x3880}, {0x3fc0,0x3f83,0}, {0x6f20,0xc1ca,0xd864},
    {0x42e8,0x62d0,0x010a}, {0xbe40,0xed3a,0x9edc}, {1,0x3f80,0},
    {0x3f80,0x8001,0}, {0,0x3f80,0x807f}, {0x8000,1,0x8000},
    {0x7f81,0xff82,0xffc3}, {0x7f80,0,0}, {0xff80,0x3f80,0x7f80},
    {0x7f7f,0x7f7f,0xff7f},
};
enum { cases = sizeof witness / sizeof *witness };
static const uint16_t edge[] = {
    0, 1, 2, 3, 0x40, 0x7f, 0x80, 0x81, 0x3f00, 0x3f7f, 0x3f80, 0x3f81,
    0x3f83, 0x3fc0, 0x3fff, 0x4000, 0x7f7e, 0x7f7f, 0x7f80, 0x7f81, 0x7fc0, 0x7fff,
};
enum { edges = sizeof edge / sizeof *edge };
static uint16_t a[width], b[width], c[width], output[rows][width + 2];
static uint64_t count, diff[rows];
static uint32_t seed = 0x958f4b17;

static uint16_t next(void) {
    seed ^= seed << 13;
    seed ^= seed >> 17;
    seed ^= seed << 5;
    return (uint16_t)seed;
}

static void known(unsigned i, unsigned j) {
    a[i] = witness[j % cases][0];
    b[i] = witness[j % cases][1];
    c[i] = witness[j % cases][2];
}

static float wide(uint16_t x) {
    return __builtin_bit_cast(float, (uint32_t)x << 16);
}

static void test(size_t n, int emit) {
    for (unsigned j = 0; j < rows; ++j) {
        uint16_t *o = output[j];
        memset(o, 0xad, sizeof output[j]);
        variants[j].run(a, b, c, o + 1, n);
        if ((_mm_getcsr() & 0xffc0) != 0x1f80 || o[0] != 0xadad || o[n + 1] != 0xadad) abort();
    }
    for (size_t i = 0; i < n; ++i) {
        uint16_t ref = exact_fma(1, a[i], b[i], c[i]);
        uint32_t r = __builtin_bit_cast(uint32_t, __builtin_fmaf(wide(a[i]), wide(b[i]), wide(c[i])));
        uint16_t rn = expected_bf16(r), hw = (r & 0x7f800000) ? rn : (r >> 16) & 0x8000;
        if (emit)
            printf("%u %u %u %u %u", (unsigned)a[i], (unsigned)b[i], (unsigned)c[i],
                   r, (unsigned)ref);
        for (unsigned j = 0; j < rows; ++j) {
            const struct variant *v = variants + j;
            uint16_t y = output[j][i + 1];
            uint16_t want = v->how == exact ? ref : v->how == gradual ? rn : hw;
            if (!agrees(1, y, want, a[i], b[i], c[i])) {
                fprintf(stderr, "%s n=%zu i=%zu fma(%04x,%04x,%04x) wide=%08x "
                        "exact=%04x expected=%04x got=%04x\n", v->name, n, i,
                        (unsigned)a[i], (unsigned)b[i], (unsigned)c[i], r,
                        (unsigned)ref, (unsigned)want, (unsigned)y);
                exit(1);
            }
            diff[j] += !agrees(1, y, ref, a[i], b[i], c[i]);
            if (emit && j < isa_rows) printf(" %u", (unsigned)y);
        }
        if (emit) puts("");
    }
    count += n;
}

static void observations(void) {
    // Include scalar-only, vector-only and mixed scalar/vector calls.
    for (unsigned batch = 0; batch < 256; ++batch) {
        unsigned split = batch % 64;
        for (unsigned part = 0; part < 2; ++part) {
            unsigned n = part ? 64 - split : split;
            for (unsigned i = 0; i < n; ++i) {
                a[i] = next();
                b[i] = next();
                c[i] = next();
                if (batch < 32) known(i, i + batch);
                else if (batch < 64) { a[i] = next() & 0x807f; b[i] = 0x3f80; c[i] = 0; }
                else if (batch < 96) { a[i] = 0x3fc0; b[i] = 0x3f83; }
                else if (batch < 128) { b[i] = 0x3f80; c[i] = a[i] ^ 0x8000; }
            }
            test(n, 1);
        }
    }
}

static void samples(void) {
    for (unsigned phase = 0; phase < cases; ++phase)
        for (unsigned n = 0; n <= 129; ++n) {
            for (unsigned i = 0; i < n; ++i) known(i, i + phase);
            test(n, 0);
        }
    size_t n = 0;
    for (unsigned x = 0; x < edges; ++x)
        for (unsigned y = 0; y < edges; ++y)
            for (unsigned z = 0; z < edges; ++z)
                for (unsigned s = 0; s < 8; ++s) {
                    a[n] = edge[x] | ((s & 1) << 15);
                    b[n] = edge[y] | ((s & 2) << 14);
                    c[n] = edge[z] | ((s & 4) << 13);
                    if (++n == width) { test(width, 0); n = 0; }
                }
    if (n) test(n, 0);
    for (unsigned start = 0; start < 65536; start += width)
        for (unsigned j = 0; j < edges * 3 + 1; ++j) {
            for (unsigned i = 0; i < width; ++i) {
                uint16_t x = start + i, v = edge[j % edges];
                switch (j / edges) {
                case 0: a[i] = x; b[i] = v; c[i] = 1; break;
                case 1: a[i] = v; b[i] = x; c[i] = 0x8001; break;
                case 2: a[i] = v; b[i] = 0x3f83; c[i] = x; break;
                default: a[i] = x; b[i] = 0x3f80; c[i] = x ^ 0x8000; break;
                }
            }
            test(width, 0);
        }
    for (unsigned j = 0; j < 4096; ++j) {
        for (unsigned i = 0; i < width; ++i) { a[i] = next(); b[i] = next(); c[i] = next(); }
        test(width, 0);
    }
    printf("bfone: %" PRIu64 " triples per row, %u rows\n", count, rows);
    for (unsigned j = 0; j < rows; ++j) {
        if (!!diff[j] != (variants[j].how != exact)) abort();
        if (diff[j]) printf("  %s differed on %" PRIu64 "\n", variants[j].name, diff[j]);
    }
}

static void guards(void) {
    size_t page = sysconf(_SC_PAGESIZE);
    unsigned char *mem = mmap(NULL, 9*page, PROT_NONE, MAP_ANONYMOUS | MAP_PRIVATE, -1, 0);
    if (mem == MAP_FAILED || page < 2*width) abort();
    uint16_t *p[4];
    for (unsigned j = 0; j < 4; ++j) {
        p[j] = (uint16_t *)(mem + (1 + 2*j)*page);
        if (mprotect(p[j], page, PROT_READ | PROT_WRITE)) abort();
        for (unsigned i = 0; i < page/2; ++i) p[j][i] = next();
        if (j < 3 && mprotect(p[j], page, PROT_READ)) abort();
    }
    unsigned calls = 0;
    for (unsigned n = 0; n <= 257; ++n)
        for (unsigned side = 0; side < 16; ++side) {
            uint16_t *q[4];
            for (unsigned k = 0; k < 4; ++k) q[k] = p[k] + ((side >> k & 1) ? page/2 - n : 0);
            memcpy(a, q[0], 2*n);
            memcpy(b, q[1], 2*n);
            memcpy(c, q[2], 2*n);
            test(n, 0);
            for (unsigned j = 0; j < rows; ++j) for (unsigned pad = 0x55; pad <= 0xaa; pad += 0x55) {
                memset(p[3], pad, page);
                variants[j].run(q[0], q[1], q[2], q[3], n);
                if (memcmp(q[3], output[j] + 1, 2*n)) abort();
                const uint16_t *unused = side & 8 ? p[3] : p[3] + n;
                for (unsigned i = 0; i < page/2 - n; ++i) if (unused[i] != 257*pad) abort();
                if ((_mm_getcsr() & 0xffc0) != 0x1f80) abort();
                ++calls;
            }
        }
    if (munmap(mem, 9*page)) abort();
    printf("bfone: %u protected calls passed, 16 edge placements, two canaries, lengths 0-257\n", calls);
}

// A single halfway lane has to force the accurate path even in the high
// half of the mask or in an overlapping or masked final block. Use both
// addend signs and an exact tie, each needing a different decision from
// the unconditional fast path on at least one of the cases.
static void isolated(void) {
    uint64_t start = count;
    const unsigned ties[] = {0, 1, 3, 4, 5};
    for (unsigned n = 1; n <= 65; ++n) {
        for (unsigned i = 0; i < n; ++i) {
            a[i] = 0x3f80;
            b[i] = 0x3f80;
            c[i] = i & 1 ? 0x8000 : 0x3f80;
        }
        test(n, 0);
        for (unsigned i = 0; i < n; ++i) {
            uint16_t old = c[i];
            for (unsigned t = 0; t < sizeof ties / sizeof *ties; ++t) {
                known(i, ties[t]);
                float r = __builtin_fmaf(wide(a[i]), wide(b[i]), wide(c[i]));
                if ((__builtin_bit_cast(uint32_t, r) & 0xffff) != 0x8000) abort();
                test(n, 0);
            }
            a[i] = b[i] = 0x3f80;
            c[i] = old;
        }
    }
    printf("bfone: %" PRIu64 " additional triples per row, zero or one midpoint\n", count-start);
}

int main(int argc, char **argv) {
    if ((_mm_getcsr() & 0xffc0) != 0x1f80) return 2;
    if (argc == 2 && !strcmp(argv[1], "--emit")) observations();
    else if (argc == 1) { samples(); isolated(); guards(); }
    else return 2;
    return 0;
}
