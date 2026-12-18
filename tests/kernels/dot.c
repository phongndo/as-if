#define _GNU_SOURCE
#include "dot_text.h"
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#ifdef GGML
#include "ggml-cpu.h"
#include "ggml_text.h"
typedef ggml_bf16_t bf;
extern void ggml_vec_dot_bf16(int, float *, size_t, bf *, size_t, bf *, size_t, int);
#else
typedef struct { uint16_t bits; } bf;
#endif
_Static_assert(sizeof(bf) == 2, "BF16");

#define TARGET __attribute__((target("avx512f,avx512dq,avx512bf16"), noinline))

/* Two separate accumulator chains. Store the vectors to memory and add
 * scalars in the order of the pinned dot. Lock down NaN priorities. */
static float reduce(float *x) {
    for (size_t d = 8; d; d /= 2)
        for (size_t i = 0; i < d; ++i)
            __asm__ volatile ("addss %1,%0" : "+x"(x[i]) : "x"(x[i+d]));
    return x[0];
}

static TARGET float reference(const unsigned char *a, const unsigned char *b, size_t k) {
    double sum = 0;
    for (unsigned p = 0; p < 2; ++p) {
        __m512 v = _mm512_setzero_ps();
        for (size_t i = 64*p; i < 2*k; i += 128) {
            __m512i x = _mm512_loadu_si512(a+i);
            __m512i y = _mm512_loadu_si512(b+i);
            __asm__ volatile ("vdpbf16ps %2,%1,%0" : "+v"(v) : "v"(x), "v"(y));
        }
        float row[16];
        _mm512_storeu_ps(row, v);
        double r = reduce(row);
        __asm__ volatile ("addsd %1,%0" : "+x"(sum) : "x"(r));
    }
    return (float)sum;
}

static TARGET void run(const void *a, const void *b, size_t k, float *out) {
    unsigned mode = _mm_getcsr();
    _mm256_storeu_ps(out, as_if_bf16_4x2(a, b, k));
    if (_mm_getcsr() != mode) abort();
    float narrow[8];
    _mm256_storeu_ps(narrow, as_if_bf16_4x2_narrow(a, b, k));
    if (_mm_getcsr() != mode || memcmp(out, narrow, sizeof narrow)) abort();
}

static uint32_t bits(float x) {
    uint32_t y;
    memcpy(&y, &x, sizeof y);
    return y;
}

static TARGET void different(void) {
    bf a[4*128] = {{0}}, b[2*128] = {{0}};
    a[0].bits = b[0].bits = b[64].bits = 0x4580;
    a[32].bits = b[32].bits = 0x3f80;
    a[64].bits = 0xc580;
    float out[8];
    run(a, b, 128, out);
    __m512 v = _mm512_setzero_ps();
    for (unsigned i = 0; i < 128; i += 32)
        v = _mm512_dpbf16_ps(v, (__m512bh)_mm512_loadu_si512(a+i),
                               (__m512bh)_mm512_loadu_si512(b+i));
    if (bits(out[0]) != 0x3f800000 || bits(_mm512_reduce_add_ps(v)) != 0) abort();
#ifdef GGML
    float stock;
    ggml_vec_dot_bf16(128, &stock, 0, a, 0, b, 0, 1);
    if (bits(stock) != bits(out[0])) abort();
#endif
    puts("dot k=128: alternating chains give 1, one chain gives 0");
}

static TARGET void signed_zero(void) {
    bf a[4*64], b[2*64];
    for (size_t j = 0; j < 4*64; ++j) a[j].bits = 0x8080;
    for (size_t j = 0; j < 2*64; ++j) b[j].bits = 0x3f00;
    float out[8];
    run(a, b, 64, out);
    for (size_t j = 0; j < 8; ++j)
        if (bits(out[j]) != 0) abort();
    float chains[2];
    for (size_t p = 0; p < 2; ++p) {
        __m512 acc = _mm512_dpbf16_ps(_mm512_setzero_ps(),
            (__m512bh)_mm512_loadu_si512(a+32*p), (__m512bh)_mm512_loadu_si512(b+32*p));
        float v[16];
        _mm512_storeu_ps(v, acc);
        chains[p] = reduce(v);
        if (bits(chains[p]) != 0x80000000) abort();
    }
    if (bits(chains[0]+chains[1]) != 0x80000000) abort();
#ifdef GGML
    float stock;
    ggml_vec_dot_bf16(64, &stock, 0, a, 0, b, 0, 1);
    if (bits(stock) != 0) abort();
#endif
    puts("dot k=64: two negative-zero chains; dropping the initial +0.0 changes the sign");
}

static size_t calls;
static void check(unsigned char *a, unsigned char *b, size_t k) {
    float want[8], got[8];
    for (size_t j = 0; j < 8; ++j) {
        unsigned char *x = a + 2 * (j%4) * k;
        unsigned char *y = b + 2 * (j/4) * k;
        want[j] = reference(x, y, k);
#ifdef GGML
        if (!(((uintptr_t)x | (uintptr_t)y) & 1)) {
            float stock;
            ggml_vec_dot_bf16((int)k, &stock, 0, (bf *)x, 0, (bf *)y, 0, 1);
            if (bits(stock) != bits(want[j])) {
                fprintf(stderr, "ggml k=%zu j=%zu: %08x != %08x\n", k, j, bits(stock), bits(want[j]));
                exit(1);
            }
        }
#endif
    }
    unsigned old = _mm_getcsr();
    for (unsigned r = 0; r < 4; ++r) {
        unsigned mode = 0x1f80 | (r << 13) | (calls & 63);
        _mm_setcsr(mode);
        run(a, b, k, got);
        if (_mm_getcsr() != mode) abort();
        _mm_setcsr(old);
        for (size_t j = 0; j < 8; ++j)
            if (bits(got[j]) != bits(want[j])) {
                fprintf(stderr, "tile k=%zu j=%zu RC=%u: %08x != %08x\n", k, j, r,
                        bits(got[j]), bits(want[j]));
                exit(1);
            }
        ++calls;
    }
}

static uint16_t input(unsigned kind, size_t i) {
    static uint32_t rng = 0x87d91283;
    rng = rng * 1664525u + 1013904223u;
    uint16_t r = (uint16_t)(rng >> 16);
    switch (kind) {
    case 0: return (r & 0x83ff) | 0x3c00;
    case 1: return r;
    case 2: return (r & 0x80ff) | ((i % 32 < 2) ? 0x7f80 : 0);
    case 3: return (r & 0x807f) | ((i & 32) ? 0x1f80 : 0x2000);
    case 4: return (uint16_t)(i * 197 + 17);
    default: return i % 67 == 0 ? 0xbf80 : 0x3f80;
    }
}

int main(int argc, char **argv) {
#ifdef GGML
    if (argc == 3 && !strcmp(argv[1], "--text") && !strcmp(argv[2], "ggml_vec_dot_bf16"))
        return dump_ggml_dot();
#endif
    if (argc == 3 && !strcmp(argv[1], "--text")) return dump_dot_tile(argv[2]);
    if (!__builtin_cpu_supports("avx512bf16") || !__builtin_cpu_supports("avx512f") ||
        !__builtin_cpu_supports("avx512dq")) {
        puts("dot tile: skipped (requires AVX-512 F/DQ/BF16)");
        return 0;
    }
    if (argc != 1 || (_mm_getcsr() & 0xffc0) != 0x1f80) return 2;
    different();
    signed_zero();
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    if (page < 4096 || page > 1048576) return 2;
    size_t range = 32*page, bytes = 2*range + 3*page;
    unsigned char *map = mmap(NULL, bytes, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (map == MAP_FAILED) return 1;
    unsigned char *lo = map + page, *hi = lo + range + page;
    for (unsigned kind = 0; kind < 6; ++kind) {
        for (unsigned side = 0; side < 2; ++side) {
            unsigned char *p = side ? hi : lo;
            if (mprotect(p, range, PROT_READ | PROT_WRITE)) abort();
            for (size_t i = 0; i < range/2; ++i) {
                bf x = {input(kind, i + side*13)};
                memcpy(p+2*i, &x, 2);
            }
            if (mprotect(p, range, PROT_READ)) abort();
        }
        for (size_t k = 64; k <= 16384; k += k < 2048 ? 64 : 2048) {
            check(lo, hi, k);
            check(lo + range-8*k, hi + range-4*k, k);
            check(lo, lo, k);
            if (8*k + 7 < range) check(lo+7, hi+3, k);
            if (8*k + 2 < range) check(lo+2, hi+62, k);
        }
    }
    if (munmap(map, bytes)) abort();
#ifdef GGML
    puts("aligned rows also matched the linked ggml_vec_dot_bf16");
#endif
    printf("dot tiles: %zu calls each × 8 outputs including read-only guards, aliasing, "
           "misalignment and all four MXCSR rounding controls\n", calls);
}
