#define _GNU_SOURCE
#include "vectors.h"
#include "live.h"
#include "../../experiments/bf16/packed.h"
#include <immintrin.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

extern row_fn as_if_bf16_masked;

struct kernel {
    row_fn *fn;
    const char *name;
    int flush;
};

static const struct kernel kernels[] = {
    {as_if_bf16_row, "row.S", 0},
    {as_if_bf16_masked, "row_masked.S", 0},
    {packed_integer, "integer", 0}, {packed_lift, "lift", 0},
    {packed_single, "single", 0}, {packed_adaptive, "adaptive", 0},
    {packed_flush, "raw", 1},
#ifdef TRIAL_SCHEDULES
    {pair32, "pair32", 0}, {pair64, "pair64", 0}, {pair128, "pair128", 0},
    {pair256, "pair256", 0}, {single64, "single64", 0}, {single128, "single128", 0},
    {probe32, "probe32", 0}, {probe64, "probe64", 0}, {probe128, "probe128", 0},
#endif
};

enum { paths = sizeof kernels / sizeof *kernels };
static uint64_t compared[paths];

/* Run the test harness itself without AVX-512. */
static int available(void) {
    return __builtin_cpu_supports("avx512f") && __builtin_cpu_supports("avx512dq")
        && __builtin_cpu_supports("avx512bw") && __builtin_cpu_supports("avx512vl")
        && __builtin_cpu_supports("avx512bf16") && __builtin_cpu_supports("bmi2");
}

static uint16_t raw_expected(uint32_t x) {
    return (x & 0x7f800000) ? (uint16_t)expected_bf16(x) : (uint16_t)(x >> 16 & 0x8000);
}

static uint64_t check(const uint32_t *src, uint16_t *dst, size_t n) {
    uint64_t lost = 0;
    static uint16_t exact[vector_count + 32];
    if (n > sizeof exact / sizeof *exact) exit(2);
    for (size_t i = 0; i < n; ++i) exact[i] = (uint16_t)expected_bf16(src[i]);
    for (size_t j = 0; j < paths; ++j) {
        struct kernel k = kernels[j];
        /* Both specifications preserve sign. A skipped store cannot match
         * either answer, even on a row whose correct result is 0xa5a5. */
        for (size_t i = 0; i < n; ++i) dst[i] = exact[i] ^ 0x8000;
        unsigned before = _mm_getcsr();
        k.fn(src, dst, n);
        if (_mm_getcsr() != before) {
            fprintf(stderr, "%s changed MXCSR %x -> %x\n", k.name, before, _mm_getcsr());
            exit(1);
        }
        size_t count = 0;
        for (size_t i = 0; i < n; ++i) {
            uint32_t x = src[i];
            uint16_t want = k.flush ? raw_expected(x) : exact[i];
            if (dst[i] != want) {
                fprintf(stderr, "%s mxcsr=%x n=%zu i=%zu x=%08x got=%04x want=%04x\n",
                        k.name, before, n, i, x, dst[i], want);
                exit(1);
            }
            if (k.flush && dst[i] != exact[i]) ++lost;
            ++count;
        }
        if (count != n) {
            fprintf(stderr, "%s compared %zu of %zu words\n", k.name, count, n);
            exit(1);
        }
        compared[j] += count;
    }
    return lost;
}

static void protect(void *p, size_t n, int perm) {
    if (mprotect(p, n, perm)) { perror("mprotect"); exit(1); }
}

/* Read-only source and guard pages at both ends. Try both start- and
 * end-justified rows, including empty rows at an unmapped boundary. */
static void guards(void) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    if (page < 4096 || page > 1048576) exit(2);
    unsigned char *map = mmap(NULL, 5 * page, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (map == MAP_FAILED) { perror("mmap"); exit(1); }
    unsigned char *in = map + page, *out = map + 3 * page;
    protect(out, page, PROT_READ | PROT_WRITE);
    for (size_t n = 0; n <= 257; ++n) {
        for (int end = 0; end <= 1; ++end) {
            size_t skip = end ? page - 2 * n : 0;
            uint32_t *src = (uint32_t *)(in + (end ? page - 4 * n : 0));
            uint16_t *dst = (uint16_t *)(out + skip);
            protect(in, page, PROT_READ | PROT_WRITE);
            for (size_t i = 0; i < n; ++i) src[i] = vector_word((i * 7919) % vector_count);
            for (size_t i = 31; i < n; i += 32) src[i] = 0x00010000;
            if (n) src[n-1] = 0x807fffff;
            protect(in, page, PROT_READ);
            memset(out, 0x77, page);
            check(src, dst, n);
            for (size_t i = 0; i < page; ++i)
                if ((i < skip || i >= skip + 2 * n) && out[i] != 0x77) {
                    fprintf(stderr, "outside destination changed n=%zu i=%zu\n", n, i);
                    exit(1);
                }
        }
    }
    if (munmap(map, 5 * page)) exit(1);
}

/* Call the assembly symbol at arbitrary byte offsets. Keep the C variants'
 * aligned, restrict-qualified interfaces out of the overlap test. */
extern void pack_bytes(const void *, void *, size_t) __asm__("as_if_bf16_row");
extern void masked_bytes(const void *, void *, size_t) __asm__("as_if_bf16_masked");

static void overlap(void) {
    void (*const pack[])(const void *, void *, size_t) = {pack_bytes, masked_bytes};
    unsigned char input[2304], actual[2304], expected[2304];
    const size_t placements[][2] = {
        {0, 0}, {7, 7}, {17, 16}, {137, 1}, {1059, 3}, {1, 1041},
    };
    for (size_t n = 0; n <= 257; ++n)
        for (size_t j = 0; j < sizeof placements / sizeof *placements; ++j)
            for (unsigned kind = 0; kind < 3; ++kind) {
                size_t a = placements[j][0], d = placements[j][1];
                memset(input, 0xad, sizeof input);
                for (size_t i = 0; i < n; ++i) {
                    uint32_t v = 0x3f000000u + (uint32_t)i * 7919u;
                    if (kind == 1 && i == 95) v = 0x80008001;
                    if (kind == 2) v = vector_word((i * 7919) % vector_count);
                    memcpy(input + a + 4*i, &v, 4);
                }
                memcpy(expected, input, sizeof input);
                for (size_t i = 0; i < n; ++i) {
                    uint32_t v;
                    memcpy(&v, input + a + 4*i, 4);
                    uint16_t y = (uint16_t)expected_bf16(v);
                    memcpy(expected + d + 2*i, &y, 2);
                }
                for (size_t p = 0; p < sizeof pack / sizeof *pack; ++p) {
                    memcpy(actual, input, sizeof input);
                    pack[p](actual + a, actual + d, n);
                    if (memcmp(actual, expected, sizeof expected)) {
                        fprintf(stderr, "overlap path=%zu src=%zu dst=%zu n=%zu kind=%u\n",
                                p, a, d, n, kind);
                        exit(1);
                    }
                }
            }
}

_Alignas(64) static uint32_t src[vector_count + 32];
_Alignas(64) static uint16_t dst[vector_count + 32];

static void modes(void) {
    unsigned saved = _mm_getcsr();
    for (unsigned i = 0; i < vector_count; ++i) src[1+i] = vector_word(i);
    for (unsigned rc = 0; rc < 4; ++rc)
        for (unsigned ftz = 0; ftz < 2; ++ftz)
            for (unsigned daz = 0; daz < 2; ++daz) {
                _mm_setcsr(0x1f80 | (rc << 13) | (ftz << 15) | (daz << 6));
                check(src+1, dst+1, vector_count);
            }
    _mm_setcsr(saved);
}

static int all(void) {
    enum { batch = 65536 };
    uint64_t lost = 0;
    /* Bijection modulo 2^32. Mixed classes within and across vector halves. */
    for (uint64_t base = 0; base < (UINT64_C(1) << 32); base += batch) {
        for (unsigned i = 0; i < batch; ++i)
            src[i] = (uint32_t)(base+i) * 0x9e3779b9u + 0xa5c3e129u;
        lost += check(src, dst, batch);
    }
    for (size_t j = 0; j < paths; ++j) {
        if (compared[j] != (UINT64_C(1) << 32)) {
            fprintf(stderr, "%s compared %" PRIu64 " words\n", kernels[j].name, compared[j]);
            return 1;
        }
    }
    if (lost != 2 * (0x800000 - 0x8001)) {
        fprintf(stderr, "unexpected raw hardware disagreements: %" PRIu64 "\n", lost);
        return 1;
    }
    printf("Packed: all 4294967296 words; raw hardware differs from exact on %" PRIu64 "\n", lost);
    return 0;
}

int main(int argc, char **argv) {
    extern const unsigned char as_if_bf16_row_end[];
    extern const unsigned char as_if_bf16_masked_end[];
    if (argc == 3 && !strcmp(argv[1], "--text") && !strcmp(argv[2], "as_if_bf16_row"))
        return dump_live_text((uintptr_t)as_if_bf16_row, (uintptr_t)as_if_bf16_row_end);
    if (argc == 3 && !strcmp(argv[1], "--text") && !strcmp(argv[2], "as_if_bf16_masked"))
        return dump_live_text((uintptr_t)as_if_bf16_masked, (uintptr_t)as_if_bf16_masked_end);
    if (!available()) {
        puts("Packed: skipped (requires AVX-512 F/DQ/BW/VL/BF16 and BMI2)");
        return argc == 1 ? 0 : 2;
    }
    unsigned row = 0, masked = 0;
    for (size_t j = 0; j < paths; ++j) {
        row += kernels[j].fn == as_if_bf16_row;
        masked += kernels[j].fn == as_if_bf16_masked;
    }
    if (row != 1 || masked != 1) {
        fprintf(stderr, "expected one original and one masked assembly path\n");
        return 1;
    }
    if (argc == 2 && !strcmp(argv[1], "--all")) return all();
    if (argc != 1) return 2;
    guards();
    overlap();
    modes();
    printf("Packed: %zu paths, guards/assembly overlap 0..257, %u probes × 16 MXCSR modes passed\n",
           (size_t)paths, vector_count);
}
