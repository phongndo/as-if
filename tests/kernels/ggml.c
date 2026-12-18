/* Exercise all three BF16 row entry points of an unmodified ggml build. */
#include "ggml-cpu.h"
#include "vectors.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef void row(const float *, ggml_bf16_t *, int64_t);
static row *const functions[] = {
    ggml_fp32_to_bf16_row_ref, ggml_cpu_fp32_to_bf16, ggml_fp32_to_bf16_row
};
static const char *const names[] = {"ref", "cpu", "public"};
static float x[vector_count];
static ggml_bf16_t y[vector_count + 1];

static void set(size_t i, uint32_t bits) {
    memcpy(x + i, &bits, sizeof bits);
}

static void test(size_t n, int show) {
    for (size_t j = 0; j < 3; ++j) {
        memset(y, 0xa5, (n + 1) * sizeof *y);
        functions[j](x, y, (int64_t)n);
        if (y[n].bits != 0xa5a5) abort();
        for (size_t i = 0; i < n; ++i) {
            uint32_t b;
            memcpy(&b, x + i, sizeof b);
            int flush = j == 2 && i < (n & ~(size_t)31) && !(b & 0x7f800000);
            uint32_t want = flush ? b >> 16 & 0x8000 : expected_bf16(b);
            if (y[i].bits != want) {
                fprintf(stderr, "%s n=%zu i=%zu %08" PRIx32 ": got %04x expected %04x\n",
                        names[j], n, i, b, y[i].bits, want);
                exit(1);
            }
        }
        if (show) printf(" %s=%04x/%04x", names[j], y[0].bits, y[n-1].bits);
    }
    if (show) puts("");
}

int main(void) {
    if (!__builtin_cpu_supports("avx512bf16")) return 2;
    if (ggml_get_type_traits_cpu(GGML_TYPE_BF16)->from_float !=
        (ggml_from_float_t)ggml_cpu_fp32_to_bf16) return 1;
    printf("ggml %s: CPU BF16 trait is ggml_cpu_fp32_to_bf16\n", ggml_version());
    const size_t lengths[] = {31, 32, 33, 63, 64, 65};
    for (size_t i = 0; i < sizeof lengths / sizeof *lengths; ++i) {
        size_t n = lengths[i];
        for (size_t k = 0; k < n; ++k) set(k, 0x3f800000);
        set(0, 0x00010000);
        set(n-1, 0x00010000);
        printf("n=%zu first/last", n);
        test(n, 1);
    }
    for (unsigned i = 0; i < vector_count; ++i) set(i, vector_word(i));
    test(vector_count, 0);
    printf("ggml: 3 paths, %u probes matched their respective contracts\n", vector_count);
}
