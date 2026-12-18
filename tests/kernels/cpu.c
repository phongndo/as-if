#include "vectors.h"
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

extern uint32_t as_if_bf16(uint32_t);

#if defined(__x86_64__)
#include <immintrin.h>
#include "live.h"

extern const unsigned char as_if_bf16_end[];

/* Probe the instruction used by ggml's optional AVX-512 BF16 row loop. */
__attribute__((target("avx512bf16,avx512f"), noinline))
static uint16_t hardware_bf16(uint32_t word) {
    __m512 x = _mm512_castsi512_ps(_mm512_set1_epi32((int)word));
    __m512bh pair = _mm512_cvtne2ps_pbh(x, x);
    uint16_t out;
    memcpy(&out, &pair, sizeof out);
    return out;
}
#endif

int main(int argc, char **argv) {
#if defined(__x86_64__)
    if (argc == 3 && !strcmp(argv[1], "--text") && !strcmp(argv[2], "as_if_bf16"))
        return dump_live_text((uintptr_t)as_if_bf16, (uintptr_t)as_if_bf16_end);
#endif
    int all = argc == 2 && !strcmp(argv[1], "--all");
    if (argc != 1 && !all) return 2;
    uint64_t count = all ? UINT64_C(1) << 32 : vector_count;
    for (uint64_t i = 0; i < count; i++) {
        uint32_t x = all ? (uint32_t)i : vector_word((uint32_t)i);
        uint32_t got = as_if_bf16(x), want = expected_bf16(x);
        if (got != want) {
            fprintf(stderr, "CPU x=%08x got=%08x expected=%04x\n", x, got, want);
            return 1;
        }
    }
    printf("CPU: %" PRIu64 " encodings matched the BF16 oracle\n", count);
#if defined(__x86_64__)
    if (__builtin_cpu_supports("avx512bf16") && __builtin_cpu_supports("avx512f")) {
        uint32_t x = 0x00010000;
        printf("Subnormal %08x: exact=%04x VCVTNE2PS2BF16=%04x\n",
               x, as_if_bf16(x), (unsigned)hardware_bf16(x));
    }
#endif
}
