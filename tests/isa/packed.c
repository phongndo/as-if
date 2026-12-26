#include "../kernels/live.h"
#include "../kernels/vectors.h"
#include <immintrin.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

extern void as_if_bf16_row(const void *, void *, size_t);
extern void as_if_bf16_masked(const void *, void *, size_t);
extern const unsigned char as_if_bf16_row_end[], as_if_bf16_masked_end[];

typedef void observer(const void *, void *, size_t, uint64_t *, uint64_t);
extern observer observe_row, observe_masked;

enum { base = 65, frame = 1728, fields = 75 };

/* Emit one immutable input followed by both actual calls. The shim records
 * ten GPRs, CF/ZF, MXCSR, k1..4, ZMM0..6 and two return observations. */
static int emit(const uint32_t *words, size_t n, uint64_t seed) {
    const size_t layouts[] = {1153, base, base-3};
    observer *const calls[] = {observe_row, observe_masked};
    const uint32_t saved = _mm_getcsr(), mode = 0x1f80 | (seed & 0xe07f);
    _Alignas(64) uint8_t data[frame];
    uint8_t before[frame];
    if (base + 4*n > layouts[0] || layouts[0] + 2*n > frame) return 2;
    memset(before, 0xa5, sizeof before);
    memcpy(before+base, words, 4*n);
    for (size_t l = 0; l < sizeof layouts / sizeof *layouts; ++l) {
        size_t dst = layouts[l], end = dst+2*n;
        printf("%zu %" PRIu64 " %u %zu", n, seed, mode, dst);
        for (size_t i = 0; i < n; ++i) printf(" %u", words[i]);
        for (size_t path = 0; path < sizeof calls / sizeof *calls; ++path) {
            uint64_t out[fields] = {0};
            memcpy(data, before, sizeof data);
            _mm_setcsr(mode);
            calls[path](data+base, data+dst, n, out, seed);
            _mm_setcsr(saved);
            if (memcmp(data, before, dst) || memcmp(data+end, before+end, sizeof data-end)) {
                fprintf(stderr, "frame changed on path %zu, n=%zu dst=%zu\n", path, n, dst);
                return 2;
            }
            out[1] -= (uintptr_t)data;
            out[2] -= (uintptr_t)data;
            for (unsigned i = 0; i < fields; ++i) printf(" %" PRIu64, out[i]);
            for (size_t i = 0; i < n; ++i) {
                uint16_t w;
                memcpy(&w, data+dst+2*i, sizeof w);
                printf(" %u", (unsigned)w);
            }
        }
        putchar('\n');
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc == 3 && !strcmp(argv[1], "--text") && !strcmp(argv[2], "as_if_bf16_row"))
        return dump_live_text((uintptr_t)as_if_bf16_row, (uintptr_t)as_if_bf16_row_end);
    if (argc == 3 && !strcmp(argv[1], "--text") && !strcmp(argv[2], "as_if_bf16_masked"))
        return dump_live_text((uintptr_t)as_if_bf16_masked, (uintptr_t)as_if_bf16_masked_end);
    if (argc != 1) return 2;
    if (!__builtin_cpu_supports("avx512f") || !__builtin_cpu_supports("avx512bw") ||
        !__builtin_cpu_supports("avx512bf16") || !__builtin_cpu_supports("bmi2")) {
        puts("skip");
        return 0;
    }
    uint64_t seed = UINT64_C(0xc001d00ddeadbeef);
    uint32_t words[257];
    for (size_t n = 0; n <= 160; ++n) {
        for (unsigned pattern = 0; pattern < 4; ++pattern) {
            seed = seed * UINT64_C(6364136223846793005) + 1;
            for (size_t i = 0; i < n; ++i) {
                uint32_t v = (uint32_t)seed + (uint32_t)i * 0x9e3779b9u;
                if (pattern == 0) v = (v & 0x807fffff) | 0x40000000;
                if (pattern == 1) v = i < 64 ? 0x7f800001 : (i & 1 ? 0 : 0x807fffff);
                if (pattern == 2) v = vector_word(v % vector_count);
                if (pattern == 3) v = i % 3 == 1 ? (v & 0x807fffff) : v;
                words[i] = v;
            }
            if (emit(words, n, seed)) return 2;
        }
    }
    /* Sweep every position. Force a single signed zero, two zeros in
     * different groups, then opposite-sign subnormals in the second group. */
    for (unsigned kind = 0; kind < 3; ++kind) {
        for (unsigned lane = 0; lane < 64; ++lane) {
            for (unsigned i = 0; i < 131; ++i) words[i] = 0x3f000000 + i*7919;
            if (kind == 0) words[lane] = (lane & 1) << 31;
            if (kind == 1) {
                words[lane] = 0;
                words[127-lane] = 0x80000000;
            }
            if (kind == 2) {
                words[64+lane] = 0x80010000;
                words[64+(lane^32)] = 0x10000;
            }
            if (emit(words, 131, 64*kind+lane)) return 2;
        }
    }
    /* Exercise all sequences of four probe outcomes and a one-word tail.
     * The old routine stops probing after the first failure. */
    for (unsigned mask = 0; mask < 16; ++mask) {
        for (unsigned i = 0; i < 257; ++i) words[i] = 0x3f000000 + i*7919;
        for (unsigned group = 0; group < 4; ++group)
            if (mask & (1u << group)) words[64*group + 17*group] = 0x80010000;
        words[256] = 0x807fffff;
        if (emit(words, 257, 192+mask)) return 2;
    }
    /* Omitting a reread of either +0 is invisible in the final state.
     * Packed.lean alters a decoded load mask for each path on this input. */
    for (unsigned i = 0; i < 64; ++i) words[i] = 0x3f000000 + i*7919;
    words[0] = words[32] = 0;
    if (emit(words, 64, 0xfffa)) return 2;
    return fflush(stdout) || ferror(stdout);
}
