#define _POSIX_C_SOURCE 200809L
#include "clock.h"
#include "../kernels/x86_64/shifted_sort.h"

typedef void (*Arm)(const float *, uint32_t *, size_t, const uint32_t *);

__attribute__((noinline)) uint64_t measure(Arm run, const float *src, uint32_t *dst, size_t n,
                                           const uint32_t *heap, size_t reps) {
    uint64_t start = ns();
    for (size_t j = 0; j < reps; j++)
        run(src, dst, n, heap);
    return ns() - start;
}

void prepare(const float *src, uint32_t *heap) {
    asif_shifted_heap(src, heap);
}

int environment(void) {
    /* No FTZ or DAZ, RN, exceptions masked. Status flags are unobserved. */
    return (_mm_getcsr() & 0xffc0) == 0x1f80;
}

void reference(const float *src, uint32_t *dst, size_t n, const uint32_t *unused) {
    (void)unused;
    for (size_t i = 0; i < n; ++i) {
        uint32_t count = 0;
        for (size_t j = 0; j < 64; ++j) {
            float v = src[i] - src[j];
            count += (v > -0x1.62e42ep-1f) + (v > 0x1.78b564p-2f);
        }
        dst[i] = count;
    }
}

void inputs(float *src, size_t n, unsigned seed, int raw) {
    uint32_t s = 0x9e3779b9u ^ (seed - 11u);
    const uint32_t fixed[] = {0, 0x80000000u, 1, 0x80000001u, 0x7f800000u, 0xff800000u,
        0x7f800001u, 0xffc01234u, 0x7f7fffffu, 0xff7fffffu, 0xbf317217u, 0xbf317216u,
        0x3ebc5ab2u, 0x3ebc5ab3u, 0x3e45c85au, 0xbdf16acau};
    for (size_t i = 0; i < n; ++i) {
        s ^= s << 13;
        s ^= s >> 17;
        s ^= s << 5;
        if (raw) {
            uint32_t w = i < 32 ? fixed[i%16] : s;
            memcpy(src + i, &w, 4);
        } else src[i] = ((float)(s & 65535u) / 65535.0f) * 8.0f - 4.0f;
    }
}

int same_heap(const float *src) {
    uint32_t sorted[128], ordered[128], both[128];
    asif_count_prepare(src, sorted);
    asif_network_heap(src, ordered, 1);
    asif_network_heap(src, both, 0);
    if (memcmp(ordered, both, sizeof both)) return 0;
    if (ordered[0] != sorted[0]) return 0;
    for (unsigned i = 1; i < 128; ++i) {
        /* In-order index from the leading bit and remaining path. */
        unsigned index = 64;
        unsigned d = 31 - (unsigned)__builtin_clz(i);
        for (unsigned j = 0; j < d; ++j) {
            unsigned step = 32 >> j;
            index = i & (1u << (d-j-1)) ? index + step : index - step;
        }
        if (ordered[i] != sorted[index]) return 0;
    }
    return 1;
}
