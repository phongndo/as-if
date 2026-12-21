#define _POSIX_C_SOURCE 200809L
#include "clock.h"
#include "nv_q8_bench.h"
#include <immintrin.h>

uint64_t measure(Kernel f, Dot dot, const uint8_t *w, uint8_t *tile, const uint8_t *x, float *y,
                 unsigned blocks, unsigned copies, size_t reps) {
#ifdef PIN_PREFIX
    if (!(blocks == 4 || blocks == 8 || blocks == 16 || blocks == 32 || blocks == 64 ||
          blocks == 144) || copies != 1)
        abort();
#else
    if (!(blocks == 144 || blocks == 72) || !(copies == 1 || copies == 64))
        abort();
#endif
    if ((_mm_getcsr() & 0xffc0) != 0x1f80 || !reps || reps > (UINT64_C(1) << 36))
        abort();
    size_t rows = 0;
    uint64_t start = ns();
    for (size_t i = 0; i < reps; ++i)
        rows += f(dot, w, tile, x, y, blocks, copies);
    uint64_t elapsed = ns() - start;
    if (rows != reps * copies * ROWS || (_mm_getcsr() & 0xffc0) != 0x1f80)
        abort();
    return elapsed;
}
