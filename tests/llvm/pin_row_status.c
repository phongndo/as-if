/* MXCSR observer for the altered, nonzero-seeded dot. No external library. */
#include "../../benchmarks/nv_q8_bench.h"
#include <immintrin.h>
#include <stdio.h>
#include <string.h>

extern size_t row(Dot, const uint8_t *, uint8_t *, const uint8_t *, float *, unsigned, unsigned);

size_t ggml(Dot dot, const uint8_t *w, uint8_t *tile, const uint8_t *x, float *y, unsigned blocks,
            unsigned copies) {
    if (tile || copies != 1 || blocks != 8)
        return 0;
    dot((int)blocks * 16, y, 0, w, 0, x, 0, 1);
    return 1;
}

int main(void) {
    const uint8_t w[72] = {0}, x[136] = {0};
    float output[2] = {0};
    uint32_t bits[2];
    if (_mm_getcsr() != 0x1f80 || row(NULL, w, NULL, x, output, 8, 1) != 1)
        return 2;
    memcpy(bits, output, sizeof bits);
    if (_mm_getcsr() != bits[1])
        return 3;
    printf("%08x %08x\n", bits[0], bits[1]);
    return 0;
}
