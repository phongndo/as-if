/* Hardware observations and integer quotient/remainder results for Lean.
 * On this target half and BF16 have no native division. */
#include <immintrin.h>
#include <inttypes.h>
#include <stdio.h>
#include "../llvm/divide_oracle.h"

static uint64_t hardware(unsigned k, uint64_t x, uint64_t y) {
    if (k == 2) {
        __m128 a = _mm_set_ss(__builtin_bit_cast(float, (uint32_t)x));
        __m128 b = _mm_set_ss(__builtin_bit_cast(float, (uint32_t)y));
        return __builtin_bit_cast(uint32_t, _mm_cvtss_f32(_mm_div_ss(a, b)));
    }
    if (k == 3) {
        __m128d a = _mm_set_sd(__builtin_bit_cast(double, x));
        __m128d b = _mm_set_sd(__builtin_bit_cast(double, y));
        return __builtin_bit_cast(uint64_t, _mm_cvtsd_f64(_mm_div_sd(a, b)));
    }
    return 0;
}

int main(void) {
    if ((_mm_getcsr() & 0xffc0u) != 0x1f80) return 2;
    uint64_t seed = UINT64_C(0x5311fe8a1377eda5);
    for (unsigned j = 0; j < 4096; ++j) {
        for (unsigned k = 0; k < 4; ++k) {
            struct format f = formats[k];
            uint64_t mask = 2*f.sign - 1;
            uint64_t x = j < 1024 ? edge(f, j >> 5) : draw(&seed) & mask;
            uint64_t y = j < 1024 ? edge(f, j) : draw(&seed) & mask;
            if (j >= 3072) x = product(f, y, edge(f, j)) + (j % 3) - 1;
            x &= mask;
            printf("%u %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n",
                   k, x, y, quotient(f, x, y), product(f, x, y), hardware(k, x, y));
        }
    }
}
