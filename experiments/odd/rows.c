/* All input and output arrays contain raw 16-bit words. This also keeps
 * the ABI independent of using half or bfloat registers in the backend. */
#include <stddef.h>
#include <stdint.h>

#define FMA_ROW(name, type)                                                       \
    void name(const uint16_t *restrict a, const uint16_t *restrict b,             \
              const uint16_t *restrict c, uint16_t *restrict dst, size_t n) {     \
        for (size_t i = 0; i < n; ++i) {                                          \
            type x = __builtin_bit_cast(type, a[i]);                             \
            type y = __builtin_bit_cast(type, b[i]);                             \
            type z = __builtin_bit_cast(type, c[i]);                             \
            type r = __builtin_elementwise_fma(x, y, z);                         \
            dst[i] = __builtin_bit_cast(uint16_t, r);                            \
        }                                                                        \
    }

FMA_ROW(half_fma, _Float16)
FMA_ROW(bfloat_fma, __bf16)
