/* Runtime-invariant threshold control. The input formats and result
 * match the other filters. Compute one exact adjacent-product bound
 * outside the loop, including endpoint handling, then only compare. */
#include "filters.h"
#include "../rms/cut.h"
#include <string.h>

#define ROW(w, type, bits)                                                       \
void hoist_root##w##_rowlt(const type *restrict x, const type *restrict y,        \
                           uint8_t *restrict dst, size_t n) {                    \
    if (!n) return;                                                             \
    if (!(y[0] > 0)) { memset(dst, 0, n); return; }                              \
    bits t = __builtin_bit_cast(bits, y[0]);                                    \
    bits cut = (bits)rms_root_cut(rms##w, t-1);                                  \
    type k = __builtin_bit_cast(type, cut);                                     \
    for (size_t i = 0; i < n; ++i) dst[i] = (x[i] >= 0) & (x[i] <= k);           \
}                                                                               \
void hoist_root##w##_rowgt(const type *restrict x, const type *restrict y,        \
                           uint8_t *restrict dst, size_t n) {                    \
    if (!n) return;                                                             \
    if (y[0] < 0) {                                                             \
        for (size_t i = 0; i < n; ++i) dst[i] = x[i] >= 0;                       \
        return;                                                                 \
    }                                                                           \
    bits t = __builtin_bit_cast(bits, y[0]) & (UINT##w##_MAX >> 1);               \
    if (t >= rms##w.inf) { memset(dst, 0, n); return; }                           \
    bits cut = (bits)rms_root_cut(rms##w, t);                                    \
    type k = __builtin_bit_cast(type, cut);                                     \
    for (size_t i = 0; i < n; ++i) dst[i] = x[i] > k;                            \
}

ROW(32, float, uint32_t)
ROW(64, double, uint64_t)
