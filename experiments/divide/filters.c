/* Compile the same optimized loops before each opt pass. Keep one
 * observable byte per input pair, with arbitrary signs and magnitudes. */
#include <stddef.h>
#include <stdint.h>

#define FILTER(w, t, name, den, cutoff)                                         \
    void filter##w##_##name(const t *restrict x, const t *restrict y,           \
                            uint8_t *restrict d, size_t n, double unused) {      \
        (void)unused;                                                            \
        for (size_t i = 0; i < n; ++i)                                         \
            d[i] = x[i] / (den) > (cutoff);                                     \
    }

#define BOTH(w, t, decimal)                                                      \
    FILTER(w, t, half, y[i], (t)0.5)                                           \
    FILTER(w, t, one, y[i], (t)1.0)                                            \
    FILTER(w, t, decimal3, y[i], decimal)                                      \
    FILTER(w, t, dh, y[i]-x[i], (t)0.5)                                        \
    FILTER(w, t, du, y[i]-x[i], (t)1.0)

BOTH(32, float, 0.3f)
BOTH(64, double, 0.3)
FILTER(32, float, ext, y[i], 0.3)
FILTER(32, float, rpn, y[i], 0.7)
FILTER(32, float, dext, y[i]-x[i], 0x1.0000000000001p-1)
