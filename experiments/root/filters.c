/* The same optimized LLVM input feeds both pipelines. Keep independent
 * elementwise loops; nothing here intends to communicate FP exceptions. */
#include <stddef.h>
#include <stdint.h>

#define FILTER(w, t, name, cond)                                                \
    void root##w##_##name(const t *restrict x, const t *restrict y,             \
                          uint8_t *restrict d, size_t n) {                       \
        (void)y;                                                                \
        for (size_t i = 0; i < n; ++i) {                                        \
            t r = SQRT##w(x[i]);                                                \
            d[i] = (cond);                                                      \
        }                                                                       \
    }

#define SQRT32 __builtin_sqrtf
#define SQRT64 __builtin_sqrt
#define FILTERS(w, t, c)                                                         \
    FILTER(w, t, lt,    r < y[i])                                               \
    FILTER(w, t, gt,    r > y[i])                                               \
    FILTER(w, t, le,    r <= y[i])                                              \
    FILTER(w, t, ge,    r >= y[i])                                              \
    FILTER(w, t, ult,   !(r >= y[i]))                                           \
    FILTER(w, t, ugt,   !(r <= y[i]))                                           \
    FILTER(w, t, ule,   !(r > y[i]))                                            \
    FILTER(w, t, uge,   !(r < y[i]))                                            \
    FILTER(w, t, clt,   r < c)                                                  \
    FILTER(w, t, cgt,   r > c)                                                  \
    FILTER(w, t, rowlt, r < y[0])                                               \
    FILTER(w, t, rowgt, r > y[0])

FILTERS(32, float, 0x1.800002p0f)
FILTERS(64, double, 0x1.8000000000001p0)
