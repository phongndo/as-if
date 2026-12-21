// Separate translation unit. The uninstrumented version is also run on
// every row, so injecting the observer cannot mask a value discrepancy.
#include <stdio.h>
#define AS_IF_SQ_VISIT(i, w, m, b, j, q) \
    printf(" %zu/%u/%d/%08x/%08x", i, w, m, (b) + (j), (q) < AS_IF_SQ_N ? (b) + (q) : 0x7f800000u)
#include "ordered_sq.h"

float observe(const float *x, size_t n, float a) {
    return as_if_ordered_sq(x, n, a);
}
