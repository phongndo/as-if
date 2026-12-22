// The scalar core for benchmarks/vmath.py, and a count of differences from it.
#include "../tests/kernels/vmath/functions.h"
#include <stddef.h>

int vmath_expected(const char *function, float *y, const float *x, size_t n) {
  unsigned id = scalar_index(function);
  if (id == sizeof scalar_names / sizeof *scalar_names)
    return 1;
  for (size_t i = 0; i < n; i++)
    y[i] = candidate(id, x[i]);
  return 0;
}

// Position of a word on the line of binary32 values, both zeros at 0.
static int64_t place(uint32_t u) {
  int64_t size = u & 0x7fffffff;
  return u >> 31 ? -size : size;
}

// found[0] words with other bits, found[1] of these with NaN on either side,
// found[2] the largest distance of the others in binary32 steps.
void vmath_compare(const uint32_t *want, const uint32_t *got, size_t n,
                   uint64_t *found) {
  found[0] = found[1] = found[2] = 0;
  for (size_t i = 0; i < n; i++) {
    if (want[i] == got[i])
      continue;
    found[0]++;
    if ((want[i] & 0x7fffffff) > 0x7f800000 ||
        (got[i] & 0x7fffffff) > 0x7f800000) {
      found[1]++;
      continue;
    }
    int64_t d = place(want[i]) - place(got[i]);
    uint64_t steps = (uint64_t)(d < 0 ? -d : d);
    if (steps > found[2])
      found[2] = steps;
  }
}
