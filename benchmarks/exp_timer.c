#define _POSIX_C_SOURCE 200809L
#include "clock.h"
#include "exp_methods.h"
#include <fenv.h>
#include <xmmintrin.h>

static int rn(void) {
  return fegetround() == FE_TONEAREST && (_mm_getcsr() & 0xffc0) == 0x1f80;
}

uint64_t exp_measure(exp_array *op, const float *x, float *y, size_t n,
                     size_t reps) {
  if (!rn() || !op || !x || !y || x == y || !n || n % 16 || !reps ||
      reps > (UINT64_C(1) << 36))
    abort();
  uint64_t start = ns();
  for (size_t i = 0; i < reps; ++i)
    op(x, y, n);
  uint64_t elapsed = ns() - start;
  if (!rn())
    abort();
  return elapsed;
}
