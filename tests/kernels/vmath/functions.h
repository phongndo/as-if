// The five functions: name, value good to a few units of binary64, for |x| = x.
#ifndef AS_IF_VMATH_FUNCTIONS_H
#define AS_IF_VMATH_FUNCTIONS_H
#include <math.h>
#include <stdint.h>
#include <string.h>

#define VMATH_FUNCTIONS(X)                                                     \
  X(tanhf, tanh(x))                                                            \
  X(softplusf, x > 0 ? x + log1p(exp(-x)) : log1p(exp(x)))                     \
  X(cbrtf, cbrt(x))                                                            \
  X(erff, erf(x))                                                              \
  X(geluf, 0.5 * x * erfc(-x * 0x1.6a09e667f3bcdp-1))

// tests/oracle/candidate.c: the scalar core, built with the flags of its
// ledgers.
float candidate(unsigned index, float x);

static const char *const scalar_names[] = {
#define FUNCTION(name) #name,
#include "../../oracle/functions.inc"
#undef FUNCTION
};

static inline unsigned scalar_index(const char *name) {
  unsigned i = 0;
  while (i < sizeof scalar_names / sizeof *scalar_names &&
         strcmp(scalar_names[i], name))
    i++;
  return i;
}

static inline float from_word(uint32_t u) {
  float f;
  memcpy(&f, &u, 4);
  return f;
}

static inline uint32_t to_word(float f) {
  uint32_t u;
  memcpy(&u, &f, 4);
  return u;
}
#endif
