#ifndef AS_IF_EXP_METHODS_H
#define AS_IF_EXP_METHODS_H
#include <stddef.h>

// Each array method takes a positive multiple of 16 and disjoint buffers.
// Check all returned words, including signs and payloads, on the same input.
typedef void exp_array(const float *restrict, float *restrict, size_t);

#define EXP_POLYS(M, w)                                                        \
  M(rn##w##x1)                                                                 \
  M(rn##w##x2) M(rn##w##x4) M(rn##w##x8) M(rn##w##x16) M(rn##w##x32)
#define EXP_METHODS(M)                                                         \
  M(host)                                                                      \
  M(via64) M(mvec8) M(mvec16) M(old1) M(old16) M(fma4) M(fma8) EXP_POLYS(M, 4) \
      EXP_POLYS(M, 8)
#define DECLARE(f) extern exp_array run_##f;
EXP_METHODS(DECLARE)
#undef DECLARE
#endif
