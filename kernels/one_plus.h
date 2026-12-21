#ifndef AS_IF_ONE_PLUS_H
#define AS_IF_ONE_PLUS_H

// OnePlus.guard in AsIf/Optimizations/OnePlus.lean. Inputs are a count
// and an unsigned nonnegative binary32 cap. Each permitted row inserts
// 1 anywhere among m terms in [+0,u], widens exactly, accumulates from
// +0 in binary64 in order, then narrows to binary32. RN-even throughout,
// gradual underflow, traps masked, no reassociation or excess precision.
// Only value bits are observed. Rejection outside the supported domain.
#include <float.h>
#include <stdint.h>
#include <string.h>

#if (defined(__x86_64__) || defined(__i386__)) && !defined(__SSE2_MATH__)
#error "Ordered reductions on x86 require SSE2 arithmetic"
#endif
#if defined(__FAST_MATH__) || __FINITE_MATH_ONLY__ || FLT_EVAL_METHOD != 0 ||  \
    FLT_RADIX != 2 || FLT_MANT_DIG != 24 || DBL_MANT_DIG != 53
#error "The one-plus guard requires binary32 and binary64 arithmetic"
#endif

static inline int as_if_one_plus(uint32_t m, uint32_t cap) {
  if (m > (1u << 29) || cap >= 0x7f800000)
    return 0;
  if (!m)
    return 1;
  float u;
  memcpy(&u, &cap, sizeof cap);
  // m is exactly representable. At most 24+29 significant bits.
  if ((double)m * u > 0x1.00000008p-24)
    return 0;
  // For m>=1 the first test implies u<=2^-24 (the next binary32
  // number is already too large). Thus the product fits in 57 bits.
  double once = 1.0 + (double)u;
  uint64_t bits;
  memcpy(&bits, &once, sizeof bits);
  return m * (bits - UINT64_C(0x3ff0000000000000)) <= (1u << 28);
}

#endif
