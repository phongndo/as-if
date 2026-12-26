// The only object that sees the instrumented header. Return the original
// unsigned shift. Never evaluate the potentially undefined signed variant.
#include "shift_probe.h"
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>

static _Thread_local Shifts trace;

static inline void note(unsigned site, uint64_t left, uint64_t count,
                        unsigned width, uint64_t limit) {
  if (site >= SITES || count >= width) {
    fprintf(stderr, "invalid shift site or count at site %u\n", site);
    exit(1);
  }
  const unsigned slot = site / 64;
  const uint64_t bit = UINT64_C(1) << (site % 64);
  trace.seen[slot] |= bit;
  if (left > limit)
    trace.negative[slot] |= bit;
  else if (left > (limit >> count))
    trace.overflow[slot] |= bit;
}

static inline uint32_t probe32(unsigned site, uint32_t x, uint64_t n) {
  note(site, x, n, 32, INT32_MAX);
  return x << n;
}

static inline uint64_t probe64(unsigned site, uint64_t x, uint64_t n) {
  note(site, x, n, 64, INT64_MAX);
  return x << n;
}

#include <shifted.h>

static float (*const entry[])(float) = {
#define FUNCTION(name) as_if_##name##_cr,
#include "functions.inc"
#undef FUNCTION
};

_Static_assert(sizeof(entry) / sizeof(*entry) == Shift_pair, "entry table");
_Static_assert(UINT_MAX == UINT32_MAX && INT_MAX == INT32_MAX, "32-bit int");
_Static_assert((int32_t)UINT32_MAX == -1 && (int64_t)UINT64_MAX == -1,
               "conversions");

const Shifts *observe(unsigned id, float x, uint32_t out[2]) {
  trace = (Shifts){0};
  if (id == Shift_pair) {
    float s = asif_mc_u2f(0x7f800001), c = asif_mc_u2f(0xff800001);
    as_if_sincosf_cr(x, &s, &c);
    out[0] = asif_mc_f2u(s);
    out[1] = asif_mc_f2u(c);
  } else {
    out[0] = asif_mc_f2u(entry[id](x));
  }
  return &trace;
}

// Test the exact observers used above, including block transitions and
// operands whose high bits would be lost by looking only at the result.
const Shifts *single(unsigned site, unsigned width, uint64_t x, uint64_t n,
                     uint64_t *out) {
  trace = (Shifts){0};
  *out = width == 32 ? probe32(site, (uint32_t)x, n) : probe64(site, x, n);
  return &trace;
}
