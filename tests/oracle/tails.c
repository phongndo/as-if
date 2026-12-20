// Integer reference for the finite outer branches. See docs/math-tails.md
// for integral bounds, including when a nonzero correction is decisive.
// Link separately so the compiler cannot use a candidate branch as an oracle.
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

enum function {
#define FUNCTION(name) F_##name,
#include "functions.inc"
#undef FUNCTION
};
static const char *const names[] = {
#define FUNCTION(name) #name,
#include "functions.inc"
#undef FUNCTION
};

extern float candidate(unsigned index, float x);
typedef __uint128_t wide;
enum { Sign = 0x80000000u, Inf = 0x7f800000u };
static uint64_t count, wrong, unresolved;
static int failed;

static void check(enum function fn, uint32_t u, uint32_t want) {
  float x;
  memcpy(&x, &u, 4);
  float y = candidate(fn, x);
  uint32_t got;
  memcpy(&got, &y, 4);
  count++;
  if (got != want && wrong++ < 3)
    printf("%s %08x got=%08x want=%08x\n", names[fn], u, got, want);
}

static void finish(enum function fn) {
  printf("%s checked=%" PRIu64 " wrong=%" PRIu64 " unresolved=%" PRIu64 "\n",
         names[fn], count, wrong, unresolved);
  failed |= wrong || unresolved;
  wrong = count = unresolved = 0;
  fflush(stdout);
}

static void tiny_j1(void) {
  for (uint32_t m = 0; m < (1u << 24); ++m) {
    check(F_j1f, m, m / 2);
    check(F_j1f, Sign | m, Sign | (m / 2));
  }
  finish(F_j1f);
}

// Reciprocal in units of 2^-min(e+24+half,149) is T/(2m).
// The nearest value is never an exact tie since (2r+1)m cannot
// equal a power of two in this range.
static void reciprocal(enum function fn, uint32_t start) {
  int half = fn == F_dawsnf;
  for (uint32_t u = start; u < Inf; ++u) {
    int e = (int)(u >> 23) - 127;
    uint64_t m = (u & 0x7fffff) + 0x800000;
    int offset = 125 - e - half;
    uint64_t t = UINT64_C(1) << (48 + (offset < 0 ? offset : 0));
    uint64_t r = (t + m) / (2 * m);
    uint64_t down = t - m * (2 * r - 1), up = m * (2 * r + 1) - t;
    if (fn == F_e1ef && e < 48) {
      uint64_t x = m << (e - 23);
      if ((wide)down * (x + 2) <= t)
        --r;
      else if ((wide)down * (x + 1) < t)
        ++unresolved;
    }
    if (fn == F_trigammaf && e < 48) {
      uint64_t x = m << (e - 23);
      wide p = (wide)2 * up * x;
      if (p <= t)
        ++r;
      else if ((p - t) * x <= t)
        ++unresolved;
    }
    if (fn == F_dawsnf && e < 24) {
      // 1/(2x²) < 2x F(x)-1 < 1/(2x²) + 2/x^4.
      uint64_t m2 = m * m;
      wide p = (wide)up * m2;
      wide lo = (wide)(t / 2) << (2 * (23 - e));
      if (p <= lo)
        ++r;
      else if ((p - lo) * m2 <= ((wide)2 * t << (4 * (23 - e))))
        ++unresolved;
    }
    if (fn == F_exprelf && u < 0x42080000 && down <= 27) {
      // Results for the 12 possible crossings, checked independently
      // by cases.py + Arb. Exactly six are below the midpoint.
      switch (u) {
      case 0x41f00ff1:
      case 0x41f02a3b:
      case 0x41f0ff0f:
      case 0x41fc3237:
      case 0x41fe01ff:
      case 0x41ffffff:
        --r;
        break;
      }
    }
    uint32_t out = (uint32_t)r + (offset > 0 ? ((unsigned)offset << 23) : 0u);
    check(fn, fn == F_exprelf ? Sign | u : u, out);
    if (half)
      check(fn, Sign | u, Sign | out);
  }
  finish(fn);
}

// Integer square and strict lower/upper bounds on the missing logarithm.
// A nonnegative leading exponent >=128 already implies overflow.
static void logs(enum function fn) {
  unsigned half = fn == F_logndtrf;
  for (uint32_t u = 0x4b000000; u < Inf; ++u) {
    unsigned e = (u >> 23) - 127;
    uint64_t m = (u & 0x7fffff) + 0x800000;
    uint64_t sq = m * m;
    unsigned high = sq >> 47;
    unsigned exp = 2 * e + high - half;
    uint32_t result = Inf;
    if (exp < 128) {
      unsigned shift = 23 + high;
      uint32_t r = sq >> shift;
      uint64_t mid = ((uint64_t)2 * r + 1) << (shift - 1);
      if (sq >= mid)
        ++r;
      else if (e < 26) {
        uint64_t delta = (mid - sq) << (2 * (e - 23));
        unsigned lower = 16u << half;
        unsigned upper = (e == 23 ? 18u : 20u) << half;
        if (delta <= lower)
          ++r;
        else if (delta < upper)
          ++unresolved;
      }
      result = ((exp + 126) << 23) + r;
    }
    check(fn, half ? Sign | u : u, Sign | result);
  }
  finish(fn);
}

int main(void) {
  tiny_j1();
  reciprocal(F_trigammaf, 0x50000000);
  reciprocal(F_dawsnf, 0x46800000);
  reciprocal(F_e1ef, 0x4c000000);
  reciprocal(F_exprelf, 0x41f00000);
  logs(F_logndtrf);
  logs(F_logerfcf);
  return failed;
}
