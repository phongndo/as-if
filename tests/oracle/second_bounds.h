// Compare a candidate's two rounding boundaries with six algebraic
// functions. This calculation uses neither the approximate value from
// second.h nor the block classification. See docs/algebraic-midpoints.md.
#pragma once

#include "second.h"
#include <bit>
#include <cstdint>

namespace second::bounds {

inline bool applies(Function f, uint32_t w) {
  const uint32_t a = w & 0x7fffffff;
  if (!a || a >= 0x7f800000)
    return false;
  switch (f) {
  case F_softsignf:
  case F_hypot1f:
  case F_rcbrtf:
    return true;
  case F_rsqrt1pf:
    return w < 0xbf800000;
  case F_sqrt1pm1f:
    return w <= 0xbf800000;
  case F_lorentz_gammaf:
    return a < 0x3f800000;
  default:
    return false;
  }
}

using Wide = unsigned __int128;

// Positive m * 2^e. Inputs have 24 significant bits at most, midpoints
// 25. The largest product below is m^3 * x with at most 99 bits.
struct Term {
  Wide m;
  int e;

  Term operator*(Term y) const { return {m * y.m, e + y.e}; }

  int top() const {
    const auto hi = uint64_t(m >> 64);
    return e + (hi ? 127 - std::countl_zero(hi) : 63 - std::countl_zero(uint64_t(m)));
  }

  // Scale so the leading bit of a term of order k is at bit 100.
  // Products can also be one order smaller. A difference of aligned
  // products has at most 101 bits and is aligned at its own order.
  Wide aligned(int k) const { return m << (e + 100 - k); }
};

inline int compare(Term a, Term b) {
  const int i = a.top(), j = b.top();
  if (i != j)
    return i < j ? -1 : 1;
  const Wide x = a.aligned(i), y = b.aligned(j);
  return int(x > y) - int(x < y);
}

// Sign of a+b-c. Align only the larger addend with c. Subtraction
// leaves a single term to compare with b, even for a very small b.
inline int sum(Term a, Term b, Term c) {
  if (a.top() < b.top())
    std::swap(a, b);
  const int i = a.top(), k = c.top();
  if (i > k)
    return 1;
  if (k > i + 1)
    return -1;
  const Wide u = a.aligned(k), v = c.aligned(k);
  if (u >= v)
    return 1;
  return compare(b, {v - u, k - 100});
}

// Magnitude of a finite binary32 word. Zero occurs only when making
// the first midpoint. Above the largest finite word use 2^128.
inline Term magnitude(uint32_t w) {
  const int field = int((w >> 23) & 255);
  if (!field)
    return {w & 0x7fffff, -149};
  return {0x800000 | (w & 0x7fffff), field - 150};
}

inline Term above(uint32_t w) {
  const Term a = magnitude(w);
  return {2 * a.m + 1, a.e - 1};
}

// Sign of |f(x)| - b, with b the midpoint above the given output word.
inline int side(Function f, uint32_t w, uint32_t lower) {
  const Term a = magnitude(w), b = above(lower), unit{1, 0};
  switch (f) {
  case F_softsignf:
    return -sum(b, a * b, a);
  case F_rcbrtf:
    return compare(unit, b * b * b * a);
  case F_rsqrt1pf:
    return w >> 31 ? sum(unit, a * b * b, b * b) : -sum(b * b, a * b * b, unit);
  case F_sqrt1pm1f: {
    const Term twice{b.m, b.e + 1};
    if (!(w >> 31))
      return -sum(twice, b * b, a);
    // 1 - sqrt(1-a) <= 1. Squaring 1-b needs a nonnegative operand.
    if (lower >= 0x3f800000)
      return -1;
    return sum(a, b * b, twice);
  }
  case F_hypot1f:
    return sum(unit, a * a, b * b);
  case F_lorentz_gammaf:
    return sum(unit, a * a * b * b, b * b);
  default:
    std::abort();
  }
}

struct Verdict {
  int lower, upper;
  bool accept;
};

// The caller excludes special inputs and nonfinite candidates.
// These functions have finite magnitude on this domain. None can
// overflow to infinity, even for the largest argument of hypot1f.
inline Verdict decide(Function f, uint32_t w, uint32_t candidate) {
  const uint32_t y = candidate & 0x7fffffff;
  const int lo = y ? side(f, w, y - 1) : 1, hi = side(f, w, y);
  const bool signedResult = f == F_softsignf || f == F_rcbrtf || f == F_sqrt1pm1f;
  const bool sign = (candidate >> 31) == (signedResult && (w >> 31));
  const bool even = !(y & 1);
  return {lo, hi, sign && (lo > 0 || (even && !lo)) && (hi < 0 || (even && !hi))};
}

} // namespace second::bounds
