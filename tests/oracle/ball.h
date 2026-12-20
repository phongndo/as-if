// Small value-type wrapper for real Arb enclosures. Every nonexact
// operation uses the current refinement precision, in bits.
#pragma once
#include <mpfr.h> // Enable the MPFR interface in the FLINT headers below.

#include <cstdlib>
#include <flint/acb.h>
#include <flint/arb_hypgeom.h>

namespace reference {
inline thread_local slong precision = 96;

struct Ball {
  arb_t v;
  Ball() { arb_init(v); }
  Ball(double x) : Ball() { arb_set_d(v, x); }
  Ball(const Ball &x) : Ball() { arb_set(v, x.v); }
  Ball &operator=(const Ball &x) {
    arb_set(v, x.v);
    return *this;
  }
  ~Ball() { arb_clear(v); }
};

template <auto op> Ball unary(const Ball &a) {
  Ball b;
  op(b.v, a.v, precision);
  return b;
}

template <auto op> Ball binary(const Ball &a, const Ball &b) {
  Ball c;
  op(c.v, a.v, b.v, precision);
  return c;
}

inline Ball operator-(const Ball &x) {
  Ball y;
  arb_neg(y.v, x.v);
  return y;
}
inline Ball operator+(const Ball &a, const Ball &b) {
  return binary<arb_add>(a, b);
}
inline Ball operator-(const Ball &a, const Ball &b) {
  return binary<arb_sub>(a, b);
}
inline Ball operator*(const Ball &a, const Ball &b) {
  return binary<arb_mul>(a, b);
}
inline Ball operator/(const Ball &a, const Ball &b) {
  return binary<arb_div>(a, b);
}

inline Ball pi() {
  Ball y;
  arb_const_pi(y.v, precision);
  return y;
}

inline Ball cubeRoot(const Ball &a) {
  Ball b;
  arb_root_ui(b.v, a.v, 3, precision);
  return b;
}

inline Ball trigamma(const Ball &x) {
  acb_t y, order;
  acb_init(y);
  acb_init(order);
  acb_one(order);
  acb_set_arb(y, x.v);
  acb_polygamma(y, order, y, precision);
  Ball b;
  arb_set(b.v, acb_realref(y));
  acb_clear(order);
  acb_clear(y);
  return b;
}

inline Ball lambertW(const Ball &x) {
  Ball b;
  arb_lambertw(b.v, x.v, 0, precision);
  return b;
}
} // namespace reference
