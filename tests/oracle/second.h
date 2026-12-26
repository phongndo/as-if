// A second reference for the 64 functions that CORE-MATH does not provide.
//
// reference.h evaluates each function with FLINT. Nothing here uses FLINT. Each
// function goes through another identity, and the special functions are summed
// here from MPFR arithmetic instead of being taken from a library:
//
//   erfc, erfcx, Phi   trapezoidal rule with a pole correction, or a series
//   inverse erf        Newton steps on that forward function
//   I, K               backward recurrence and Neumann series, or a Gaussian
//                      trapezoidal rule after sin/sinh substitution
//   J, Y               backward recurrence and Neumann series, or the
//                      modulus and phase expansions
//   psi, psi'          Spouge's approximation, differentiated
//   E1                 harmonic-number series, or a continued fraction
//   Dawson             Rybicki's sum, a series, or the tail expansion
//   algebraic          integer roots and quotients with a sticky bit
//
// eval(f, x, P) targets a binary32 rounding decision. It can replace
// an extreme tail by a surrogate and exact algebra uses a fixed grid.
// The difference between evaluations at two precisions is an empirical
// diagnostic. It cannot bound the error relative to the real function.
// Zeros, poles and infinities follow the conventions of domain.h.
#pragma once
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <gmp.h>
#include <mpfr.h>
#include <optional>
#include <utility>
#include <vector>

namespace second {
enum Function {
#define FUNCTION(name) F_##name,
#include "functions.inc"
#undef FUNCTION
  Count
};

inline thread_local mpfr_prec_t precision = 128;

struct Real {
  mpfr_t v;
  Real() { mpfr_init2(v, precision); }
  Real(double x) : Real() { mpfr_set_d(v, x, MPFR_RNDN); }
  Real(const Real &x) : Real() { mpfr_set(v, x.v, MPFR_RNDN); }
  Real(Real &&x) noexcept {
    v[0] = x.v[0];
    x.v[0]._mpfr_d = nullptr;
  }
  Real &operator=(Real x) noexcept {
    std::swap(v[0], x.v[0]);
    return *this;
  }
  ~Real() {
    if (v[0]._mpfr_d)
      mpfr_clear(v);
  }
};
template <auto op> Real one(const Real &a) {
  Real r;
  op(r.v, a.v, MPFR_RNDN);
  return r;
}
template <auto op> Real two(const Real &a, const Real &b) {
  Real r;
  op(r.v, a.v, b.v, MPFR_RNDN);
  return r;
}
inline Real operator+(const Real &a, const Real &b) { return two<mpfr_add>(a, b); }
inline Real operator-(const Real &a, const Real &b) { return two<mpfr_sub>(a, b); }
inline Real operator*(const Real &a, const Real &b) { return two<mpfr_mul>(a, b); }
inline Real operator/(const Real &a, const Real &b) { return two<mpfr_div>(a, b); }
inline Real operator-(const Real &a) { return one<mpfr_neg>(a); }
inline Real exp(const Real &a) { return one<mpfr_exp>(a); }
inline Real log(const Real &a) { return one<mpfr_log>(a); }
inline Real sinh(const Real &a) { return one<mpfr_sinh>(a); }
inline Real cosh(const Real &a) { return one<mpfr_cosh>(a); }
inline Real atanh(const Real &a) { return one<mpfr_atanh>(a); }
inline Real sqrt(const Real &a) { return one<mpfr_sqrt>(a); }
inline Real rsqrt(const Real &a) { return one<mpfr_rec_sqrt>(a); }
inline Real sq(const Real &a) { return one<mpfr_sqr>(a); }
inline Real scale(Real a, long e) {
  mpfr_mul_2si(a.v, a.v, e, MPFR_RNDN);
  return a;
}
inline Real pi() {
  Real r;
  mpfr_const_pi(r.v, MPFR_RNDN);
  return r;
}
inline Real ln2() {
  Real r;
  mpfr_const_log2(r.v, MPFR_RNDN);
  return r;
}
inline Real euler() {
  Real r;
  mpfr_const_euler(r.v, MPFR_RNDN);
  return r;
}
inline bool tiny(const Real &term, const Real &sum) {
  return mpfr_zero_p(term.v) ||
         mpfr_get_exp(term.v) < mpfr_get_exp(sum.v) - precision - 4;
}
struct Precise { // Work at another precision inside a scope.
  mpfr_prec_t old = precision;
  explicit Precise(mpfr_prec_t p) { precision = p; }
  ~Precise() { precision = old; }
};

// log(1+u) and log(1-u) without log1p.
inline Real log1(const Real &u) { return scale(atanh(u / (u + 2)), 1); }
inline Real log1m(const Real &u) { return -scale(atanh(u / (Real(2) - u)), 1); }

// Nodes s = k h and weights exp(-s^2), h = pi / sqrt(bits ln 2). The rule for
// an entire Gaussian integrand then errs by about exp(-pi^2/h^2).
struct Nodes {
  mpfr_prec_t bits = 0;
  double h = 0;
  std::vector<Real> square, weight;
  Real step;
  static const Nodes &get() {
    static thread_local Nodes cache[2];
    static thread_local int turn = 0;
    for (auto &c : cache)
      if (c.bits == precision)
        return c;
    Nodes &c = cache[turn ^= 1];
    c.square.clear();
    c.weight.clear();
    c.bits = precision;
    const double limit = std::sqrt((precision + 8) * M_LN2);
    c.h = M_PI / limit;
    c.step = Real(c.h);
    for (int k = 0; (k - 1) * c.h <= limit; k++) {
      c.square.push_back(sq(c.step * double(k)));
      c.weight.push_back(exp(-c.square.back()));
    }
    return c;
  }
};

// exp(x^2) erfc(x) for x >= 1, given x and x^2.
inline Real erfcxTail(const Real &x, const Real &xx) {
  const Nodes &n = Nodes::get();
  Real sum = scale(Real(1) / xx, -1);
  for (size_t k = 1; k < n.square.size(); k++) {
    Real t = n.weight[k] / (n.square[k] + xx);
    sum = sum + t;
    if (tiny(t, sum))
      break;
  }
  Real r = scale(n.step * x * sum / pi(), 1);
  if (mpfr_cmp_d(x.v, M_PI / n.h) < 0) // The pole at t = i x.
    r = r + scale(exp(xx), 1) / (Real(1) - exp(scale(pi() * x / n.step, 1)));
  return r;
}

// erf(x) for |x| <= 1.
inline Real erfSmall(const Real &x, const Real &xx) {
  Real term = x, sum = x;
  for (int k = 1; !tiny(term, sum); k++) {
    term = scale(term * xx, 1) / double(2 * k + 1);
    sum = sum + term;
  }
  return scale(sum * exp(-xx) / sqrt(pi()), 1);
}
inline bool below(const Real &x, double c) { return mpfr_cmp_d(x.v, c) < 0; }

// x >= 0 for both.
inline Real erfcx(const Real &x, const Real &xx) {
  return below(x, 1) ? exp(xx) * (Real(1) - erfSmall(x, xx)) : erfcxTail(x, xx);
}
inline Real erfcPos(const Real &x, const Real &xx) {
  return below(x, 1) ? Real(1) - erfSmall(x, xx) : exp(-xx) * erfcxTail(x, xx);
}
// Phi(-a) for a >= 0.
inline Real tail(double a) {
  Real x(a);
  return scale(erfcPos(x / sqrt(Real(2)), scale(sq(x), -1)), -1);
}
inline Real Phi(double x) { return x < 0 ? tail(-x) : Real(1) - tail(x); }

// y >= 0 with erf(y) = e for 0 < e <= 1/2, or erfc(y) = c for 0 < c <= 1/2.
inline Real inverseErf(const Real &target, bool complement) {
  double t = mpfr_get_d(target.v, MPFR_RNDN), y;
  if (!complement) {
    y = t * std::sqrt(M_PI) / 2;
    if (t > 1e-6)
      for (int i = 0; i < 8; i++)
        y -= (std::erf(y) - t) * std::sqrt(M_PI) / 2 * std::exp(y * y);
  } else {
    double l = std::log(t);
    y = std::sqrt(std::max(0.2, -l - 0.5 * std::log(M_PI * std::max(0.3, -l))));
    for (int i = 0; i < 60; i++) {
      double c = std::erfc(y);
      double d = (std::log(c) - l) * c * std::sqrt(M_PI) / 2 * std::exp(y * y);
      y += d;
      if (std::abs(d) < 1e-14 * y)
        break;
    }
  }
  const mpfr_prec_t full = precision;
  Real r(y), root = sqrt(pi()), aim = complement ? log(target) : target;
  // Each step doubles the correct bits, starting from at least 30.
  for (int good = 30; good < full; good *= 2) {
    Real rr = sq(r);
    if (complement) {
      Real e = erfcx(r, rr);
      r = r + (log(e) - rr - aim) * scale(root * e, -1);
    } else
      r = r - (erfSmall(r, rr) - aim) * scale(root, -1) * exp(rr);
  }
  return r;
}

struct Bessel {
  Real a, b; // Orders 0 and 1.
};

// The order from which backward recurrence reaches full precision.
inline int start(double x, mpfr_prec_t bits) {
  int n = int(x) + 4;
  while (n * std::log2(2 * n / (M_E * x)) < bits + 20)
    n += 2;
  return n + (n & 1);
}

// J0, J1 and, if asked, Y0, Y1 by backward recurrence with J0 + 2 sum J2k = 1.
inline Bessel recurJ(double d, bool second) {
  Real x(d), r = Real(2) / x;
  Real hi(0), lo(1), norm(0), series(0);
  for (int k = start(d, precision); k > 0; k--) { // lo is order k.
    if (k % 2 == 0) {
      norm = norm + lo;
      if (second) {
        Real t = lo / double(k / 2);
        series = k % 4 ? series - t : series + t;
      }
    }
    Real next = r * double(k) * lo - hi;
    hi = std::move(lo);
    lo = std::move(next);
  }
  norm = scale(norm, 1) + lo;
  Real j0 = lo / norm, j1 = hi / norm;
  if (!second)
    return {j0, j1};
  Real y0 = scale((log(scale(x, -1)) + euler()) * j0 - scale(series / norm, 1), 1) / pi();
  // The Wronskian J1 Y0 - J0 Y1 = 2/(pi x).
  Real y1 = (j1 * y0 - Real(2) / (pi() * x)) / j0;
  return {y0, y1};
}

// Coefficients of the squared modulus (times pi x/2) and of the phase, in
// powers of 1/x^2. theta' = 2/(pi x M^2) gives the second from the first.
struct Phase {
  mpfr_prec_t bits = 0;
  std::vector<Real> modulus, phase;
  static const Phase &get(int order) {
    static thread_local Phase cache[2];
    Phase &c = cache[order];
    if (c.bits == precision)
      return c;
    c.modulus.assign(1, Real(1));
    c.phase.assign(1, Real(1));
    c.bits = precision;
    const double mu = 4 * order;
    for (int k = 1; k < 8 + precision / 2; k++) {
      double odd = 2 * k - 1;
      c.modulus.push_back(c.modulus.back() * odd * (mu - odd * odd) / (8.0 * k));
      Real s(0);
      for (int i = 1; i <= k; i++)
        s = s - c.modulus[i] * c.phase[k - i];
      c.phase.push_back(s);
    }
    return c;
  }
};
inline double large() { return 0.36 * double(precision) + 12; }

// J (or Y) of the order for x >= large().
inline Real waveJ(int order, double d, bool second) {
  const Phase &c = Phase::get(order);
  Real x(d), u = Real(1) / sq(x), p(1), m(1), t(0);
  for (size_t k = 1; k < c.phase.size(); k++) {
    p = p * u;
    Real a = p * c.modulus[k], b = p * c.phase[k] / double(2 * k - 1);
    m = m + a;
    t = t + b;
    if (tiny(b, m) && tiny(a, m))
      break;
  }
  int e;
  std::frexp(d, &e);
  Precise more(precision + std::max(e, 0) + 32);
  Real y(d), angle = y - scale(pi(), -2) * double(2 * order + 1) - y * t;
  return sqrt(scale(m, 1) / (pi() * y)) *
         (second ? one<mpfr_sin>(angle) : one<mpfr_cos>(angle));
}
inline Real besselJ(int order, double x, bool second) {
  if (x >= large())
    return waveJ(order, x, second);
  Bessel r = recurJ(x, second);
  return order ? r.b : r.a;
}

// exp(-x) I0 and exp(-x) I1, or exp(x) K0 and exp(x) K1.
inline Bessel besselI(double d, bool second) {
  if (d < large()) {
    // K is smaller than the terms of its series by about exp(2x).
    Precise more(precision + (second ? long(3 * d) + 16 : 0));
    Real x(d), r = Real(2) / x, hi(0), lo(1), norm(0), series(0);
    int n = start(d, precision);
    // I decays more slowly in the order than J once x is not small.
    n += int(2 * std::sqrt(d * double(precision)));
    for (int k = n + (n & 1); k > 0; k--) {
      norm = norm + lo;
      if (second && k % 2 == 0)
        series = series + lo / double(k / 2);
      Real next = r * double(k) * lo + hi;
      hi = std::move(lo);
      lo = std::move(next);
    }
    norm = scale(norm, 1) + lo; // exp(x) = I0 + 2 sum Ik
    Real i0 = lo / norm, i1 = hi / norm;
    if (!second)
      return {i0, i1};
    Real k0 = scale(series / norm, 1) - (log(scale(x, -1)) + euler()) * i0;
    k0 = k0 * exp(scale(x, 1));
    Real k1 = (Real(1) / x - i1 * k0) / i0; // Wronskian
    return {k0, k1};
  }
  // s = sqrt(2x) sin(t/2) or sinh(t/2) makes the exponent -s^2 exactly.
  const Nodes &n = Nodes::get();
  Real x(d), twice = scale(x, 1), a = scale(rsqrt(twice), -1), b = a;
  for (size_t k = 1; k < n.square.size(); k++) {
    Real t = n.weight[k] * rsqrt(second ? twice + n.square[k] : twice - n.square[k]);
    Real c = t * n.square[k] / x;
    a = a + t;
    b = second ? b + t + c : b + t - c;
    if (tiny(t, a))
      break;
  }
  Real f = scale(n.step, 1);
  if (!second)
    f = f / pi();
  return {a * f, b * f};
}

// psi(x) or psi'(x) for x > 0 from Spouge's formula at z + 1 = x + 2.
struct Spouge {
  mpfr_prec_t bits = 0;
  int a = 0;
  std::vector<Real> c;
  static const Spouge &get(int a) {
    static thread_local Spouge s;
    if (s.bits == precision && s.a == a)
      return s;
    s.bits = precision;
    s.a = a;
    s.c.assign(1, sqrt(scale(pi(), 1)));
    Real factorial(1);
    for (int k = 1; k < a; k++) {
      if (k > 1)
        factorial = factorial * double(k - 1);
      Real base(a - k), p;
      mpfr_pow_ui(p.v, base.v, unsigned(k), MPFR_RNDN);
      p = p * rsqrt(base) * exp(base) / factorial;
      s.c.push_back(k % 2 ? p : -p);
    }
    return s;
  }
};
inline Real psi(const Real &at, bool derivative) {
  const int a = int(double(precision) / 2.6) + 4;
  Precise more(precision + 2 * a + 16);
  const Spouge &s = Spouge::get(a);
  Real x(at), z = x + 1, za = z + double(a);
  Real s0 = s.c[0], s1(0), s2(0);
  for (int k = 1; k < a; k++) {
    Real i = Real(1) / (z + double(k)), t = s.c[k] * i;
    s0 = s0 + t;
    t = t * i;
    s1 = s1 - t;
    if (derivative)
      s2 = s2 + scale(t * i, 1);
  }
  Real q = s1 / s0, shift(0.5 - a), back = Real(1) / x, next = Real(1) / z;
  if (derivative)
    return Real(1) / za - shift / sq(za) + s2 / s0 - sq(q) + sq(back) + sq(next);
  return log(za) + shift / za + q - back - next;
}
inline Real gammaDerivative(double d, bool derivative) {
  Real x(d);
  if (d > 0)
    return psi(x, derivative);
  if (d > -24) { // Step up to a positive argument.
    Real sum(0);
    for (; mpfr_sgn(x.v) < 0; x = x + 1) {
      Real i = Real(1) / x;
      sum = derivative ? sum + sq(i) : sum - i;
    }
    return sum + psi(x, derivative);
  }
  double r = d - std::nearbyint(d); // exact
  Real t = one<mpfr_tan>(pi() * r), cot = pi() / t;
  Real up = psi(Real(1) - x, derivative);
  return derivative ? sq(pi()) + sq(cot) - up : up - cot;
}

// exp(x) E1(x), or E1(x).
inline Real expint(double d, bool scaled) {
  Real x(d);
  if (d < 12) {
    Precise more(precision + long(3 * d) + 16);
    Real y(d), term(1), h(0), sum(0);
    for (int k = 1;; k++) {
      term = term * y / double(k);
      h = h + Real(1) / double(k);
      Real t = term * h;
      sum = sum + t;
      if (k > d && tiny(t, sum))
        break;
    }
    Real up = exp(y), r = sum - up * (euler() + log(y));
    return scaled ? r : r / up;
  }
  const double need = double(precision + 16) * M_LN2;
  int n = int(need * need / (8 * d)) + 8;
  Real t = x + double(2 * n + 1);
  for (int k = n; k > 0; k--)
    t = x + double(2 * k - 1) - Real(double(k) * k) / t;
  return scaled ? Real(1) / t : exp(-x) / t;
}

inline Real dawson(double d) {
  const double need = double(precision + 8) * M_LN2, a = std::abs(d);
  Real x(d), xx = sq(x);
  if (a < 0.5) {
    Real term = x, sum = x;
    for (int k = 1; !tiny(term, sum); k++) {
      term = -scale(term * xx, 1) / double(2 * k + 1);
      sum = sum + term;
    }
    return sum;
  }
  if (a * a > need + 8) {
    Real term(1), sum(1), half = scale(Real(1) / xx, -1);
    for (int k = 1; !tiny(term, sum); k++) {
      term = term * half * double(2 * k - 1);
      sum = sum + term;
    }
    return scale(sum / x, -1);
  }
  // Rybicki: sum over odd n of exp(-(x - n h)^2)/n, centered at an even n.
  const double step = M_PI / (2 * std::sqrt(need));
  const int center = 2 * int(std::nearbyint(d / step / 2));
  Precise more(precision + 16);
  Real y(d), h(step), at = y - h * double(center), sum(0);
  Real up = exp(scale(at * h, 1)), down = Real(1) / up, pu = up, pd = down;
  Real uu = sq(up), dd = sq(down), hh = sq(h);
  for (int m = 1; (m - 2) * step <= std::sqrt(need) + step; m += 2) {
    Real w = exp(-(hh * double(m) * double(m)));
    sum = sum + w * (pu / double(center + m) + pd / double(center - m));
    pu = pu * uu;
    pd = pd * dd;
  }
  return sum * exp(-sq(at)) / sqrt(pi());
}

inline Real lambert(double d) {
  double w;
  if (d < -0.25) {
    double p = std::sqrt(std::max(0.0, 2 * (std::fma(M_E, d, 1.0) + 1.4456468917292502e-16 * d)));
    w = -1 + p - p * p / 3 + 11 * p * p * p / 72;
  } else if (d < 3)
    w = d < 0 ? d / (1 + d) : std::log1p(d) * 0.8;
  else
    w = std::log(d) - std::log(std::log(d));
  Real x(d), r(std::abs(d) < 0x1p-60 ? d : w);
  for (int i = 0; i < 200; i++) { // Newton on w exp(w) = x.
    Real e = exp(r), step = (r - x / e) / (r + 1);
    bool done = mpfr_zero_p(step.v) ||
                mpfr_get_exp(step.v) < mpfr_get_exp(r.v) - precision * 3 / 5 - 14;
    r = r - step;
    if (done)
      return r;
  }
  std::abort();
}

// Exact algebra. value() turns floor(true * 2^s) and a sticky bit into a Real
// that rounds like the true value, since binary32 midpoints lie on the grid.
struct Integer {
  mpz_t v;
  Integer() { mpz_init(v); }
  Integer(const Integer &) = delete;
  Integer &operator=(const Integer &) = delete;
  ~Integer() { mpz_clear(v); }
};
inline thread_local bool exact; // The last eval is safe to round as it stands.

inline Real value(const Integer &floor, bool sticky, long s) {
  Precise wide(long(mpz_sizeinbase(floor.v, 2)) + 4);
  Real r;
  mpfr_set_z(r.v, floor.v, MPFR_RNDN);
  if (sticky)
    r = r + 0.5;
  exact = true;
  return scale(r, -s);
}
// d = m 2^e with odd m, d != 0.
inline long split(double d, Integer &m) {
  int e;
  double f = std::frexp(d, &e);
  mpz_set_d(m.v, std::ldexp(f, 53));
  long low = long(mpz_scan1(m.v, 0));
  mpz_tdiv_q_2exp(m.v, m.v, mp_bitcnt_t(low));
  return e - 53 + low;
}
// n = (1 + sign x^power) 2^e, a positive integer.
inline long onePlus(double x, int power, int sign, Integer &n) {
  long e = split(x, n);
  if (power == 2) {
    mpz_mul(n.v, n.v, n.v);
    e *= 2;
  }
  if (sign < 0)
    mpz_neg(n.v, n.v);
  Integer unit;
  mpz_set_ui(unit.v, 1);
  if (e >= 0) {
    mpz_mul_2exp(n.v, n.v, mp_bitcnt_t(e));
    e = 0;
  } else
    mpz_mul_2exp(unit.v, unit.v, mp_bitcnt_t(-e));
  mpz_add(n.v, n.v, unit.v);
  return -e; // n / 2^result
}
// floor(sqrt(n / 2^e) 2^s) and stickiness, or the same for 1/sqrt.
inline bool root(Integer &n, long e, long s, bool reciprocal) {
  bool sticky = false;
  Integer q, r;
  if (reciprocal) {
    mpz_set_ui(q.v, 1);
    mpz_mul_2exp(q.v, q.v, mp_bitcnt_t(2 * s + e));
    mpz_tdiv_qr(n.v, r.v, q.v, n.v);
    sticky = mpz_sgn(r.v);
  } else if (2 * s >= e)
    mpz_mul_2exp(n.v, n.v, mp_bitcnt_t(2 * s - e));
  else
    std::abort();
  mpz_sqrtrem(q.v, r.v, n.v);
  mpz_swap(n.v, q.v);
  return sticky || mpz_sgn(r.v);
}

inline Real algebraic(Function f, double x) {
  Integer n;
  if (f == F_softsignf) {
    Integer m, r;
    long e = split(std::abs(x), m), k = onePlus(std::abs(x), 1, 1, n), s = 220;
    // m 2^e / (n / 2^k)
    mpz_mul_2exp(m.v, m.v, mp_bitcnt_t(s + e + k));
    mpz_tdiv_qr(m.v, r.v, m.v, n.v);
    Real v = value(m, mpz_sgn(r.v), s);
    return x < 0 ? -v : v;
  }
  if (f == F_rcbrtf) {
    Integer q, r;
    long e = split(std::abs(x), n), s = 420;
    mpz_set_ui(q.v, 1);
    mpz_mul_2exp(q.v, q.v, mp_bitcnt_t(3 * s - e));
    mpz_tdiv_qr(q.v, r.v, q.v, n.v);
    bool sticky = mpz_sgn(r.v);
    sticky |= !mpz_root(n.v, q.v, 3);
    Real v = value(n, sticky, s);
    return x < 0 ? -v : v;
  }
  bool square = f == F_hypot1f || f == F_lorentz_gammaf;
  long e = onePlus(x, square ? 2 : 1, f == F_lorentz_gammaf ? -1 : 1, n), s = 420;
  bool sticky = root(n, e, s, f == F_rsqrt1pf || f == F_lorentz_gammaf);
  if (f == F_sqrt1pm1f) {
    Integer unit;
    mpz_set_ui(unit.v, 1);
    mpz_mul_2exp(unit.v, unit.v, mp_bitcnt_t(s));
    mpz_sub(n.v, n.v, unit.v);
  }
  return value(n, sticky, s);
}

// log(sqrt(2 pi)) through Gamma(1/2) = sqrt(pi).
inline const Real &logRoot2Pi() {
  static thread_local mpfr_prec_t bits = 0;
  static thread_local Real c;
  if (bits != precision) {
    c = one<mpfr_lngamma>(Real(0.5)) + scale(ln2(), -1);
    bits = precision;
  }
  return c;
}

// SELU: zero mean and unit variance of selu(Z), written with Mills ratios.
inline const Real &selu(bool negative) {
  static thread_local mpfr_prec_t bits = 0;
  static thread_local Real alpha, lambda, both;
  if (bits != precision) {
    Real r2 = sqrt(Real(2)), half = sqrt(scale(pi(), -1));
    Real m1 = half * erfcx(rsqrt(Real(2)), Real(0.5)), m2 = half * erfcx(r2, Real(2));
    alpha = Real(1) / (half - m1);
    Real c = Real(1) / sqrt(scale(pi(), 1));
    lambda = rsqrt(Real(0.5) + sq(alpha) * (c * m2 - scale(c * m1, 1) + 0.5));
    both = alpha * lambda;
    bits = precision;
  }
  return negative ? both : lambda;
}

// exp(x) - 1 for x < 0.
inline Real lessOne(double d) {
  Real x(d);
  return d < -64 ? exp(x) - 1 : scale(exp(scale(x, -1)) * sinh(scale(x, -1)), 1);
}
// log(1 + exp(x))
inline Real softplus(double d) {
  Real t = log1(exp(Real(-std::abs(d))));
  return d > 0 ? Real(d) + t : t;
}
inline Real sigmoid(double d) {
  Real h = scale(Real(std::abs(d) > 4096 ? std::copysign(4096, d) : d), -1);
  if (d < -4096)
    return exp(Real(d));
  return scale(exp(h) / cosh(h), -1);
}

// The value for a finite double x where the function is defined and neither
// zero nor infinite by convention. special() handles the others.
inline Real formula(Function f, double d) {
  const double a = std::abs(d);
  Real x(d), half = scale(x, -1);
  switch (f) {
  case F_sigmoidf:
    return sigmoid(d);
  case F_siluf:
    return x * sigmoid(d);
  case F_geluf:
    return x * Phi(d);
  case F_gelu_tanhf: {
    Real t = sqrt(Real(2) / pi()) * (x + x * sq(x) * 44715.0 / 1000000.0);
    if (d < -16)
      return x * exp(scale(t, 1));
    return d > 16 ? x : scale(x * exp(t) / cosh(t), -1);
  }
  case F_softplusf:
    return softplus(d);
  case F_logsigmoidf:
    return -softplus(-d);
  case F_invsoftplusf:
    return d > 64 ? x + log1m(exp(-x)) : half + log(scale(sinh(half), 1));
  case F_mishf: { // tanh(log(1+u)) = (u^2 + 2u)/(u^2 + 2u + 2)
    Real u = exp(Real(-a));
    if (d < 0)
      return x * u * (u + 2) / (u * (u + 2) + 2);
    Real t = scale(u, 1) + 1;
    return x * t / (t + scale(sq(u), 1));
  }
  case F_eluf:
    return d < 0 ? lessOne(d) : (exact = true, x);
  case F_seluf:
    return selu(d < 0) * (d < 0 ? lessOne(d) : x);
  case F_sigmoid_derivf: {
    Real q = exp(Real(-a));
    return q / sq(q + 1);
  }
  case F_tanh_derivf: {
    Real q = exp(scale(Real(-a), 1));
    return scale(q / sq(q + 1), 2);
  }
  case F_softsignf:
  case F_rcbrtf:
  case F_rsqrt1pf:
  case F_sqrt1pm1f:
  case F_hypot1f:
  case F_lorentz_gammaf:
    return algebraic(f, d);

  case F_erfcxf: {
    Real xx = sq(x), t = erfcx(Real(a), xx);
    return d < 0 ? scale(exp(xx), 1) - t : t;
  }
  case F_logerfcf: {
    Real xx = sq(x);
    if (a < 1)
      return log1m(erfSmall(x, xx));
    return d < 0 ? log1(Real(1) - erfcPos(Real(a), xx)) : log(erfcxTail(x, xx)) - xx;
  }
  case F_dawsnf:
    return dawson(d);
  case F_normcdff:
    return Phi(d);
  case F_logndtrf: {
    if (d > 0)
      return log1m(tail(d));
    Real yy = scale(sq(x), -1);
    return log(scale(erfcx(Real(a) / sqrt(Real(2)), yy), -1)) - yy;
  }
  case F_erfinvf: {
    Real y = a <= 0.5 ? inverseErf(Real(a), false) : inverseErf(Real(1) - a, true);
    return d < 0 ? -y : y;
  }
  case F_erfcinvf:
  case F_normcdfinvf: {
    double c = f == F_normcdfinvf ? 2 * d : d;
    Real y = c <= 0.5   ? inverseErf(Real(c), true)
             : c >= 1.5 ? -inverseErf(Real(2) - c, true)
             : c < 1    ? inverseErf(Real(1) - c, false)
                        : -inverseErf(Real(c) - 1, false);
    return f == F_normcdfinvf ? -(y * sqrt(Real(2))) : y;
  }
  case F_norm_pdf_f:
    return exp(-scale(sq(x), -1) - logRoot2Pi());
  case F_log_norm_pdf_f:
    return -scale(sq(x), -1) - logRoot2Pi();
  case F_cauchy_cdff:
    return two<mpfr_atan2>(Real(1), -x) / pi();
  case F_cauchy_pdff:
    return sq(one<mpfr_sin>(two<mpfr_atan2>(Real(1), Real(a)))) / pi();
  case F_log_cauchy_pdff: {
    Real xx = sq(x);
    Real l = a <= 1 ? log1(xx) : scale(log(Real(a)), 1) + log1(Real(1) / xx);
    return -(l + log(pi()));
  }
  case F_laplace_cdff:
    if (d < 0)
      return exp(x - ln2());
    return d > 64 ? Real(1) - scale(exp(-x), -1)
                  : exp(-half) * sinh(half) + 0.5;
  case F_gumbel_cdff: {
    Real u = exp(-x);
    return Real(1) / (sinh(u) + cosh(u));
  }
  case F_logitf: // sinh(logit/2) = (2x-1)/(2 sqrt(x(1-x)))
    return scale(one<mpfr_asinh>((scale(x, 1) - 1) /
                                 scale(sqrt(x * (Real(1) - x)), 1)), 1);
  case F_cloglogf:
    return log(-log1m(x));
  case F_invcloglogf: {
    Real u = exp(x), h = scale(u, -1);
    return d > 4 ? Real(1) - exp(-u) : scale(exp(-h) * sinh(h), 1);
  }

  case F_j0f:
    return besselJ(0, a, false);
  case F_j1f:
    return d < 0 ? -besselJ(1, a, false) : besselJ(1, a, false);
  case F_y0f:
    return besselJ(0, d, true);
  case F_y1f:
    return besselJ(1, d, true);
  case F_i0ef:
    return besselI(a, false).a;
  case F_i1ef:
    return d < 0 ? -besselI(a, false).b : besselI(a, false).b;
  case F_i0f:
    return besselI(a, false).a * exp(Real(a));
  case F_i1f: {
    Real y = besselI(a, false).b * exp(Real(a));
    return d < 0 ? -y : y;
  }
  case F_k0ef:
    return besselI(d, true).a;
  case F_k1ef:
    return besselI(d, true).b;
  case F_k0f:
    return besselI(d, true).a * exp(-x);
  case F_k1f:
    return besselI(d, true).b * exp(-x);

  case F_digammaf:
    return gammaDerivative(d, false);
  case F_trigammaf:
    return gammaDerivative(d, true);
  case F_e1f:
    return expint(d, false);
  case F_e1ef:
    return expint(d, true);
  case F_lambert_w0f:
    return lambert(d);

  case F_sincf: { // sin(pi r) from tan(pi r/2), r = x mod 2
    double r = std::remainder(d, 2);
    Real t = one<mpfr_tan>(scale(pi() * r, -1));
    return scale(t / (sq(t) + 1), 1) / (pi() * x);
  }
  case F_exprelf:
    if (d < -64)
      return (exp(x) - 1) / x;
    return exp(half) * sinh(half) / half;
  case F_exp_neg_sqf: {
    Real xx = sq(x);
    return Real(1) / (sinh(xx) + cosh(xx));
  }
  case F_log1mexpf:
    return d < 1 ? log(scale(sinh(half), 1)) - half : log1m(exp(-x));
  case F_logcoshf: {
    if (a < 1) {
      Real s = sq(sinh(half));
      return scale(atanh(s / (s + 1)), 1);
    }
    return Real(a) - ln2() + log1(exp(-scale(Real(a), 1)));
  }
  case F_coshm1f:
    return scale(sq(sinh(half)), 1);
  case F_sechf: {
    Real q = exp(Real(-a));
    return scale(q / (sq(q) + 1), 1);
  }
  case F_log1p_div_xf:
    if (d > 2)
      return (log(x) + scale(atanh(Real(1) / (scale(x, 1) + 1)), 1)) / x;
    return log1(x) / x;
  case F_tanh_over_xf:
    // The dropped factor 1 - 2 exp(-2a) matters only at a midpoint, and 1/a
    // is dyadic only for a power of two, where it is a binary32 value.
    if (a > 4096)
      return Real(1) / a;
    return sinh(scale(x, 1)) / (cosh(scale(x, 1)) + 1) / x;
  case F_atan_over_xf: {
    Real c = rsqrt(sq(x) + 1);
    return a <= 1 ? one<mpfr_asin>(x * c) / x : one<mpfr_acos>(c) / a;
  }
  case F_sinh_over_xf: {
    Real y(a > 4096 ? 4096 : a), e = one<mpfr_expm1>(y);
    return scale((e + e / (e + 1)) / y, -1);
  }
  default:
    std::abort(); // CORE-MATH covers the other 36.
  }
}

inline bool covered(Function f) {
  switch (f) {
#define SKIP(name) case F_##name:
    SKIP(acosf) SKIP(acoshf) SKIP(acospif) SKIP(asinf) SKIP(asinhf) SKIP(asinpif)
    SKIP(atanf) SKIP(atanhf) SKIP(atanpif) SKIP(cbrtf) SKIP(cosf) SKIP(coshf)
    SKIP(cospif) SKIP(erff) SKIP(erfcf) SKIP(expf) SKIP(exp10f) SKIP(exp10m1f)
    SKIP(exp2f) SKIP(exp2m1f) SKIP(expm1f) SKIP(lgammaf) SKIP(logf) SKIP(log10f)
    SKIP(log10p1f) SKIP(log1pf) SKIP(log2f) SKIP(log2p1f) SKIP(rsqrtf) SKIP(sinf)
    SKIP(sinhf) SKIP(sinpif) SKIP(tanf) SKIP(tanhf) SKIP(tanpif) SKIP(tgammaf)
#undef SKIP
    return false;
  default:
    return f < Count;
  }
}

// The value at x with some guard bits. A zero or infinity can be a true
// underflow or overflow far outside binary32.
inline Real eval(Function f, double x, mpfr_prec_t p) {
  Precise guard(p + 40);
  exact = false;
  return formula(f, x);
}

// Limits at infinity, poles, zeros and arguments outside the domain.
inline std::optional<float> special(Function f, float x) {
  const float inf = INFINITY, s = std::signbit(x) ? -1.f : 1.f;
  if (std::isnan(x))
    return NAN;
  const bool neg = x < 0, zero = x == 0, ends = std::isinf(x);
  switch (f) {
  case F_softplusf:
  case F_exprelf:
    if (ends)
      return neg ? 0 : inf;
    if (zero && f == F_exprelf)
      return 1.f;
    break;
  case F_logsigmoidf:
  case F_logndtrf:
    if (ends)
      return neg ? -inf : -0.f;
    break;
  case F_sigmoidf:
  case F_normcdff:
  case F_invcloglogf:
  case F_cauchy_cdff:
  case F_laplace_cdff:
  case F_gumbel_cdff:
    if (ends)
      return neg ? 0.f : 1.f;
    break;
  case F_siluf:
  case F_geluf:
  case F_gelu_tanhf:
  case F_mishf:
    if (zero)
      return x;
    if (ends)
      return neg ? -0.f : inf;
    break;
  case F_eluf:
  case F_seluf:
    if (zero)
      return x;
    if (ends)
      return !neg ? inf : f == F_eluf ? -1.f : float(-mpfr_get_d(selu(true).v, MPFR_RNDN));
    break;
  case F_softsignf:
  case F_sqrt1pm1f:
    if (zero)
      return x;
    if (f == F_softsignf && ends)
      return s;
    if (f == F_sqrt1pm1f && x < -1)
      return NAN;
    if (ends)
      return inf;
    break;
  case F_dawsnf:
  case F_j1f:
  case F_i1ef:
    if (zero)
      return x;
    if (ends)
      return s * 0.f;
    break;
  case F_i1f:
    if (zero || ends)
      return x;
    break;
  case F_rcbrtf:
    if (zero)
      return s * inf;
    if (ends)
      return s * 0.f;
    break;
  case F_j0f:
  case F_i0ef:
    if (zero)
      return 1.f;
    if (ends)
      return 0.f;
    break;
  case F_i0f:
  case F_sinh_over_xf:
  case F_hypot1f:
    if (zero)
      return 1.f;
    if (ends)
      return inf;
    break;
  case F_logcoshf:
  case F_coshm1f:
    if (zero)
      return 0.f;
    if (ends)
      return inf;
    break;
  case F_sigmoid_derivf:
  case F_tanh_derivf:
  case F_exp_neg_sqf:
  case F_sechf:
  case F_norm_pdf_f:
  case F_cauchy_pdff:
    if (ends)
      return 0.f;
    break;
  case F_log_norm_pdf_f:
  case F_log_cauchy_pdff:
    if (ends)
      return -inf;
    break;
  case F_tanh_over_xf:
  case F_atan_over_xf:
    if (zero)
      return 1.f;
    if (ends)
      return 0.f;
    break;
  case F_sincf:
    if (zero)
      return 1.f;
    if (ends || std::nearbyint(x) == x)
      return 0.f;
    break;
  case F_y0f:
  case F_y1f:
  case F_log1mexpf:
  case F_invsoftplusf:
    if (zero)
      return -inf;
    if (neg)
      return NAN;
    if (ends)
      return f == F_invsoftplusf ? inf : f == F_log1mexpf ? -0.f : 0.f;
    break;
  case F_k0f:
  case F_k1f:
  case F_k0ef:
  case F_k1ef:
  case F_e1f:
  case F_e1ef:
    if (zero)
      return inf;
    if (neg)
      return NAN;
    if (ends)
      return 0.f;
    break;
  case F_erfcxf:
    if (ends)
      return neg ? inf : 0.f;
    break;
  case F_logerfcf:
    if (zero)
      return 0.f;
    if (ends)
      return neg ? float(M_LN2) : -inf;
    break;
  case F_erfinvf:
  case F_lorentz_gammaf:
    if (std::abs(x) > 1)
      return NAN;
    if (std::abs(x) == 1)
      return f == F_erfinvf ? s * inf : inf;
    if (zero)
      return f == F_erfinvf ? x : 1.f;
    break;
  case F_erfcinvf:
    if (neg || x > 2)
      return NAN;
    if (zero || x == 2)
      return zero ? inf : -inf;
    if (x == 1)
      return 0.f;
    break;
  case F_normcdfinvf:
  case F_logitf:
  case F_cloglogf:
    if (neg || x > 1)
      return NAN;
    if (zero || x == 1)
      return zero ? -inf : inf;
    if (x == 0.5f && f != F_cloglogf)
      return 0.f;
    break;
  case F_digammaf:
  case F_trigammaf:
    if (zero)
      return f == F_trigammaf ? inf : -s * inf;
    if (neg && (ends || std::nearbyint(x) == x))
      return f == F_trigammaf && !ends ? inf : NAN;
    if (ends)
      return f == F_trigammaf ? 0.f : inf;
    break;
  case F_lambert_w0f:
    // exp(-1) lies strictly between two adjacent doubles; so does no float.
    if (x < -0.36787944117144233)
      return NAN;
    if (zero || ends)
      return x;
    break;
  case F_rsqrt1pf:
  case F_log1p_div_xf:
    if (x < -1)
      return NAN;
    if (x == -1)
      return inf;
    if (zero)
      return 1.f;
    if (ends)
      return 0.f;
    break;
  default:
    std::abort();
  }
  return std::nullopt;
}
} // namespace second
