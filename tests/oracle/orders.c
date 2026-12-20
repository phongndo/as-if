// Round every node of several evaluation graphs independently with MPFR.
// All intermediate values here are normal binary64 numbers. Do not use
// this helper for graphs with underflow or overflow.
#include <mpfr.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static uint32_t bits(float x) {
  uint32_t u;
  memcpy(&u, &x, sizeof u);
  return u;
}

static double input(uint32_t word) {
  float x;
  memcpy(&x, &word, sizeof x);
  return x;
}

#define NODE(name, op)                                                         \
  static double name(double x, double y) {                                     \
    mpfr_t a, b;                                                               \
    mpfr_inits2(53, a, b, (mpfr_ptr)0);                                        \
    mpfr_set_d(a, x, MPFR_RNDN);                                               \
    mpfr_set_d(b, y, MPFR_RNDN);                                               \
    op;                                                                        \
    double out = mpfr_get_d(a, MPFR_RNDN);                                     \
    mpfr_clears(a, b, (mpfr_ptr)0);                                            \
    return out;                                                                \
  }
NODE(add, mpfr_add(a, a, b, MPFR_RNDN))
NODE(mul, mpfr_mul(a, a, b, MPFR_RNDN))
NODE(divide, mpfr_div(a, a, b, MPFR_RNDN))
#define UNARY(name, op) NODE(name, op(a, a, MPFR_RNDN))
UNARY(exponential, mpfr_exp)
UNARY(logarithm, mpfr_log)
UNARY(log1p64, mpfr_log1p)
UNARY(tanh64, mpfr_tanh)
UNARY(erfc64, mpfr_erfc)
UNARY(erf64, mpfr_erf)
UNARY(sqrt64, mpfr_sqrt)

static void show(const char *graph, double y) {
  printf("%-32s %24a -> %08x\n", graph, y, bits((float)y));
}

// Exact binary32 inputs, outputs in [0.5,2). At these exponents 24 and
// 53 significant bits give precisely the corresponding destination formats.
static int check_exp2(uint32_t u, uint32_t want) {
  mpfr_t x, a, b;
  mpfr_init2(x, 24);
  mpfr_init2(a, 24);
  mpfr_init2(b, 53);
  mpfr_set_d(x, input(u), MPFR_RNDN);
  mpfr_exp2(a, x, MPFR_RNDN);
  int direction = mpfr_exp2(b, x, MPFR_RNDN);
  uint32_t direct = bits(mpfr_get_flt(a, MPFR_RNDN));
  uint32_t via64 = bits(mpfr_get_flt(b, MPFR_RNDN));
  printf("exp2 %08x direct=%08x rn64=%a via64=%08x\n", u, direct,
         mpfr_get_d(b, MPFR_RNDN), via64);
  mpfr_clears(x, a, b, (mpfr_ptr)0);
  return direct != want || via64 != want - 1 || direction >= 0;
}

int main(void) {
  if (check_exp2(0x3b429d37, 0x3f804385) ||
      check_exp2(0xbcf3a937, 0x3f7ac6b1))
    return 1;
  double x = input(0x39ea41d0);
  double e = exponential(x, 0);
  show("softplus log1p(exp(x))", log1p64(e, 0));
  show("softplus log(1+exp(x))", logarithm(add(1, e), 0));
  show("logsigmoid -log1p(exp(-z))", -log1p64(e, 0));
  show("logsigmoid log(1/(1+exp(-z)))", logarithm(divide(1, add(1, e)), 0));
  x = input(0xb3a00000);
  e = exponential(x, 0);
  double w = mul(e, add(e, 2));
  show("mish (x*w)/(w+2)", divide(mul(x, w), add(w, 2)));
  show("mish x*(w/(w+2))", mul(x, divide(w, add(w, 2))));
  show("mish x*tanh(log1p(exp(x)))", mul(x, tanh64(log1p64(e, 0), 0)));
  show("mish x*tanh(log(1+exp(x)))",
       mul(x, tanh64(logarithm(add(1, e), 0), 0)));
  for (int i = 0; i < 2; i++) {
    x = input(i ? 0xb3206c99 : 0x33a06c99);
    double z = divide(x, sqrt64(2, 0));
    show("cdf erfc(-z)/2", mul(0.5, erfc64(-z, 0)));
    show("cdf (1+erf(z))/2", mul(0.5, add(1, erf64(z, 0))));
  }
  return 0;
}
