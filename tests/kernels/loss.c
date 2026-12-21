// One zero logit and m additional logits x. The target is the zero.
// Compare the real log(1 + m exp(x)), the sequence of correctly rounded
// operations and the local scalar libm. Only the last depends on the host.
#include <fenv.h>
#include <float.h>
#include <inttypes.h>
#include <math.h>
#include <mpfr.h>
#include <stdio.h>
#include <string.h>

_Static_assert(sizeof(float) == 4 && FLT_MANT_DIG == 24 && DBL_MANT_DIG == 53 &&
                   FLT_EVAL_METHOD == 0,
               "requires binary32 and binary64 operations");

static float val(uint32_t u) {
  float x;
  memcpy(&x, &u, 4);
  return x;
}
static uint32_t bits(float x) {
  uint32_t u;
  memcpy(&u, &x, 4);
  return u;
}

// Each operation is increasing on this domain. The caller requires the
// lower and upper enclosures to select the same nearest binary32 number.
static uint32_t real_loss(unsigned m, uint32_t x, mpfr_rnd_t r) {
  mpfr_t t;
  mpfr_init2(t, 128);
  mpfr_set_flt(t, val(x), r);
  mpfr_exp(t, t, r);
  mpfr_mul_ui(t, t, m, r);
  mpfr_log1p(t, t, r);
  uint32_t a = bits(mpfr_get_flt(t, MPFR_RNDN));
  mpfr_clear(t);
  return a;
}
int main(void) {
  if (fegetround() != FE_TONEAREST)
    return 2;
  unsigned seen = 0;
  unsigned m;
  uint32_t x;
  while (scanf("%u %" SCNx32, &m, &x) == 2) {
    // Nonzero intermediate results are normal for both 24 and 53 bits.
    if (!m || m > 65535 || !(val(x) >= -32 && val(x) <= 0))
      return 2;
    ++seen;
    mpfr_t t, s;
    mpfr_init2(t, 24);
    mpfr_init2(s, 53);
    mpfr_set_flt(t, val(x), MPFR_RNDN);
    mpfr_exp(t, t, MPFR_RNDN);
    uint32_t u = bits(mpfr_get_flt(t, MPFR_RNDN));
    uint32_t a = real_loss(m, x, MPFR_RNDD), b = real_loss(m, x, MPFR_RNDU);
    if (a != b)
      return 1;
    printf("%u %08x %08x %08x", m, x, a, u);
    float f = expf(val(x));
    for (int last = 0; last < 2; last++) {
      mpfr_set_ui(s, !last, MPFR_RNDN);
      for (unsigned j = 0; j < m; j++)
        mpfr_add(s, s, t, MPFR_RNDN);
      if (last)
        mpfr_add_ui(s, s, 1, MPFR_RNDN);
      mpfr_prec_round(s, 24, MPFR_RNDN);
      uint32_t sum = bits(mpfr_get_flt(s, MPFR_RNDN));
      mpfr_log(s, s, MPFR_RNDN);
      uint32_t l = bits(mpfr_get_flt(s, MPFR_RNDN));
      mpfr_prec_round(s, 53, MPFR_RNDN);
      printf(" %08x %08x", sum, l);
    }
    printf(" %08x", bits(f));
    for (int last = 0; last < 2; last++) {
      double d = !last;
      for (unsigned j = 0; j < m; j++)
        d += f;
      if (last)
        d += 1;
      printf(" %08x %08x", bits((float)d), bits(logf((float)d)));
    }
    mpfr_clears(t, s, (mpfr_ptr)0);
    puts("");
  }
  return !seen || !feof(stdin) || ferror(stdin) || fflush(stdout) ||
         ferror(stdout);
}
