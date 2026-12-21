// Generate adjusted 2^(j/32) factors for direct exponent insertion.
// Each source value is directly rounded to binary64 by MPFR.
#include <float.h>
#include <mpfr.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

_Static_assert(DBL_MANT_DIG == 53 && sizeof(double) == 8,
               "binary64 scaling factors");

int main(void) {
  mpfr_t t;
  mpfr_init2(t, 53);
  for (uint64_t j = 0; j < 32; ++j) {
    mpfr_set_ui(t, j, MPFR_RNDN);
    mpfr_div_ui(t, t, 32, MPFR_RNDN);
    mpfr_exp2(t, t, MPFR_RNDN);
    double v = mpfr_get_d(t, MPFR_RNDN);
    uint64_t u;
    memcpy(&u, &v, sizeof u);
    u -= j << 47;
    memcpy(&v, &u, sizeof v);
    printf("%.13a,%c", v, j % 2 ? '\n' : ' ');
  }
  mpfr_clear(t);
  return fflush(stdout) || ferror(stdout);
}
