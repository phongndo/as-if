// No calls to libm or the candidates. At each active input, round exp
// downward and use its MPFR successor as an upper enclosure. Require
// both endpoints to select the same *direct* binary32 rounding.
#include <float.h>
#include <inttypes.h>
#include <mpfr.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

_Static_assert(sizeof(float) == 4 && FLT_RADIX == 2 && FLT_MANT_DIG == 24 &&
                   FLT_MIN_EXP == -125 && FLT_MAX_EXP == 128,
               "binary32 required");

static uint32_t word(float x) {
  uint32_t w;
  memcpy(&w, &x, sizeof w);
  return w;
}

static uint32_t enclose(mpfr_ptr x, mpfr_ptr y, uint32_t w) {
  float v;
  memcpy(&v, &w, sizeof v);
  if (mpfr_set_flt(x, v, MPFR_RNDN))
    exit(2);
  for (unsigned p = 64; p <= 2048; p *= 2) {
    if (mpfr_get_prec(y) != p)
      mpfr_set_prec(y, p);
    int direction = mpfr_exp(y, x, MPFR_RNDD);
    if (direction > 0 || !mpfr_regular_p(y))
      exit(2);
    uint32_t lo = word(mpfr_get_flt(y, MPFR_RNDN));
    if (direction == 0)
      return lo;
    mpfr_nextabove(y);
    if (word(mpfr_get_flt(y, MPFR_RNDN)) == lo)
      return lo;
  }
  fprintf(stderr, "unresolved exponential %08" PRIx32 "\n", w);
  exit(3);
}

static uint64_t bound(const char *s) {
  if (!*s || strlen(s) > 9 || strspn(s, "0123456789abcdef") != strlen(s))
    exit(2);
  return strtoull(s, NULL, 16);
}

int main(int argc, char **argv) {
  if (argc != 3)
    return 2;
  uint64_t lo = bound(argv[1]), hi = bound(argv[2]);
  if (hi <= lo || hi > UINT64_C(0x100000000))
    return 2;
  mpfr_t x, y;
  mpfr_init2(x, 24);
  mpfr_init2(y, 64);
  // Monotonicity and these four endpoints certify both constant regions.
  if (enclose(x, y, 0x32800000) != 0x3f800000 ||
      enclose(x, y, 0xb2800000) != 0x3f800000 ||
      enclose(x, y, 0x43000000) != 0x7f800000 || enclose(x, y, 0xc3000000) != 0)
    return 2;
  for (uint64_t i = lo; i < hi; ++i) {
    uint32_t w = i, a = w & 0x7fffffff, out;
    if (a > 0x7f800000)
      out = w | 0x00400000; // Explicit bit convention, not a real value.
    else if (a >= 0x43000000)
      out = w >> 31 ? 0 : 0x7f800000;
    else if (a < 0x32800000)
      out = 0x3f800000;
    else
      out = enclose(x, y, w);
    if (fwrite(&out, sizeof out, 1, stdout) != 1)
      return 2;
  }
  mpfr_clears(x, y, (mpfr_ptr)0);
  return fflush(stdout) || ferror(stdout);
}
