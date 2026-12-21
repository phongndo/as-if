// Exercise the check and both actual orders through external inputs.
#include "one_plus.h"
#include <fenv.h>
#include <stdio.h>
#ifdef __x86_64__
#include <xmmintrin.h>
#endif

static int environment(void) {
#ifdef __x86_64__
  if ((_mm_getcsr() & 0xffc0) != 0x1f80)
    return 0;
#endif
  return fegetround() == FE_TONEAREST;
}

static unsigned ordered(double u, uint32_t m, int all) {
  double first = 1.0, prefix = 0.0;
  unsigned interior = 1;
  for (uint32_t j = 0; j < m; ++j) {
    if (all && j) {
      double middle = prefix + 1.0;
      for (uint32_t i = j; i < m; ++i)
        middle += u;
      interior &= (float)middle == 1.0f;
    }
    first += u;
    prefix += u;
  }
  return 8 | ((unsigned)((float)first == 1.0f) << 1) |
         ((unsigned)((float)(prefix + 1.0) == 1.0f) << 2) |
         ((all && interior) ? 16 : 0);
}

int main(void) {
  uint32_t count, v[3];
  if (!environment() || fread(&count, sizeof count, 1, stdin) != 1 || !count)
    return 2;
  for (uint32_t j = 0; j < count; ++j) {
    if (fread(v, sizeof v, 1, stdin) != 1)
      return 2;
    unsigned code = as_if_one_plus(v[0], v[1]);
    if (v[2]) {
      if (v[1] >= 0x7f800000 || v[0] > (1u << 29) || v[2] > 2 ||
          (v[2] == 2 && v[0] > 256))
        return 2;
      float u;
      memcpy(&u, v + 1, sizeof u);
      code |= ordered(u, v[0], v[2] == 2);
    }
    if (putchar((int)code) == EOF)
      return 2;
  }
  return !environment() || getchar() != EOF || ferror(stdin) ||
         fflush(stdout) || ferror(stdout);
}
