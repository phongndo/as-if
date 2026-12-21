// Compare AVX2 and AVX-512 array methods using an intentionally misaligned
// buffer. Emit all words so an external reader can distinguish the contracts.
#include "methods.h"
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <xmmintrin.h>

#define ITEM(f) run_##f,
static exp_array *const methods[] = {run_fma4, run_fma8,
                                     EXP_POLYS(ITEM, 4) EXP_POLYS(ITEM, 8)};
#undef ITEM

static int environment(void) {
  return fegetround() == FE_TONEAREST && (_mm_getcsr() & 0xffc0) == 0x1f80;
}

enum { BLOCK = 256 };

int main(void) {
  _Alignas(64) float x[BLOCK + 2], y[BLOCK + 2];
  float in[BLOCK];
  uint32_t poison[BLOCK + 2];
  for (int i = 0; i < BLOCK + 2; ++i)
    poison[i] = 0x80000000;
  size_t n;
  while ((n = fread(in, sizeof(float), BLOCK, stdin)) != 0) {
    if (n % 16 || !environment())
      return 2;
    memcpy(x, poison, sizeof poison);
    memcpy(x + 1, in, n * sizeof(float));
    for (size_t i = 0; i < sizeof methods / sizeof methods[0]; ++i) {
      memcpy(y, poison, sizeof poison);
      methods[i](x + 1, y + 1, n);
      if (!environment() || memcmp(in, x + 1, n * sizeof(float)) ||
          memcmp(y, poison, sizeof(float)) ||
          memcmp(y + n + 1, poison, (BLOCK + 1 - n) * sizeof(float)))
        return 3;
      if (fwrite(y + 1, sizeof(float), n, stdout) != n)
        return 4;
    }
  }
  return ferror(stdin) || fflush(stdout) || ferror(stdout);
}
