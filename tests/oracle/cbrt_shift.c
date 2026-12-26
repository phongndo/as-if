// First call reproduces the signed-shift failure on the historical header.
// Then check both ends of every finite exponent bin with both signs.
#include "math_core_cr.h"
#include <stdio.h>

static void show(uint32_t x) {
  uint32_t y = asif_mc_f2u(as_if_cbrtf_cr(asif_mc_u2f(x)));
  printf("%08x %08x\n", x, y);
}

int main(void) {
  show(0x3f000000u);
  for (uint32_t sign = 0; sign < 2; sign++) {
    uint32_t s = sign << 31;
    show(s);
    for (int e = -149; e <= 127; e++) {
      uint32_t lo, hi;
      if (e < -126) {
        lo = 1u << (e + 149);
        hi = 2 * lo - 1;
      } else {
        lo = (uint32_t)(e + 127) << 23;
        hi = lo | 0x7fffffu;
      }
      if ((s | lo) != 0x3f000000u)
        show(s | lo);
      if (hi != lo)
        show(s | hi);
    }
  }
  return fflush(stdout) || ferror(stdout);
}
