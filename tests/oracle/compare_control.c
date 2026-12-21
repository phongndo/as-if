// Linked in place of the real versions to test rejection at individual bits.
#include <stdint.h>
#include <string.h>
#include <xmmintrin.h>

float historical(unsigned index, float x) {
  (void)index;
  return x;
}

float candidate(unsigned index, float x) {
  uint32_t u;
  memcpy(&u, &x, sizeof(u));
  if (index == 0) {
    if (u == 0x80000000)
      u = 0;
    if (u == 0x7fc00001 || u == 0x3f800000)
      u ^= 1;
    if (u == 0x7f800001)
      u |= 0x00400000;
    if (u == 0x40000000)
      _mm_setcsr(_mm_getcsr() | 0x8040); // Alter gradual underflow.
  } else if (index == 99 && u == 0xffffffff)
    u -= 1;
  memcpy(&x, &u, sizeof(x));
  return x;
}
