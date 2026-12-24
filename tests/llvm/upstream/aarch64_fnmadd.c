/* The bits of -(1 * 1 + -1) from the functions of aarch64_fnmadd.ll. C and IEEE 754 give -0. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

double plain(double, double, double);
float plain32(float, float, float);

int main(void) {
  volatile double one = 1, minus = -1;
  volatile float one32 = 1, minus32 = -1;
  double x = plain(one, one, minus);
  float y = plain32(one32, one32, minus32);
  uint64_t u;
  uint32_t v;
  memcpy(&u, &x, 8);
  memcpy(&v, &y, 4);
  printf("%016llx %08x\n", (unsigned long long)u, v);
  return 0;
}
