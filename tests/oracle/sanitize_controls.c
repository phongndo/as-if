// The historical scalar header is selected with -I for this binary alone.
// Every path must stop at the named diagnostic under the sweep's flags.
#include <limits.h>
#include <math_core_cr.h>

int main(int argc, char **argv) {
  if (argc != 2)
    return 2;
  volatile int n = 0;
  volatile float large = 0x1p31f;
  int table[2] = {1, 2};
  switch (argv[1][0]) {
  case 's':
    return (int)as_if_cbrtf_cr(0.5f);
  case 'f':
    return (int)large;
  case 'c':
    return __builtin_clz((unsigned)n);
  case 'o':
    return (n + 1) + INT_MAX;
  case 'b':
    return table[n + 2];
  default:
    return 2;
  }
}
