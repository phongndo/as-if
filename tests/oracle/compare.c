// Compare two separately compiled versions of the same entry point.
// No floating-point reference is used here. Even NaN payload bits count.
#include <fenv.h>
#include <float.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <xmmintrin.h>

_Static_assert(sizeof(float) == 4 && FLT_MANT_DIG == 24 && FLT_MAX_EXP == 128,
               "requires binary32");

extern float candidate(unsigned index, float x);
extern float historical(unsigned index, float x);
static const char *const names[] = {
#define FUNCTION(name) #name,
#include "functions.inc"
#undef FUNCTION
};

static int environment(void) {
  // Require nearest-even, masked SIMD exceptions and gradual underflow.
  // Sticky flags are outside this experiment's comparison contract.
  return fegetround() == FE_TONEAREST && (_mm_getcsr() & 0xffc0) == 0x1f80;
}

static uint64_t bound(const char *s) {
  if (!*s || strlen(s) > 9 || strspn(s, "0123456789abcdef") != strlen(s))
    exit(2);
  return strtoull(s, NULL, 16);
}

int main(int argc, char **argv) {
  if (argc != 4 || !environment())
    return 2;
  unsigned n = sizeof(names) / sizeof(*names);
  unsigned index = 0;
  while (index < n && strcmp(argv[1], names[index]))
    ++index;
  uint64_t start = bound(argv[2]), end = bound(argv[3]);
  if (index == n || start >= end || end > UINT64_C(0x100000000))
    return 2;

  uint64_t count = 0, sum = 0;
  for (uint64_t i = start; i < end; ++i) {
    uint32_t input = (uint32_t)i, old, current;
    float x, a, b;
    memcpy(&x, &input, sizeof(x));
    a = historical(index, x);
    b = candidate(index, x);
    memcpy(&old, &a, sizeof(old));
    memcpy(&current, &b, sizeof(current));
    if (old != current) {
      fprintf(stderr,
              "%s %08" PRIx32 " historical=%08" PRIx32 " current=%08" PRIx32
              "\n",
              names[index], input, old, current);
      return 1;
    }
    ++count;
    sum += current; // Additional diagnostic only. Equality is tested above.
  }
  if (!environment())
    return 2;
  printf("%s [%" PRIx64 ",%" PRIx64 ") equal=%" PRIu64 " sum=%016" PRIx64 "\n",
         names[index], start, end, count, sum);
  return 0;
}
