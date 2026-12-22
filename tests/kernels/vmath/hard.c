// List the inputs whose exact result lies within 2^-B half units in the last
// place of a rounding boundary, each with the scalar core's result.
// usage: hard FUNCTION B LOW HIGH both|positive > pairs, for LOW <= |x| < HIGH
//
// The value comes from the host's binary64 library. An error of a few units
// there is about 2^-27 of the distance measured here, so it can move a word
// across the 2^-B threshold and nothing else. The results come from the scalar
// core.
#include "functions.h"
#include <stdio.h>
#include <stdlib.h>

#define VALUE(name, value)                                                     \
  static double name##_value(double x) { return value; }
VMATH_FUNCTIONS(VALUE)

static const struct {
  const char *name;
  double (*value)(double);
} table[] = {
#define ROW(name, value) {#name, name##_value},
    VMATH_FUNCTIONS(ROW)};

int main(int argc, char **argv) {
  unsigned f = 0, count = sizeof table / sizeof *table;
  if (argc != 6)
    return 2;
  while (f < count && strcmp(table[f].name, argv[1]))
    f++;
  if (f == count)
    return 2;
  unsigned id = scalar_index(argv[1]);
  double limit = ldexp(1, -atoi(argv[2]));
  uint32_t low = to_word(strtof(argv[3], 0)),
           high = to_word(strtof(argv[4], 0));
  uint32_t signs = strcmp(argv[5], "both") ? 1 : 2;
  for (uint32_t u = low; u < high; u++)
    for (uint32_t s = 0; s < signs; s++) {
      uint32_t w = u | s << 31;
      float x = from_word(w);
      double y = fabs(table[f].value(x)), fraction;
      if (!(y >= 0x1p-151 && y < 0x1p128))
        continue;
      if (y < 0x1p-126) {
        double units = y * 0x1p149;
        fraction = units - floor(units);
      } else {
        uint64_t b;
        memcpy(&b, &y, 8);
        fraction = (double)(b & 0x1fffffff) * 0x1p-29;
      }
      if (fabs(fraction - 0.5) * 2 < limit) {
        uint32_t pair[2] = {w, to_word(candidate(id, x))};
        if (fwrite(pair, 4, 2, stdout) != 2)
          return 1;
      }
    }
  return fflush(stdout) != 0;
}
