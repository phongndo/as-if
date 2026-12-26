// The recorder prints the actual index only for the first disagreement.
// Lead with each kind of miss in turn, keeping the input ordinals intact.
#include "gaps.h"
#include <string.h>

int main(int argc, char **argv) {
  gap_check(argc == 2, "one control name required");
  const char *test = argv[1];
  unsigned tie_row = !strncmp(test, "high-", 5);
  if (tie_row)
    test += 5;
  GapSweep s = gap_start(!strcmp(test, "stride"));
  for (unsigned r = 0; r < 3; ++r) {
    uint32_t input[16] = {0}, diag[32] = {0}, out[16] = {0};
    uint32_t arg[] = {15, 0x8000};
    for (unsigned j = 0; j < 15; ++j) {
      unsigned i = s.strided ? r + j * GapRows : r * 15 + j;
      input[j] = diag[2 * j] = 0x80000000u | i;
    }
    diag[31] = GapOne;
    out[15] = 0x3e800000;
    if (r == tie_row) {
      // An earlier lane ties the last lane.
      out[2] = out[15];
      diag[1] = GapOne + 1;
      diag[3] = GapOne;
      diag[5] = GapOne - 1;
      diag[7] = GapOne - 2;
    } else if (r < 2) {
      // Three lanes beat the last lane. Two tie for the maximum.
      out[1] = out[15] + 1;
      out[7] = out[12] = out[15] + 2;
    } else {
      // A spurious mask bit leaves the index unchanged.
      out[4] = out[15];
      arg[0] = 4;
      arg[1] |= 0x110;
    }
    if (!strcmp(test, "duplicate"))
      input[6] = diag[12] = input[5];
    if (!strcmp(test, "stale"))
      diag[28] ^= 1;
    if (!strcmp(test, "zero"))
      out[15] = 0;
    if (!strcmp(test, "peak"))
      diag[31]--;
    if (!strcmp(test, "unwritten"))
      out[3] = UINT32_MAX;
    if (!strcmp(test, "missing"))
      s.rows++;
    if (!strcmp(test, "mask"))
      arg[1] = 1;
    if (!strcmp(test, "first"))
      arg[0] = 0;
    if (!strcmp(test, "skip"))
      s.data[0].next++;
    gap_row(&s, r, input, diag, out, arg);
  }
  if (!strcmp(test, "incomplete"))
    gap_finish(&s);
  for (unsigned i = 0; i < s.width; ++i)
    gap_emit(&s.data[i]);
  printf("partial %u %u %u %u %u\n", s.strided, s.rows, s.above, s.mask_diff,
         s.winner_diff);
}
