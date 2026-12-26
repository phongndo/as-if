// Host checks shared by gaps.m and the portable fault-injection test.
// Each run preserves the decision data for every finite gap, in order.
#ifndef AS_IF_GAPS_H
#define AS_IF_GAPS_H
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {
  GapOne = 0x3f800000,
  GapDomain = 0x7f800000,
  GapRows = GapDomain / 15,
  GapBatch = 1u << 18,
};
_Static_assert(15 * GapRows == GapDomain && GapRows % GapBatch == 0,
               "whole batches and full rows");

static void gap_check(int ok, const char *msg) {
  if (!ok) {
    fprintf(stderr, "metal gaps: %s\n", msg);
    exit(2);
  }
}

typedef struct {
  uint32_t exp, value, peak;
} GapPoint;

typedef struct {
  unsigned start, next, symbol;
  GapPoint first, last;
} GapRun;

static void gap_emit(const GapRun *s) {
  if (s->next == s->start)
    return;
  printf("run %08x %08x %u %08x %08x %08x %08x %08x %08x\n", s->start, s->next,
         s->symbol, s->first.exp, s->first.value, s->first.peak, s->last.exp,
         s->last.value, s->last.peak);
}

// Retain misses, including a candidate tie on a losing reference lane.
// Codes 0,1,2,3 mean below prevOne, prevOne, one and above one.
// When a lane unexpectedly beats the peak, retain each new high from
// the left. The last such high determines the first maximizer.
static void gap_append(GapRun *s, unsigned index, GapPoint p, unsigned bit,
                       unsigned high) {
  gap_check(index == s->next && index < GapDomain, "gap sequence");
  gap_check(p.exp < GapDomain && p.value < GapDomain, "invalid shader result");
  unsigned exp = (p.exp >= GapOne - 1) + (p.exp >= GapOne) + (p.exp > GapOne);
  unsigned cmp = (p.value >= p.peak) + (p.value > p.peak);
  unsigned symbol = exp | (cmp << 2) | (bit << 4) | (high << 5);
  if (s->next == s->start || symbol != s->symbol) {
    gap_emit(s);
    s->start = index;
    s->symbol = symbol;
    s->first = p;
  }
  s->last = p;
  s->next++;
}

typedef struct {
  GapRun data[15];
  unsigned strided, rows, width, above, mask_diff, winner_diff;
} GapSweep;

static GapSweep gap_start(unsigned strided) {
  GapSweep s = {.strided = strided, .width = strided ? 15 : 1};
  for (unsigned j = 0; j < s.width; ++j)
    s.data[j].next = s.data[j].start = j * GapRows;
  return s;
}

static void gap_row(GapSweep *s, unsigned row, const uint32_t *input,
                    const uint32_t *exp, const uint32_t *flash,
                    const uint32_t *candidate) {
  gap_check(row == s->rows && row < GapRows, "row sequence");
  uint32_t peak = flash[15];
  gap_check(input[15] == 0 && exp[30] == 0 && exp[31] == GapOne,
            "peak control");
  gap_check(peak > 0 && peak <= GapOne, "invalid peak");
  unsigned first = candidate[0], mask = candidate[1];
  gap_check(mask >= (1u << 15) && mask < (1u << 16) &&
                first == (unsigned)__builtin_ctz(mask),
            "invalid winner or mask");
  unsigned hits = 1u << 15, best = 15;
  for (unsigned j = 0; j < 15; ++j) {
    unsigned index = s->strided ? j * GapRows + row : row * 15 + j;
    gap_check(input[j] == (index | 0x80000000u) && exp[j * 2] == input[j],
              "gap input or echo");
    GapPoint p = {exp[j * 2 + 1], flash[j], peak};
    gap_append(&s->data[s->strided ? j : 0], index, p, (mask >> j) & 1,
               p.value > flash[best]);
    hits |= (p.value == peak) << j;
    if (p.value > flash[best] || (p.value == flash[best] && j < best))
      best = j;
    s->above += p.value > peak;
  }
  if (best != first) {
    if (s->winner_diff == 0)
      printf("first %u %u %u %u %u\n", row, best, first, hits, mask);
    s->winner_diff++;
  }
  s->mask_diff += hits != mask;
  s->rows++;
}

static void gap_finish(const GapSweep *s) {
  gap_check(s->rows == GapRows, "incomplete row sweep");
  for (unsigned j = 0; j < s->width; ++j) {
    gap_check(s->data[j].next == (j + 1) * (GapDomain / s->width),
              "incomplete gap sweep");
    gap_emit(&s->data[j]);
  }
  printf("end %u %u %u %u %u\n", s->strided, s->rows, s->above, s->mask_diff,
         s->winner_diff);
}
#endif
