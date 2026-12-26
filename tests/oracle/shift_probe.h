// One call may evaluate one shift many times, on operands of either kind.
// Retain membership in each set independently.
#ifndef AS_IF_SHIFT_PROBE_H
#define AS_IF_SHIFT_PROBE_H
#include <sites.h>
#include <stdint.h>

enum { Blocks = (SITES + 63) / 64 };
enum {
#define FUNCTION(name) Shift_##name,
#include "functions.inc"
#undef FUNCTION
  Shift_pair,
  Entries = Shift_pair + 1
};

typedef struct {
  uint64_t seen[Blocks], negative[Blocks], overflow[Blocks];
} Shifts;

#ifdef __cplusplus
extern "C" {
#endif
float candidate(unsigned, float);
const Shifts *observe(unsigned, float, uint32_t out[2]);
const Shifts *single(unsigned, unsigned, uint64_t, uint64_t, uint64_t *);
#ifdef __cplusplus
}
#endif
#endif
