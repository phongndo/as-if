#ifndef AS_IF_PACKED_H
#define AS_IF_PACKED_H

#include <stddef.h>
#include <stdint.h>

typedef void row_fn(const uint32_t *restrict, uint16_t *restrict, size_t);
extern row_fn as_if_row;
extern row_fn as_if_bf16_row;
extern row_fn packed_integer, packed_lift, packed_single, packed_adaptive;
extern row_fn packed_flush;  /* relaxed subnormal behavior */
extern row_fn pair32, pair64, pair128, pair256, single64, single128;
extern row_fn probe32, probe64, probe128;

#endif
