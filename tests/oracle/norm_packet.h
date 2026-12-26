// One packet holds the two operand orders and four sign choices.
#pragma once
#include <stdint.h>

typedef struct {
    double rounded_sum[8], rounded_root[8];
    uint32_t naive[8], scalar[8], vector[8], reference[8], host[8];
} NormPacket;

#ifdef __cplusplus
extern "C"
#endif
void norm_packet(const float x[8], const float y[8], NormPacket *out);
