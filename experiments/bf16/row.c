#include <stddef.h>
#include <stdint.h>

/* Compiler baseline for a non-overlapping, packed tensor row. Keep the
 * integer interface so signaling NaNs survive the calling convention. */
void as_if_row(const uint32_t *restrict src, uint16_t *restrict dst, size_t count) {
    for (size_t i = 0; i < count; ++i) {
        uint32_t x = src[i];
        uint32_t upper = x >> 16;
        uint32_t sum = x + 32767u + (upper & 1u);
        dst[i] = (uint16_t)((x & 0x7fffffffu) > 0x7f800000u
                           ? upper | 0x40u : sum >> 16);
    }
}
