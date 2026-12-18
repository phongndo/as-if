#ifndef AS_IF_DIVIDE_PROMOTE_H
#define AS_IF_DIVIDE_PROMOTE_H

#include <stdint.h>

/* Unsigned interchange words. One setup per threshold, only in the
 * interval guarded by promote_range. See Division.Promote.binary32. */
static inline int promote_range(uint64_t u) {
    return UINT64_C(0x3810000000000000) <= u && u < UINT64_C(0x47f0000000000000);
}

static inline uint32_t promote_floor(uint64_t u) {
    return (uint32_t)((u >> 29) - UINT64_C(0x1c0000000));
}

static inline uint64_t promote_mid(uint64_t u) {
    return ((u >> 29) << 29) + (UINT64_C(1) << 28);
}

static inline uint64_t wide_mid(uint32_t c) {
    return ((c + UINT64_C(0x1c0000000)) << 29) + (UINT64_C(1) << 28);
}

#endif
