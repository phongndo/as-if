#ifndef AS_IF_DOT_TEXT_H
#define AS_IF_DOT_TEXT_H
#include "../../kernels/x86_64/dot.h"
#include "live.h"
#include <string.h>

static inline int dump_dot_tile(const char *name) {
    if (!strcmp(name, "as_if_bf16_4x2"))
        return dump_live_text((uintptr_t)as_if_bf16_4x2, (uintptr_t)as_if_bf16_4x2_end);
    if (!strcmp(name, "as_if_bf16_4x2_narrow"))
        return dump_live_text((uintptr_t)as_if_bf16_4x2_narrow, (uintptr_t)as_if_bf16_4x2_narrow_end);
    return 2;
}
#endif
