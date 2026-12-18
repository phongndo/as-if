#ifndef AS_IF_FIXED_TEXT_H
#define AS_IF_FIXED_TEXT_H
#include "../../kernels/x86_64/fixed.h"
#include "live.h"
#include <string.h>

struct fixed_tile {
    const char *name;
    size_t m, n, k;
    fixed_fn *fn;
    const unsigned char *end;
};

static const struct fixed_tile fixed_tiles[] = {
#define FIXED(name,m,n,k) {#name, m, n, k, name, name##_end},
#include "fixed.inc"
#undef FIXED
};

static inline int dump_fixed_tile(const char *name) {
    for (size_t i = 0; i < sizeof fixed_tiles / sizeof *fixed_tiles; ++i)
        if (!strcmp(fixed_tiles[i].name, name))
            return dump_live_text((uintptr_t)fixed_tiles[i].fn, (uintptr_t)fixed_tiles[i].end);
    return 2;
}
#endif
