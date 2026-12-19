#include "range.h"

static enum matrix_status fixed(enum product which, row_fn *row, size_t m, size_t n,
                                size_t k, input a, input b, float *c) {
    if (k != 64 && k != 576 && k != 1536) return DECLINE;
    if (which == GGML_ONE) {
        if (!row || n != 1) return DECLINE;
        for (size_t i = 0; i < m; ++i) row((int)k, c+i, a+2*k*i, b);
        return READY;
    }
    if (which == HYBRID_12 || which == HYBRID_8)
        which = n >= 3 ? TILE_4x3 : n == 2 ? TILE_4x2 :
                which == HYBRID_12 ? TILE_12x1 : TILE_8x1;
    if (which == HYBRID_TREE)
        which = n >= 3 ? TREE_4x3 : n == 2 ? TREE_4x2 : TREE_12x1;
    size_t height = k <= 1024 ? 4 : 2;
    if (which == PANEL_ONE || which == PANEL_ALL) {
        height = which == PANEL_ONE ? 1 : m/4;
        which = TILE_4x3;
    }
    /* Height is in tiles. Each panel contains whole row groups.
     * Specialize the call sites so all kernels have direct calls. */
#define FIXED(name,r,w,pitch) \
    if (k == pitch) { \
        if (which == TILE_##r##x##w) \
            return panels(name, false, r, w, height*r, m, m, n, pitch, a, b, c); \
        if (which == TREE_##r##x##w) \
            return panels(plain_##name, true, r, w, height*r, m, m, n, pitch, a, b, c); \
    }
#include "fixed.inc"
#undef FIXED
    return DECLINE;
}
