/* One routine per object. Share exactly the ggml row call site. */
#include "x86_64/nv_q8_scale.h"
#include "nv_q8_bench.h"

extern size_t ggml(Dot, const uint8_t *, uint8_t *, const uint8_t *, float *, unsigned, unsigned);

size_t ARM(Dot dot, const uint8_t *w, uint8_t *tile, const uint8_t *x, float *y, unsigned blocks,
           unsigned copies) {
    (void)dot;
#ifdef ROW
    return ggml(ROW, w, tile, x, y, blocks, copies);
#else
    (void)tile;
    const size_t length = ROWS * 9 * blocks;
    for (unsigned i = 0; i < copies; i++, w += length, y += ROWS)
        if (!MATRIX(w, length, x, 17 * blocks, y, ROWS))
            abort();
    return ROWS * copies;
#endif
}
