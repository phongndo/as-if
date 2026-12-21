/* Matrix wrappers for the same binary32 observable as ggml on z. */
#include "x86_64/nv_q8_direct.h"
#include "nv_q8_bench.h"

#ifdef ROW
/* Keep exactly the baseline's per-row function-pointer call site. */
extern size_t ggml(Dot, const uint8_t *, uint8_t *, const uint8_t *, float *, unsigned, unsigned);

size_t row(Dot dot, const uint8_t *w, uint8_t *tile, const uint8_t *x, float *y, unsigned blocks,
           unsigned copies) {
    (void)dot;
    return ggml(asif_nv_q8_vec_dot, w, tile, x, y, blocks, copies);
}
#elif defined(RAW)
size_t raw(Dot dot, const uint8_t *w, uint8_t *tile, const uint8_t *x, float *y, unsigned blocks,
           unsigned copies) {
    (void)dot;
    (void)tile;
    const size_t length = ROWS * 9 * blocks;
    for (unsigned i = 0; i < copies; i++, w += length, y += ROWS)
        if (!asif_nv_q8_direct(w, length, x, 17 * blocks, y, ROWS))
            abort();
    return ROWS * copies;
}
#else
#error unexpected kernel
#endif
