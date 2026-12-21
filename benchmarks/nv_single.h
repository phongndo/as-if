/* Serial raw matrix control. Reuse activation preparation just as
 * the four-row loop does but read the weights in one linear stream. */
#ifndef ASIF_NV_SINGLE_H
#define ASIF_NV_SINGLE_H
#include "x86_64/nv_q8_scale.h"

static inline int asif_nv_single(const uint8_t *w, size_t nw, const uint8_t *x, size_t nx,
                                 float *y, size_t rows) {
    if (!w || !x || !y || !nx || nx % 68 || nx > 17 * ASIF_NV_MAX_BLOCKS || !rows)
        return 0;
    unsigned groups = (unsigned)(nx / 68);
    size_t stride = 36 * groups;
    if (rows > SIZE_MAX / stride || nw != rows * stride)
        return 0;
    AsIfNVScaleBlock prepared[ASIF_NV_MAX_BLOCKS / 4];
    for (unsigned j = 0; j < groups; j++)
        prepared[j] = asif_nv_scale_input(x + 68UL * j, 0);
    for (; rows; rows--, w += stride) {
        __m256 v = _mm256_setzero_ps();
        for (unsigned j = 0; j < groups; j++)
            v = asif_nv_scale_step(v, w + 36UL * j, prepared[j], 1);
        *y++ = asif_nv_direct_finish(v);
    }
    return 1;
}
#endif
