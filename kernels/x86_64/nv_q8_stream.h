/* Raw NVFP4 × Q8_0, the x86 eight-lane value contract of nv_q8_scale.h.
 * Execution hints are for streams exceeding cache on the measured CPU.
 * The ordinary grouped path remains available for resident inputs. */
#ifndef ASIF_X86_NV_Q8_STREAM_H
#define ASIF_X86_NV_Q8_STREAM_H
#include "nv_q8_scale.h"

typedef enum { ASIF_HINT_PAIR, ASIF_HINT_THREE, ASIF_HINT_COVER } AsIfNVHint;

/* A tile has 4 * groups records of 36 bytes. Hint at least two lines per
 * iteration in the tile two tiles ahead. With fewer than three complete
 * tiles remaining, all addresses are inside the current tile. See
 * AsIf.X86.StreamHint for the address and cache-line geometry. */
static inline int asif_nv_hinted(const uint8_t *w, size_t nw, const uint8_t *x, size_t nx,
                                 float *y, size_t rows, AsIfNVHint hint) {
    if (!w || !x || !y || !nx || nx % 68 || nx > 17 * ASIF_NV_MAX_BLOCKS || !rows)
        return 0;
    unsigned groups = (unsigned)(nx / 68);
    size_t stride = 36 * groups;
    if (rows > SIZE_MAX / stride || nw != rows * stride)
        return 0;
    AsIfNVScaleBlock prepared[ASIF_NV_MAX_BLOCKS / 4];
    for (unsigned j = 0; j < groups; j++)
        prepared[j] = asif_nv_scale_input(x + 68UL * j, 0);
    for (; rows >= 4; rows -= 4, w += 4 * stride, y += 4) {
        __m256 z = _mm256_setzero_ps(), v[4] = {z, z, z, z};
        const uint8_t *next = rows >= 12 ? w + 8 * stride : w;
        for (unsigned j = 0; j < groups; ++j) {
            const uint8_t *p = next + 144UL * j;
            __builtin_prefetch(p, 0, 3);
            __builtin_prefetch(p + 64, 0, 3);
            /* With a 64-byte line, +128 usually names the next
             * iteration's first line. Issue it only across a line
             * boundary or at the end. A final unaligned record can
             * even span four lines. See AsIf.X86.StreamHint.once. */
            unsigned phase = (uintptr_t)p % 64;
            int last = j + 1 == groups;
            if (hint == ASIF_HINT_THREE || (hint == ASIF_HINT_COVER && (phase >= 48 || last)))
                __builtin_prefetch(p + 128, 0, 3);
            if (hint == ASIF_HINT_COVER && last && phase > 48)
                __builtin_prefetch(p + 143, 0, 3);
            asif_nv_scale_four(v, w + 36UL * j, stride, prepared[j]);
        }
        for (unsigned i = 0; i < 4; ++i)
            y[i] = asif_nv_direct_finish(v[i]);
    }
    for (; rows; rows--, w += stride) {
        __m256 v = _mm256_setzero_ps();
        for (unsigned j = 0; j < groups; j++)
            v = asif_nv_scale_step(v, w + 36UL * j, prepared[j], 1);
        *y++ = asif_nv_direct_finish(v);
    }
    return 1;
}

static inline int asif_nv_q8_stream(const uint8_t *w, size_t nw, const uint8_t *x, size_t nx,
                                    float *y, size_t rows) {
    return asif_nv_hinted(w, nw, x, nx, y, rows, ASIF_HINT_PAIR);
}

static inline int asif_nv_q8_three(const uint8_t *w, size_t nw, const uint8_t *x, size_t nx,
                                   float *y, size_t rows) {
    return asif_nv_hinted(w, nw, x, nx, y, rows, ASIF_HINT_THREE);
}

static inline int asif_nv_q8_cover(const uint8_t *w, size_t nw, const uint8_t *x, size_t nx,
                                   float *y, size_t rows) {
    return asif_nv_hinted(w, nw, x, nx, y, rows, ASIF_HINT_COVER);
}
#endif
