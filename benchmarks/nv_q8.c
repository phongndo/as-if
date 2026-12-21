/* Compile once per arm. All calls return raw dots, before global scales. */
#include "x86_64/nv_q8.h"
#include "nv_q8_bench.h"
#include <stdlib.h>

#ifdef HALF
static float widen(unsigned h) { return _cvtsh_ss((unsigned short)h); }
static __m512 direct(const uint8_t *p, float d) {
    __m256i u = _mm256_cvtepu8_epi16(_mm_loadu_si128((const __m128i_u *)p));
    return _mm512_mul_ps(_mm512_cvtph_ps(_mm256_slli_epi16(u, 7)), _mm512_set1_ps(d));
}
#endif

#ifdef PACK
void pack_matrix(const uint8_t *w, uint8_t *p, unsigned blocks) {
    size_t len = ROWS * 9 * blocks;
    AsIfNVQ8Matrix mat;
    if (!asif_nv_q8_pack(&mat, p, len, w, len, ROWS, blocks))
        abort();
}
#endif

size_t ARM(Dot dot, const uint8_t *w, uint8_t *tile, const uint8_t *x, float *y, unsigned blocks,
           unsigned copies) {
    (void)dot;
    (void)w;
    (void)tile;
    const size_t length = ROWS * 9 * blocks;
    for (unsigned i = 0; i < copies; i++) {
#ifdef GGML
        for (unsigned k = 0; k < ROWS; k++)
            dot((int)(blocks * 16), y + k, 0, w + k * 9 * blocks, 0, x, 0, 1);
#else
        AsIfNVQ8Matrix weights = {tile, ROWS, blocks};
        AsIfNVQ8Vector activation;
#ifdef PACK
        pack_matrix(w, tile, blocks);
#endif
#ifdef HALF
        if (!asif_nv_q8_prepare_with(&activation, x, 17 * blocks, widen))
            abort();
        asif_nv_q8_rows(&weights, &activation, y, ASIF_NV_ARM4, direct);
#else
#if defined(X86) || defined(PACK)
        const AsIfNVOrder order = ASIF_NV_X86_8;
#elif defined(LIFT)
        const AsIfNVOrder order = ASIF_NV_ARM4;
#else
#error unexpected kernel
#endif
        if (!asif_nv_q8_prepare(&activation, x, 17 * blocks) ||
            !asif_nv_q8_matvec(&weights, &activation, y, ROWS, order))
            abort();
#endif
#endif
        w += length;
        tile += length;
        y += ROWS;
    }
    return ROWS * copies;
}
