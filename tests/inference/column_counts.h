/* Single-threaded engagement control. Count the two possible column
 * accumulator updates at the intrinsics, including the tail tiles. Do
 * not instrument the fallback implementation or any timed binary. */
#include <immintrin.h>
#include <stdio.h>

static size_t fused_updates, separate_updates;

static inline __m512 count_fused(__m512 a, __m512 b, __m512 c) {
    ++fused_updates;
    return _mm512_fmadd_ps(a, b, c);
}
static inline __m512 count_separate(__m512 a, __m512 b) {
    ++separate_updates;
    return _mm512_add_ps(a, b);
}

#include "../../kernels/x86_64/llm_quantdot.h"
#define _mm512_fmadd_ps count_fused
#define _mm512_add_ps count_separate
#include "../../kernels/x86_64/q4_columns.h"
#undef _mm512_add_ps
#undef _mm512_fmadd_ps

static int column_counts(size_t p, size_t g, size_t chunk, int prune) {
    /* Pruning retains only K and V of the last layer for the first
     * p-1 positions. Eager batches also score intermediate chunk ends.
     * Fixed dimensions checked by the caller. */
    size_t kv = 2 * 192 * 576;
    size_t layer = kv + 2 * 576 * 576 + 3 * 1536 * 576;
    size_t heads = (chunk && !prune ? (p + chunk - 1) / chunk : 1) + g - 1;
    size_t products = (p + g - 1) * 30 * layer + heads * 49152 * 576;
    if (prune) products -= (p - 1) * (layer - kv);
    size_t expected = products / (32 * 16);
    fprintf(stderr, "Q4 column updates separate=%zu fused=%zu expected=%zu\n",
            separate_updates, fused_updates, expected);
    /* On the pinned GGUF and prompt every weight and activation qualifies.
     * A guard permanently stuck at false would preserve the scores. */
    return separate_updates == (ASIF_Q4_LAYOUT == 1 ? expected : 0) &&
           fused_updates == (ASIF_Q4_LAYOUT == 2 ? expected : 0);
}
