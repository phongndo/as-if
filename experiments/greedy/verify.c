#include "verify.h"
#include <immintrin.h>
#include <stdlib.h>

int32_t greedy_max(const float *scores, int vocab) {
    if (vocab <= 0 || vocab > 65536 || vocab % 16) abort();
    __m512 top = _mm512_loadu_ps(scores);
    for (int i = 16; i < vocab; i += 16)
        top = _mm512_max_ps(top, _mm512_loadu_ps(scores+i));
    top = _mm512_set1_ps(_mm512_reduce_max_ps(top));
    for (int i = 0; i < vocab; i += 16) {
        unsigned match = _mm512_cmp_ps_mask(top, _mm512_loadu_ps(scores+i), _CMP_EQ_OQ);
        if (match) return i + __builtin_ctz(match);
    }
    abort();
}

struct commitment greedy_accept(int32_t known, const int32_t *t, const float *rows,
                                int n, int budget, int vocab, const uint8_t *terminal) {
    if (n < 0 || n > budget || budget > 256) abort();
    if (!budget) return (struct commitment){0, -1, false};
    for (int i = 0; i < n; ++i) {
        if ((unsigned)known >= (unsigned)vocab) abort();
        if (t[i] != known) return (struct commitment){i, known, false};
        if (terminal[known]) return (struct commitment){i+1, -1, true};
        if (i+1 == budget) return (struct commitment){i+1, -1, false};
        known = greedy_max(rows + (size_t)i*vocab, vocab);
    }
    return (struct commitment){n, known, false};
}

/* Pack up to four IDs without hash collisions. Read only initialized
 * history, including the known input of this round. Look up a suffix
 * against the latest occurrence with a known following token. */
static uint64_t key(const int32_t *t, int n) {
    uint64_t v = 0;
    for (int i = 0; i < n; ++i) v = (v << 16) | (uint16_t)t[i];
    return v;
}

static int lookup(const int32_t *t, int length, int used, int *matched) {
    for (int n = 4; n >= 2; --n) {
        if (length <= n) continue;
        uint64_t suffix = key(t + used - n, n);
        for (int j = length-1; j >= n; --j) {
            if (key(t+j-n, n) == suffix) {
                *matched = n;
                return j;
            }
        }
    }
    return -1;
}

int greedy_draft(int method, int32_t *h, int length, int limit) {
    if (length < 1 || length > 256 || limit < 0 || limit > 256-length) abort();
    if (!limit) return 0;
    int matched, j = lookup(h, length, length, &matched);
    if (j < 0) return 0;
    if (method == 'I') {
        /* Each new suffix can consult the history, but the proposed
         * tokens never extend the dictionary. */
        h[length] = h[j];
        for (int i = 1; i < limit; ++i) {
            j = lookup(h, length, length+i, &matched);
            if (j < 0) return i;
            h[length+i] = h[j];
        }
        return limit;
    }
    if (method == 'A') {
        while (matched < j && h[length-1-matched] == h[j-1-matched]) ++matched;
        /* Count the known token in the intended widths: 3, 6, 9, 12.
         * The last group can be shortened by the remaining budget. */
        int guesses = matched == 2 ? 2 : matched < 5 ? 5 : matched < 8 ? 8 : 11;
        if (limit > guesses) limit = guesses;
    } else if (method != 'L') abort();
    /* Copy overlapping matches forward; a repeated phrase can be
     * shorter than the proposal. */
    for (int i = 0; i < limit; ++i) h[length+i] = h[j+i];
    return limit;
}
