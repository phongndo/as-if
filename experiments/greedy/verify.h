#ifndef AS_IF_GREEDY_VERIFY_H
#define AS_IF_GREEDY_VERIFY_H

#include <stdbool.h>
#include <stdint.h>

/* Single sequence, finite scores, at most 2^16 tokens in the vocabulary.
 * This experiment uses a vocabulary which is a multiple of 16. */
int32_t greedy_max(const float *scores, int vocab);

struct commitment {
    int kept;
    int32_t next;
    bool stop;
};

/* Rows contain scores AFTER evaluating their corresponding proposals.
 * next is unused (-1) if the budget is reached or the sequence stops. */
struct commitment greedy_accept(int32_t known, const int32_t *proposals, const float *rows,
                                int n, int budget, int vocab, const uint8_t *terminal);

/* h includes the token already selected from the last committed scores.
 * Only continuations observed before this call are lookup candidates.
 * Return the number of additional guesses appended, up to limit. */
int greedy_draft(int method, int32_t *h, int length, int limit);

#endif
