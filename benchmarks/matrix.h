#ifndef AS_IF_MATRIX_H
#define AS_IF_MATRIX_H
#include <stdint.h>

/* Single-worker driver: reset on every command. Keep these counts in
 * both timing arms so that falling back cannot pass unnoticed. */
struct matrix_stats {
    uint64_t rows, batch, ready, redo, words, attention, vector, large;
};

void matrix_init(void);
void matrix_select(int command);
struct matrix_stats matrix_counts(void);
void matrix_verify(int prompt, int steps, int all_logits, int sequential);
void matrix_report(const char *phase, int queries, int repeats, int all_logits);
#endif
