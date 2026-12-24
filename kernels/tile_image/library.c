/* `asif_q4_columns_tile` of kernels/x86_64/q4_columns.h for 1 and 8 tokens, each as a function of its
 * own, for the proofs about its machine code. Only x86-64 has it.
 *
 * The header is used as it is, with the flags of benchmarks/columns.mk. In a program that uses the
 * header the compiler puts copies of the tile into `asif_q4_columns_range`. A theorem about the
 * functions here does not cover those copies. */
#include "../x86_64/q4_columns.h"
#include "boundary.h"

void as_if_q4_tile1_fused(const AsIfQ4ColumnBlock *restrict panel,
    const AsIfQ8Block *restrict X, float *restrict Y, size_t nb, size_t M) {
    asif_q4_columns_tile(panel, X, Y, nb, M, 1, 1);
}

void as_if_q4_tile1_separate(const AsIfQ4ColumnBlock *restrict panel,
    const AsIfQ8Block *restrict X, float *restrict Y, size_t nb, size_t M) {
    asif_q4_columns_tile(panel, X, Y, nb, M, 1, 0);
}

void as_if_q4_tile8_fused(const AsIfQ4ColumnBlock *restrict panel,
    const AsIfQ8Block *restrict X, float *restrict Y, size_t nb, size_t M) {
    asif_q4_columns_tile(panel, X, Y, nb, M, 8, 1);
}

void as_if_q4_tile8_separate(const AsIfQ4ColumnBlock *restrict panel,
    const AsIfQ8Block *restrict X, float *restrict Y, size_t nb, size_t M) {
    asif_q4_columns_tile(panel, X, Y, nb, M, 8, 0);
}
