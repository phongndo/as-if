#ifndef AS_IF_PRODUCT_H
#define AS_IF_PRODUCT_H
#include <stddef.h>
#include <stdbool.h>
#include <stdint.h>

/* A and B are contiguous BF16 rows, C[j*m+i] the binary32 dot product
 * of rows A[i] and B[j]. C must be disjoint from A and B. Caller checks
 * the ISA; this is a single-worker experiment on the reference host. */
enum product {
    GGML_ROWS,      /* tiled traversal, one original function call per dot */
    PLAIN_ROWS,     /* 4x2 intrinsics with separate horizontal reductions */
    PACKED_ROWS,    /* decoded 4x2, binary64 merge */
    NARROW_ROWS,    /* decoded 4x2, binary32 merge */
    PLAIN_BATCH,    /* 4x4 intrinsics, one accumulator, separate reductions */
    PACKED_BATCH,   /* 4x4 intrinsics, one accumulator, packed reductions */
};

typedef void row_fn(int, float *, const void *, const void *);
/* DECLINE leaves C untouched. REDO means that a provisional result was
 * written and the caller must replace it in full with its reference.
 * Some compiled reductions exchange NaN operands. */
enum matrix_status { DECLINE, READY, REDO };
enum matrix_status matrix_product(enum product which, row_fn *row, int64_t m, int64_t n, int64_t k,
                                  const void *a, int64_t lda, const void *b, int64_t ldb,
                                  float *c, int64_t ldc);
#endif
