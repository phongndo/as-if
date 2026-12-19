#ifndef AS_IF_TEAM_H
#define AS_IF_TEAM_H

#include "product.h"

/* All workers use the same policy and shapes, pitches and CPU modes.
 * Each calls this function once with a different index. The caller
 * synchronizes before the first call and after the last one. A and B
 * are contiguous, naturally aligned, possibly overlapping BF16 inputs.
 * C is a disjoint contiguous array of m*n floats. Each worker supplies
 * its own private portion. Caller supplies mapped storage and checks ISA.
 * LINKED and COMPILER also require the linked ggml single-row callback.
 * A false result leaves the output and portion unchanged. */
enum implementation { ASSEMBLY, COMPILER, LINKED };

struct portion {
    int64_t first, end;
    unsigned retries;
};

bool team_product(enum implementation impl, row_fn *row, int ith, int nth,
                  int64_t m, int64_t n, int64_t k,
                  const void *a, int64_t lda, const void *b, int64_t ldb,
                  float *c, int64_t ldc, struct portion *done);

#endif
