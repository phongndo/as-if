#ifndef ASIF_BENCH_COLUMNS_H
#define ASIF_BENCH_COLUMNS_H
#include <stddef.h>
#include <stdint.h>

/* A packed model contains layout-specific types. All its operations and
 * destruction stay in the same translation unit as construction. */
enum { PROMPT = 41, STEPS = 8, VOCAB = 49152, PLANES = 30 * 3, WIDTH = 64 };
typedef int (*Forward)(void *, const uint32_t *, uint32_t *);
typedef struct {
    unsigned layout;
    void *(*load)(const char *, size_t *, size_t *);
    void (*drop)(void *);
    Forward prefill, decode;
} ColumnArm;

extern const ColumnArm rows, separate, guarded;
#endif
