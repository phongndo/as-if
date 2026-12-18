/* Link the same product.o as the model drivers, replacing its external
 * callees with observers. Tag every returned lane by call index and lane.
 * In particular, rewriting the previous column of an odd tail is visible
 * even though the true dot product would give the previous value. */
#define _GNU_SOURCE
#include "../../experiments/matrix/product.h"
#include "../../kernels/x86_64/dot.h"
#include "../../kernels/x86_64/fixed.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

static uintptr_t left, right, dest;
static uint32_t serial;
static enum product current;

static void emit(uint32_t a, uint32_t b, uint32_t c, uint32_t d) {
    uint32_t record[] = {a,b,c,d};
    if (fwrite(record, sizeof record, 1, stdout) != 1) abort();
}

static uint32_t offset(const void *p, uintptr_t base) {
    uintptr_t n = (uintptr_t)p - base;
    if (n > UINT32_MAX) abort();
    return n;
}

static __m256 observe(enum product q, const void *x, const void *y, size_t k) {
    if (current != q || k > UINT32_MAX) abort();
    emit(offset(x, left), offset(y, right), k, UINT32_MAX);
    uint32_t tag[8];
    for (int i = 0; i < 8; ++i) tag[i] = 0x3f000000 + ++serial;
    return _mm256_castsi256_ps(_mm256_loadu_si256((const __m256i_u *)tag));
}

__m256 as_if_bf16_4x2(const void *x, const void *y, size_t k) {
    return observe(PACKED_ROWS, x, y, k);
}

__m256 as_if_bf16_4x2_narrow(const void *x, const void *y, size_t k) {
    return observe(NARROW_ROWS, x, y, k);
}

static void row(int k, float *dst, const void *x, const void *y) {
    if (current != GGML_ROWS && current != GGML_ONE) abort();
    emit(offset(x, left), offset(y, right), k, offset(dst, dest));
    uint32_t tag = 0x3f000000 + ++serial;
    memcpy(dst, &tag, sizeof tag);
}

static void observe_cases(size_t m, size_t n, size_t k, const enum product *paths,
                          unsigned count, unsigned first) {
    const size_t length = (m+n)*2*k + 128;
    unsigned char *a = mmap(NULL, length, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    float *buf = malloc((m*n+2)*sizeof(float));
    if (a == MAP_FAILED || !buf) abort();
    float *c = buf+1;
    left = (uintptr_t)(a+2);
    right = (uintptr_t)(a+2*m*k+62);
    dest = (uintptr_t)c;
    for (unsigned i = 0; i < count; ++i) {
        serial = 0;
        current = paths[i];
        memset(buf, 0xa5, (m*n+2)*sizeof(float));
        emit(first+i, m, n, k);
        if (matrix_product(current, row, m, n, k, (const void *)left, k,
                           (const void *)right, k, c, m) != READY) abort();
        if (fwrite(buf, sizeof(float), m*n+2, stdout) != m*n+2) abort();
    }
    free(buf);
    if (munmap(a, length)) abort();
}

static void check(size_t m, size_t n, size_t k) {
    const enum product paths[] = {GGML_ROWS, PACKED_ROWS, NARROW_ROWS};
    observe_cases(m, n, k, paths, sizeof paths/sizeof *paths, 0);
}

#include "fixed_calls.h"

int main(int argc, char **argv) {
    if (argc == 2 && !strcmp(argv[1], "--fixed")) {
        fixed_shapes();
        return fflush(stdout) != 0;
    }
    if (argc != 1) return 2;
    const size_t k[] = {64,576,1024,1088,1536};
    for (size_t i = 0; i < sizeof k/sizeof *k; ++i)
        for (size_t m = 4; m <= 36; m += 4)
            for (size_t n = 2; n <= 9; ++n)
                check(m, n, k[i]);
    check(576,64,576);
    check(192,64,576);
    check(1536,64,576);
    check(576,64,1536);
    check(49152,3,576);
    return fflush(stdout) != 0;
}
