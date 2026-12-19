/* Link the live team object to tagged calls. Exercise one worker at a
 * time with a fresh output so that writes to a neighbor cannot hide. */
#define _GNU_SOURCE
#include "../../experiments/matrix/team.h"
#include "../../kernels/x86_64/fixed.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

static uintptr_t left, right;
static uint32_t serial;

static void emit(uint32_t a, uint32_t b, uint32_t c, uint32_t d) {
    uint32_t h[] = {a, b, c, d};
    if (fwrite(h, sizeof h, 1, stdout) != 1) abort();
}

static uint32_t offset(const void *p, uintptr_t base) {
    uintptr_t n = (uintptr_t)p - base;
    if (n > UINT32_MAX) abort();
    return n;
}

#define FIXED(name,r,w,pitch) \
    __m512 name(const void *a, const void *b, size_t k) { \
        if (k != pitch) abort(); \
        emit(offset(a, left), offset(b, right), k, (r<<24) | (w<<16) | pitch); \
        uint32_t tag[16]; \
        for (int i = 0; i < 16; ++i) tag[i] = 0x3f000000 + ++serial; \
        return _mm512_castsi512_ps(_mm512_loadu_si512(tag)); \
    }
#include "fixed.inc"
#undef FIXED

static void record(int nth, int m, int n, int k) {
    size_t length = (m+n)*2*k+128;
    unsigned char *a = mmap(NULL, length, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    size_t bytes = (m*n+2)*sizeof(float);
    float *buf = malloc(bytes);
    if (a == MAP_FAILED || !buf) abort();
    left = (uintptr_t)(a+2);
    right = (uintptr_t)(a+2*m*k+62);
    emit(nth, m, n, k);
    for (int i = 0; i < nth; ++i) {
        struct portion z;
        memset(buf, 0xa5, bytes);
        serial = 0;
        if (!team_product(ASSEMBLY, NULL, i, nth, m, n, k, (void *)left, k,
                          (void *)right, k, buf+1, m, &z)) abort();
        emit(i, z.first, z.end, z.retries);
        if (fwrite(buf, bytes, 1, stdout) != 1) abort();
    }
    free(buf);
    if (munmap(a, length)) abort();
}

int main(void) {
    static const int pitch[] = {64,576,1536};
    for (int i = 0; i < 3; ++i)
        for (int nth = 1; nth <= 8; ++nth)
            for (int tiles = 1; tiles <= 10; ++tiles)
                for (int n = 1; n <= 9; ++n)
                    record(nth, tiles*(n == 1 ? 8 : 4), n, pitch[i]);
    for (int nth = 2; nth <= 8; nth *= 2) {
        record(nth, 49152, 1, 576);
        record(nth, 576, 64, 576);
        record(nth, 192, 65, 576);
        record(nth, 1536, 11, 576);
        record(nth, 576, 32, 1536);
    }
    return fflush(stdout) != 0;
}
