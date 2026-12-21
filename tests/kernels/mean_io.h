#ifndef AS_IF_MEAN_IO_H
#define AS_IF_MEAN_IO_H

#define _DEFAULT_SOURCE
#define _DARWIN_C_SOURCE
#include "square_mean.h"
#include <fenv.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <unistd.h>
#if defined(__x86_64__)
#include <xmmintrin.h>
#endif

static void require(int ok) {
    if (!ok) abort();
}

static uint32_t read32(void) {
    uint32_t w;
    require(fread(&w, 4, 1, stdin) == 1);
    return w;
}

static void emit(const void *p, size_t n) {
    require(fwrite(p, 1, n, stdout) == n);
}

static void environment(void) {
    require(fegetround() == FE_TONEAREST);
#if defined(__x86_64__)
    require((_mm_getcsr() & 0xffc0) == 0x1f80);
#endif
}

static float *prepare(size_t bytes, long page) {
    unsigned char *p = mmap(NULL, bytes + page, PROT_READ | PROT_WRITE,
                            MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    require(p != MAP_FAILED && !mprotect(p + bytes, page, PROT_NONE));
    return (float *)(p + bytes);
}

#endif
