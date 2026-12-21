// Memory tests and binary transport only. Numerical expectations live in
// square_mean.py. The row ends immediately before an inaccessible page.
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

static void report_guard(double t, uint32_t n) {
    float a = -1.0f;
    uint32_t hit = as_if_mean_guard(t, n, &a);
    emit(&hit, 4);
    emit(&a, 4);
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

int main(void) {
    environment();
    const uint32_t max_n = 65536;
    long page = sysconf(_SC_PAGESIZE);
    require(page > 0 && sizeof(float) == 4 && sizeof(double) == 8);
    size_t bytes = (((max_n + 1) * 4 + page - 1) / page) * page;
    float *input = prepare(bytes, page), *output = prepare(bytes, page);
#if !AS_IF_MEAN_X86
    puts("portable");
#elif defined(__AVX512F__)
    puts("avx512");
#else
    puts("avx2");
#endif
    uint32_t guards = read32();
    for (uint32_t i = 0; i < guards; ++i) {
        double t;
        require(fread(&t, sizeof t, 1, stdin) == 1);
        report_guard(t, read32());
    }
    uint32_t rows = read32();
    require(guards && rows);
    for (uint32_t i = 0; i < rows; ++i) {
        uint32_t n = read32();
        require(n <= max_n);
        float eps;
        require(fread(&eps, sizeof eps, 1, stdin) == 1);
        float *x = input - n, *y = output - n;
        x[-1] = y[-1] = -17.0f;
        if (n) {
            require(fread(x, sizeof *x, n, stdin) == n);
            // Poison disjoint destinations relative to the expected bits.
            require(fread(y, sizeof *y, n, stdin) == n);
        }
        const double serial = as_if_mean_serial_sum(x, n);
        const double tree = as_if_mean_tree(x, n);
        emit(&serial, 8);
        emit(&tree, 8);
        const struct as_if_mean_result result = as_if_mean_reduce(x, n);
        const uint32_t accepted = result.accepted;
        const float candidate = accepted ? result.value : -1.0f;
        emit(&accepted, 4);
        emit(&candidate, 4);
        const float a = as_if_mean_serial(x, n);
        const float b = as_if_square_mean(x, n);
        emit(&a, 4);
        emit(&b, 4);
        as_if_rms_ordered(x, y, n, eps);
        if (n) {
            emit(x, 4 * n);
            emit(y, 4 * n);
        }
        as_if_rms_ordered(x, x, n, eps);
        if (n) emit(x, 4 * n);
        require(x[-1] == -17.0f && y[-1] == -17.0f);
    }
    require(getc(stdin) == EOF && !ferror(stdin));
    environment();
    require(!munmap((unsigned char *)input - bytes, bytes + page));
    require(!munmap((unsigned char *)output - bytes, bytes + page));
    emit(&rows, 4);
    return fflush(stdout) || ferror(stdout);
}
