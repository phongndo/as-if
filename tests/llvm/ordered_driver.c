// Raw word protocol for tests/kernels/ordered_llvm.py. The final input and destination
// elements touch the end of their mappings. No arithmetic oracle here.
#define _DEFAULT_SOURCE
#include <fenv.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <unistd.h>
#include <xmmintrin.h>

extern float square_sum(const float *, size_t);
extern float square_mean(const float *, unsigned);
extern void normalize_rows(const float *, float *, unsigned, unsigned, float);
extern float test(const float *, uint64_t, uint64_t);
extern float force(const float *, uint64_t, uint64_t);
extern uint32_t path;

static void check(int ok) {
    if (!ok) abort();
}

static uint32_t word(void) {
    uint32_t v;
    check(fread(&v, 4, 1, stdin) == 1);
    return v;
}

static float *buffer(size_t bytes, long page) {
    unsigned char *p = mmap(NULL, bytes + page, PROT_READ | PROT_WRITE,
                            MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    check(p != MAP_FAILED && mprotect(p + bytes, page, PROT_NONE) == 0);
    return (float *)(p + bytes);
}

static void environment(void) {
    check(fegetround() == FE_TONEAREST && (_mm_getcsr() & 0xffc0) == 0x1f80);
}

int main(void) {
    const unsigned max = 65536;
    long page = sysconf(_SC_PAGESIZE);
    check(page > 0);
    size_t bytes = ((size_t)(max + 1) * 4 + page - 1) / page * page;
    float *end = buffer(bytes, page), *dest = buffer(bytes, page);
    environment();
    uint32_t cases = word();
    check(cases);
    for (uint32_t c = 0; c < cases; ++c) {
        uint32_t n = word(), rows = word();
        float eps;
        check(rows && n <= max / rows && fread(&eps, 4, 1, stdin) == 1);
        size_t count = rows * n;
        float *x = end - count, *y = dest - count;
        x[-1] = y[-1] = -17.0f;
        check(fread(x, 4, count, stdin) == count && fread(y, 4, count, stdin) == count);
        for (uint32_t i = 0; i < rows; ++i) {
            float *p = x + i * n;
            path = 0;
            float a = test(p, n, n + 1);
            float b = force(p, n, n + 1);
            float sum = square_sum(p, n), mean = n ? square_mean(p, n) : 0;
            float answers[] = {sum, mean, a, b};
            check(fwrite(&path, 4, 1, stdout) == 1 && fwrite(answers, 4, 4, stdout) == 4);
        }
        if (n) normalize_rows(x, y, n, rows, eps);
        check(fwrite(x, 4, count, stdout) == count && fwrite(y, 4, count, stdout) == count);
        check(x[-1] == -17.0f && y[-1] == -17.0f);
    }
    check(getc(stdin) == EOF && !ferror(stdin));
    environment();
    check(munmap((unsigned char *)end - bytes, bytes + page) == 0 &&
          munmap((unsigned char *)dest - bytes, bytes + page) == 0);
    check(fwrite(&cases, 4, 1, stdout) == 1);
    return fflush(stdout) || ferror(stdout);
}
