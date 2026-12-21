// Probe the real Clang pipelines plus instrumented opt output. The
// reference values and all path expectations come from Python integers.
#include "mean_io.h"

#define DECL(prefix)                                                                               \
    float prefix##extent_sum(const float *, const unsigned long long *);                           \
    float prefix##row_sum(const float *, unsigned);                                                \
    float prefix##dot32(const float *, const float *, size_t);                                     \
    float prefix##dot64(const float *, const float *, int);                                        \
    void prefix##rows64(const float *, const float *, float *, unsigned, unsigned)
DECL(stock_);
DECL(split_);
DECL(default_);

typedef float test(const float *, const float *, uint64_t);
extern test probe0, probe1, probe2, probe3;
extern test force0, force1, force2, force3;
extern test length0, length1, length2, length3;
static test *const probe[] = {probe0, probe1, probe2, probe3};
static test *const force[] = {force0, force1, force2, force3};
static test *const length[] = {length0, length1, length2, length3};
uint32_t path;
double tree, magnitude;

static void trace(unsigned op, const float *x, const float *y, unsigned n) {
    path = 0;
    tree = magnitude = -1;
    float value = probe[op](x, y, n);
    float candidate = force[op](x, y, n);
    emit(&path, 4);
    emit(&tree, 8);
    emit(&magnitude, 8);
    emit(&value, 4);
    emit(&candidate, 4);
}

#define TRY(prefix)                                                                                \
    do {                                                                                           \
        float out = op == 0   ? prefix##row_sum(x, n)                                             \
                    : op == 1 ? prefix##dot32(x, y, n)                                            \
                              : prefix##dot64(x, y, (int)n);                                      \
        emit(&out, 4);                                                                             \
        if (op == 0) {                                                                             \
            unsigned long long width = 0x8000000100000000ULL + n;                                  \
            float live = prefix##extent_sum(x, &width);                                            \
            width |= 0x80000000ULL;                                                                \
            float skipped = prefix##extent_sum(NULL, &width);                                      \
            emit(&live, 4);                                                                        \
            emit(&skipped, 4);                                                                     \
        }                                                                                          \
        if (op == 2 && n % 3 == 0) {                                                               \
            float v[3];                                                                            \
            prefix##rows64(x, y, v, 3, n / 3);                                                    \
            emit(v, sizeof v);                                                                     \
        }                                                                                          \
    } while (0)

int main(void) {
    environment();
    long page = sysconf(_SC_PAGESIZE);
    const uint32_t max_n = 65536;
    require(page > 0 && sizeof(float) == 4 && sizeof(double) == 8);
    size_t bytes = ((max_n * 4 + page - 1) / page) * page;
    float *a = prepare(bytes, page), *b = prepare(bytes, page);
    void *xa = (unsigned char *)a - bytes, *yb = (unsigned char *)b - bytes;
    uint32_t sizes = read32();
    for (uint32_t i = 0; i < sizes; ++i) {
        uint64_t n;
        require(fread(&n, 8, 1, stdin) == 1);
        for (int j = 0; j != 4; ++j) {
            float hit = length[j](NULL, NULL, n);
            emit(&hit, 4);
        }
    }
    uint32_t rows = read32();
    require(rows && sizes);
    for (uint32_t i = 0; i < rows; ++i) {
        uint32_t op = read32(), n = read32(), alias = read32();
        require(op <= 2 && n <= max_n && alias <= 1);
        float *x = a - n, *y = b - n;
        if (n) {
            require(fread(x, 4, n, stdin) == n);
            if (op && !alias) require(fread(y, 4, n, stdin) == n);
        }
        if (alias) y = x;
        if (!op) y = NULL;
        require(!mprotect(xa, bytes, PROT_READ) && !mprotect(yb, bytes, PROT_READ));
        trace(op, x, y, n);
        if (op == 2) trace(3, x, y, n);
        TRY(stock_);
        TRY(split_);
        TRY(default_);
        require(!mprotect(xa, bytes, PROT_READ | PROT_WRITE));
        require(!mprotect(yb, bytes, PROT_READ | PROT_WRITE));
    }
    require(getc(stdin) == EOF && !ferror(stdin));
    environment();
    require(!munmap(xa, bytes + page) && !munmap(yb, bytes + page));
    emit(&rows, 4);
    return fflush(stdout) || ferror(stdout);
}
