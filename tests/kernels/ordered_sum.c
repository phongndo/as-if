// The driver transports raw IEEE words. The independent integer oracle
// supplies the expected serial and speculative traces and guard results.
#include "mean_io.h"
#include "ordered_sum.h"

static void guard(enum as_if_summand op, struct as_if_signed_pair r, uint32_t n) {
    float out = -1;
    uint32_t hit = as_if_signed_guard(op, r, n, &out);
    emit(&hit, sizeof hit);
    emit(&out, sizeof out);
}

static inline __attribute__((always_inline)) void row(enum as_if_summand op, const float *x,
                                                       const float *y, uint32_t n) {
    double s = as_if_signed_serial(op, x, y, n);
    struct as_if_signed_pair r = as_if_signed_tree(op, x, y, n);
    emit(&s, 8);
    emit(&r.sum, 8);
    emit(&r.norm, 8);
    guard(op, r, n);
    float result = op == AS_IF_INPUT           ? as_if_ordered_sum(x, n)
                   : op == AS_IF_FLOAT_PRODUCT ? as_if_ordered_dot(x, y, n)
                                               : as_if_ordered_dot_wide(x, y, n);
    emit(&result, 4);
}

int main(void) {
    environment();
    long page = sysconf(_SC_PAGESIZE);
    const uint32_t max_n = 65536;
    require(page > 0 && sizeof(float) == 4 && sizeof(double) == 8);
    size_t bytes = ((max_n * 4 + page - 1) / page) * page;
    float *a = prepare(bytes, page), *b = prepare(bytes, page);
    void *xa = (unsigned char *)a - bytes, *yb = (unsigned char *)b - bytes;
#if defined(__AVX512F__)
    puts("avx512");
#elif defined(__AVX2__)
    puts("avx2");
#else
    puts("portable");
#endif
    emit(&(uint32_t){AS_IF_SIGNED_FMA}, 4);
    uint32_t guards = read32();
    for (uint32_t i = 0; i < guards; ++i) {
        uint32_t op = read32(), n = read32();
        struct as_if_signed_pair r;
        require(op <= AS_IF_WIDE_PRODUCT);
        require(fread(&r.sum, 8, 1, stdin) == 1);
        require(fread(&r.norm, 8, 1, stdin) == 1);
        guard((enum as_if_summand)op, r, n);
    }
    uint32_t rows = read32();
    require(guards && rows);
    for (uint32_t i = 0; i < rows; ++i) {
        uint32_t op = read32(), n = read32(), alias = read32();
        require(op <= AS_IF_WIDE_PRODUCT && n <= max_n && alias <= 1);
        float *x = a - n, *y = b - n;
        if (n) {
            require(fread(x, 4, n, stdin) == n);
            if (op && !alias) require(fread(y, 4, n, stdin) == n);
        }
        require(!mprotect(xa, bytes, PROT_READ) && !mprotect(yb, bytes, PROT_READ));
        if (alias) y = x;
        if (op == AS_IF_INPUT) row(AS_IF_INPUT, x, NULL, n);
        else if (op == AS_IF_FLOAT_PRODUCT) row(AS_IF_FLOAT_PRODUCT, x, y, n);
        else row(AS_IF_WIDE_PRODUCT, x, y, n);
        require(!mprotect(xa, bytes, PROT_READ | PROT_WRITE));
        require(!mprotect(yb, bytes, PROT_READ | PROT_WRITE));
    }
    require(getc(stdin) == EOF && !ferror(stdin));
    environment();
    require(!munmap(xa, bytes + page) && !munmap(yb, bytes + page));
    emit(&rows, 4);
    return fflush(stdout) || ferror(stdout);
}
