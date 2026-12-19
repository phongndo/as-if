#include "team.h"
#include "../../kernels/x86_64/fixed.h"

typedef const unsigned char *input;

static inline __m512bh load(input p) {
    return (__m512bh)_mm512_loadu_si512(p);
}

static inline __m512 dot(__m512 c, __m512bh a, __m512bh b) {
    return _mm512_dpbf16_ps(c, a, b);
}

#include "range.h"

/* C always has the original column pitch. Do not let a worker that
 * sees a provisional NaN request a team-wide fallback: that would
 * break both ownership and agreement on which barriers to execute. */
static void direct(row_fn *row, size_t m, size_t rows, size_t n, size_t k,
                   input a, input b, float *c) {
    for (size_t i = 0; i < rows; ++i)
        for (size_t j = 0; j < n; ++j)
            row((int)k, c+m*j+i, a+2*k*i, b+2*k*j);
}

static bool span(const void *p, uint64_t bytes) {
    return bytes <= PTRDIFF_MAX && (uintptr_t)p <= UINTPTR_MAX-bytes;
}

static bool disjoint(const void *p, uint64_t n, const void *q, uint64_t m) {
    return (uintptr_t)p+n <= (uintptr_t)q || (uintptr_t)q+m <= (uintptr_t)p;
}

bool team_product(enum implementation impl, row_fn *row, int ith, int nth,
                  int64_t m, int64_t n, int64_t k,
                  const void *left, int64_t lda, const void *right, int64_t ldb,
                  float *out, int64_t ldc, struct portion *done) {
    if (ith < 0 || ith >= nth || m <= 0 || m > INT32_MAX || n <= 0 || n > INT32_MAX ||
        (k != 64 && k != 576 && k != 1536) || lda != k || ldb != k || ldc != m ||
        (_mm_getcsr() & 0xffc0u) != 0x1f80u || (unsigned)impl > LINKED ||
        (impl != ASSEMBLY && !row) || !left || !right || !out || !done)
        return false;
    const int r = n == 1 ? 8 : 4;
    const int width = n >= 3 ? 3 : (int)n;
    const uint64_t x = 2*k*m, y = 2*k*n, z = UINT64_C(4)*m*n;
    if (m % r || (uintptr_t)left % 2 || (uintptr_t)right % 2 || (uintptr_t)out % 4 ||
        !span(left, x) || !span(right, y) || !span(out, z) ||
        !disjoint(left, x, out, z) || !disjoint(right, y, out, z))
        return false;
    const int64_t units = m/r;
    const int64_t first = units*ith/nth*r, end = units*(ith+1)/nth*r;
    *done = (struct portion){first, end, 0};
    if (first == end) return true;
    const size_t rows = end-first;
    input a = (input)left + 2*k*first, b = right;
    float *c = out+first;
    if (impl == LINKED) {
        direct(row, m, rows, n, k, a, b, c);
        return true;
    }
    const size_t height = k <= 1024 ? 4 : 2;
#define FIXED(name,h,w,pitch) \
    if (k == pitch && r == h && width == w) { \
        if (impl == ASSEMBLY) { \
            if (panels(name, false, h, w, height*h, m, rows, n, pitch, a, b, c) != READY) \
                __builtin_trap(); \
            return true; \
        } \
        enum matrix_status status = panels(plain_##name, true, h, w, height*h, m, rows, n, \
                                           pitch, a, b, c); \
        if (status == DECLINE) __builtin_trap(); \
        if (status == REDO) { \
            direct(row, m, rows, n, pitch, a, b, c); \
            done->retries = 1; \
        } \
        return true; \
    }
#include "fixed.inc"
#undef FIXED
    __builtin_trap();
}
