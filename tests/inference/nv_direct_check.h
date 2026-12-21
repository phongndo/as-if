/* Linux test harness only. All direct paths read the same validated
 * records as the packed implementation. Check exact boundaries even in
 * optimized builds where a widened final load might overrun a row. */
#include "x86_64/nv_q8_stream.h"
#include <sys/mman.h>
#include <unistd.h>

typedef struct {
    uint8_t *base, *end;
    size_t size;
} Guard;

static Guard immutable(const uint8_t *data, size_t n) {
    long page = sysconf(_SC_PAGESIZE);
    CHECK(page > 0 && n < SIZE_MAX - 2 * page);
    size_t size = (n / page + (n % page != 0) + 1) * page;
    uint8_t *p = mmap(NULL, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    CHECK(p != MAP_FAILED);
    uint8_t *end = p + size - page;
    memcpy(end - n, data, n);
    CHECK(mprotect(p, size - page, PROT_READ) == 0);
    CHECK(mprotect(end, page, PROT_NONE) == 0);
    return (Guard){p, end, size};
}

static unsigned direct_check(const uint8_t *w, size_t nw, const uint8_t *x, size_t nx,
                             const float *reference, unsigned rows) {
    Guard gw = immutable(w, nw), gx = immutable(x, nx);
    float *out = malloc((rows + 2) * sizeof(float));
    CHECK(out && rows >= 8 && !(nw % rows));
    size_t stride = nw / rows;
    memset(out, 0xa5, (rows + 2) * sizeof(float));
    typedef int (*Matrix)(const uint8_t *, size_t, const uint8_t *, size_t, float *, size_t);
    typedef void (*Row)(int, float *, size_t, const void *, size_t, const void *, size_t, int);
    const Matrix matrix[] = {asif_nv_q8_direct, asif_nv_q8_scaled, asif_nv_q8_grouped,
                             asif_nv_q8_stream, asif_nv_q8_three, asif_nv_q8_cover};
    const Row row[] = {asif_nv_q8_vec_dot, asif_nv_q8_split, asif_nv_q8_late,
                       asif_nv_q8_interleave};
    enum { matrices = sizeof matrix / sizeof *matrix, variants = matrices + sizeof row / sizeof *row };
    for (unsigned k = 0; k < matrices; k++) {
        Matrix f = matrix[k];
        CHECK(!f(w, nw - 1, x, nx, out + 1, rows));
        CHECK(!f(w, nw, x, nx - 1, out + 1, rows));
        CHECK(!f(w, nw, x, 0, out + 1, rows));
        CHECK(!f(w, nw, x, nx, out + 1, 0));
        CHECK(!f(w, 0, x, nx, out + 1, SIZE_MAX / stride + 1));
        CHECK(!f(w, nw, x, nx, NULL, rows));
        CHECK(!f(NULL, nw, x, nx, out + 1, rows));
        CHECK(!f(w, nw, NULL, nx, out + 1, rows));
    }
    for (unsigned i = 0; i < 4 * (rows + 2); i++)
        CHECK(((uint8_t *)out)[i] == 0xa5);

    unsigned verified[variants] = {0};
    for (int guard = 0; guard < 2; guard++) {
        const uint8_t *a = guard ? gw.end - nw : w;
        const uint8_t *b = guard ? gx.end - nx : x;
        /* Include shapes that reach only the tail and every remainder
         * after a four-row loop. All end at the last accessible byte. */
        const unsigned lengths[] = {1, 2, 3, rows - 3, rows - 2, rows - 1, rows};
        for (unsigned k = 0; k < variants; k++) {
            for (unsigned t = 0; t < sizeof lengths / sizeof *lengths; t++) {
                unsigned n = lengths[t], first = rows - n;
                memset(out, 0xa5, (n + 2) * sizeof(float));
                for (unsigned i = 0; i < 4 * n; i++)
                    ((uint8_t *)(out + 1))[i] = ~((const uint8_t *)(reference + first))[i];
                if (k >= matrices) {
                    for (unsigned i = 0; i < n; i++)
                        row[k - matrices]((int)(nx / 68 * 64), out + i + 1, 0, a + (first + i) * stride,
                                   0, b, 0, 1);
                } else {
                    CHECK(matrix[k](a + first * stride, n * stride, b, nx, out + 1, n));
                }
                CHECK(!memcmp(out + 1, reference + first, 4 * n));
                /* Send each complete result to the external oracle. */
                if (n == rows)
                    CHECK(fwrite(out + 1, 4, n, stdout) == n);
                verified[k] += n;
                for (unsigned i = 0; i < 4; i++)
                    CHECK(((uint8_t *)out)[i] == 0xa5 && ((uint8_t *)(out + n + 1))[i] == 0xa5);
                CHECK(!memcmp(w, gw.end - nw, nw) && !memcmp(x, gx.end - nx, nx));
            }
        }
    }
    free(out);
    CHECK(munmap(gw.base, gw.size) == 0 && munmap(gx.base, gx.size) == 0);
    for (unsigned i = 0; i < variants; i++)
        CHECK(verified[i] == 8 * rows);
    return 8 * variants * rows;
}

/* Exercise every position in the expanded 16-lane vector. Rotate the
 * other scales too, so a broadcast masquerading as a shuffle fails. */
static unsigned direct_scale(unsigned h, float half) {
    unsigned expanded = 0;
    uint16_t bits = h;
    float lift = asif_nv_direct_lift((const uint8_t *)&bits);
    CHECK(lift == ldexpf(half, 112) && !signbit(lift));
    uint16_t other = 31743 - h;
    uint8_t x[68] = {[2] = 1, [3] = 0x7c}; /* discarded bytes would be an sNaN */
    memcpy(x, &bits, 2);
    memcpy(x + 34, &other, 2);
    float right = ldexpf((float)((other & 1023) + (other >= 1024 ? 1024 : 0)),
                        (other < 1024 ? 1 : (int)(other >> 10)) - 25);
    __m128 split = asif_nv_scale_input(x, 0).d;
    __m128 late = asif_nv_scale_input(x, 1).d;
    for (unsigned i = 0; i < 127; i++) {
        uint8_t scales[] = {i, (i + 1) % 127, (i + 39) % 127, (i + 83) % 127, 249, 255, 1, 0};
        float got[16], early[16], delayed[16];
        _mm512_storeu_ps(early, asif_nv_scale_expand(scales, split));
        _mm512_storeu_ps(delayed, asif_nv_scale_expand(scales, late));
        _mm512_storeu_ps(got, _mm512_mul_ps(asif_nv_direct_scale(scales), _mm512_set1_ps(lift)));
        for (unsigned j = 0; j < 4; j++) {
            unsigned s = scales[j];
            float w = ldexpf((float)((s & 7) + (s >= 8 ? 8 : 0)), (s < 8 ? 1 : (int)(s >> 3)) - 11);
            float expect = w * (j < 2 ? half : right);
            for (unsigned k = 0; k < 4; k++) {
                unsigned p = j * 4 + k;
                CHECK(got[p] == w * half && !signbit(got[p]));
                CHECK(early[p] == expect && !signbit(early[p]));
                CHECK(delayed[p] == expect * 0x1p-7f && !signbit(delayed[p]));
                ++expanded;
            }
        }
    }
    return expanded;
}
