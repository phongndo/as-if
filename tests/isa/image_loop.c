/* Compare the loops of an image with the C code: image_loop LIBRARY COUNT.
 *
 * Each function runs COUNT times on its own arrays, and the same source with usual flags runs on a
 * copy of them. Then all arrays have to be equal, also the inputs and the values around the
 * outputs. Two NaNs count as equal. The arrays are random, so this is a sample. In half of the
 * calls all numbers are finite and near 1. In the others up to one of 16 is a zero, an infinity, a
 * NaN or any word. One of four rows of the RMSNorm has a sum of 2^24 + 1 times a power of 4. If the
 * length is a power of 2, its mean is in the middle between two numbers of binary32, and the
 * kernels have to add the row in order. */
#include <dlfcn.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

#include "../../kernels/loop_image/library.c"

static uint64_t state = 0x9e3779b97f4a7c15;
static uint64_t next(void) {
    state ^= state >> 12;
    state ^= state << 25;
    state ^= state >> 27;
    return state * 0x2545f4914f6cdd1d;
}
static ptrdiff_t below(ptrdiff_t n) { return (ptrdiff_t)(next() % (uint64_t)n); }

/* The arrays of a call: [0] for the image and [1] for the C code. */
enum { DOUBLES = 1 << 13, WORDS = 1 << 10, FLOATS = 1 << 12 };
static double d[2][DOUBLES];
static int64_t w[2][WORDS];
static float f[2][FLOATS];
static uint64_t rare; /* One of so many numbers is special, or none for 0. */

static double number(void) {
    uint64_t r = next();
    if (rare && next() % rare == 0) {
        static const double SPECIAL[] = {0.0, -0.0, INFINITY, -INFINITY, NAN, 0x1p-1074, 0x1p1023};
        r >>= 1;
        if (r % 8 < 7) return SPECIAL[r % 8];
        r = next();
        return as_if_sum_value(r);
    }
    double x = as_if_sum_value((uint64_t)(1023 - 8 + (r & 15)) << 52 | r >> 12);
    return r & 16 ? x : -x;
}

/* New numbers in the first `n` places of each kind. */
static void fill(ptrdiff_t doubles, ptrdiff_t floats) {
    static const uint64_t RARE[] = {0, 0, 16, 512};
    rare = RARE[next() % 4];
    if (doubles > DOUBLES || floats > FLOATS) abort();
    for (ptrdiff_t i = 0; i < doubles; i++) d[0][i] = number();
    for (ptrdiff_t i = 0; i < floats; i++) f[0][i] = (float)number();
}
static void copy(void) {
    memcpy(d[1], d[0], sizeof d[0]);
    memcpy(w[1], w[0], sizeof w[0]);
    memcpy(f[1], f[0], sizeof f[0]);
}
static uint64_t differ(void) {
    uint64_t wrong = 0;
    for (int i = 0; i < DOUBLES; i++)
        wrong += memcmp(&d[0][i], &d[1][i], 8) && !(isnan(d[0][i]) && isnan(d[1][i]));
    for (int i = 0; i < WORDS; i++) wrong += w[0][i] != w[1][i];
    for (int i = 0; i < FLOATS; i++)
        wrong += memcmp(&f[0][i], &f[1][i], 4) && !(isnan(f[0][i]) && isnan(f[1][i]));
    return wrong;
}

/* Rows of n floats where the sum of the squares is 2^24 + 1 times a power of 4. */
static void middle(float *x, ptrdiff_t n, ptrdiff_t rows) {
    for (; rows; rows--, x += n) {
        if (n < 2 || next() % 4) continue;
        float unit = (float)as_if_sum_value((uint64_t)(1023 - 8 + below(16)) << 52);
        ptrdiff_t first = below(n), second = (first + 1 + below(n - 1)) % n;
        memset(x, 0, (size_t)n * sizeof *x);
        x[first] = unit * 4096;
        x[second] = -unit;
    }
}

/* `CALL` with the function `call` and the arrays `j`, once for the image and once for C. */
#define BOTH(NAME, CALL)                                               \
    do {                                                               \
        __typeof__(NAME) *call = (__typeof__(NAME) *)dlsym(image, #NAME); \
        if (!call) return fprintf(stderr, #NAME " is missing\n"), 2;   \
        copy();                                                        \
        for (int j = 0; j < 2; j++, call = NAME) CALL;                 \
        wrong += differ();                                             \
    } while (0)
/* The same with an argument in a struct, `STRUCT[j]`, which has to stay as it is. */
#define BOTH_WITH(STRUCT, NAME, CALL)                                  \
    do {                                                               \
        char before[sizeof STRUCT];                                    \
        memcpy(before, STRUCT, sizeof STRUCT);                         \
        BOTH(NAME, CALL);                                              \
        wrong += memcmp(before, STRUCT, sizeof STRUCT) != 0;           \
    } while (0)
#define FUNCTION(NAME, ...)                                            \
    do {                                                               \
        uint64_t wrong = 0;                                            \
        for (uint64_t i = 0; i < count; i++) __VA_ARGS__               \
        printf(#NAME ": %" PRIu64 " calls, %" PRIu64 " differ\n", count, wrong); \
        failed += wrong != 0;                                          \
    } while (0)

int main(int argc, char **argv) {
    void *image = argc == 3 ? dlopen(argv[1], RTLD_NOW) : NULL;
    if (!image) return fprintf(stderr, "image_loop LIBRARY COUNT\n"), 2;
    uint64_t count = strtoull(argv[2], NULL, 10);
    int failed = 0;
    enum { G = NI_LINE_GROUP };
    as_if_filter filter[2];
    as_if_lanes lanes[2];

    /* A filter reads the numbers from the start of the arrays and writes from `out` on. */
    FUNCTION(as_if_uniform_group, {
        ptrdiff_t length = 1 + below(20), size = 1 + below(12), out = (length + size) * G + 8;
        fill(out + length * G + 8, 0);
        BOTH(as_if_uniform_group, call(d[j], d[j] + out, length, size));
    });
    FUNCTION(as_if_uniform_line, {
        ptrdiff_t length = 1 + below(200), size = 1 + below(40), out = length + size + 8;
        fill(out + length + 8, 0);
        BOTH(as_if_uniform_line, call(d[j], d[j] + out, length, size));
    });
    FUNCTION(as_if_correlate_group, {
        int symmetric = (int)below(3) - 1;
        ptrdiff_t length = below(20), s1 = below(9), s2 = symmetric ? s1 : below(9);
        ptrdiff_t in = 32 + s1 * G, out = 32 + (length + s1 + s2) * G + 8;
        fill(out + length * G + 8, 0);
        for (int j = 0; j < 2; j++) filter[j] = (as_if_filter){d[j] + 12, s1, s2, symmetric};
        BOTH_WITH(filter, as_if_correlate_group,
                  call(d[j] + in, d[j] + out, length, &filter[j]));
    });
    FUNCTION(as_if_correlate_line, {
        int symmetric = (int)below(3) - 1;
        ptrdiff_t length = below(100), s1 = below(9), s2 = symmetric ? s1 : below(9);
        ptrdiff_t in = 32 + s1, out = 32 + length + s1 + s2 + 8;
        fill(out + length + 8, 0);
        for (int j = 0; j < 2; j++) filter[j] = (as_if_filter){d[j] + 12, s1, s2, symmetric};
        BOTH_WITH(filter, as_if_correlate_line,
                  call(d[j] + in, d[j] + out, length, &filter[j]));
    });
    FUNCTION(as_if_corr_columns, {
        ptrdiff_t n = below(64), k = n + 8;
        double rec = 1.0 / (double)(1 + below(100));
        fill(5 * k, 0);
        BOTH(as_if_corr_columns,
             call(d[j], rec, d[j] + k, d[j] + 2 * k, d[j] + 3 * k, d[j] + 4 * k, n));
    });
    FUNCTION(as_if_corr_cross, {
        ptrdiff_t n = below(40), step = n + below(4) + 1, rows = below(14), k = rows * step + 4;
        fill(2 * k + n + 8, 0);
        BOTH(as_if_corr_cross, call(d[j] + 2 * k, d[j], d[j] + k, step, rows, n));
    });
    FUNCTION(as_if_corr_lanes, {
        ptrdiff_t n = below(CORR_PANEL + 1), step = n + 1 + below(4), rows = below(8);
        ptrdiff_t k = rows * step, last = 3 * k + 64;
        fill(last + 5 * CORR_PANEL + 8, 0);
        for (ptrdiff_t y = 0; y < k; y++) {
            w[0][y] = below(4) != 0;
            w[0][k + y] = below(4) != 0;
            d[0][2 * k + y] = (double)w[0][k + y];
            if (!w[0][k + y]) d[0][k + y] = 0;
        }
        for (ptrdiff_t y = 0; y < CORR_PANEL; y++) w[0][2 * k + y] = below(32);
        for (ptrdiff_t y = 0; y < 64; y++) d[0][3 * k + y] = y ? 1.0 / (double)y : 0;
        for (int j = 0; j < 2; j++)
            lanes[j] = (as_if_lanes){d[j], w[j],         d[j] + k, d[j] + 2 * k, w[j] + k,
                                     step, d[j] + 3 * k, rows,     n};
        BOTH_WITH(lanes, as_if_corr_lanes, call(&lanes[j], d[j] + last, w[j] + 2 * k));
    });
    /* The RMSNorm also runs in place. */
    static const float EPS[] = {0, 1e-6f, 1e-5f, 1};
    FUNCTION(as_if_rms_ordered_rows, {
        ptrdiff_t n = below(next() % 2 ? 40 : 400), out = next() % 4 ? n + 8 : 0;
        float eps = EPS[next() % 4];
        fill(0, out + n + 8);
        middle(f[0], n, 1);
        BOTH(as_if_rms_ordered_rows, call(f[j], f[j] + out, (uint32_t)n, eps));
    });
    FUNCTION(as_if_rms_observed_rows, {
        ptrdiff_t n = below(next() % 2 ? 40 : 200), rows = below(6);
        ptrdiff_t out = next() % 4 ? n * rows + 8 : 0;
        float eps = EPS[next() % 4];
        fill(0, out + n * rows + 8);
        middle(f[0], n, rows);
        BOTH(as_if_rms_observed_rows, call(f[j], f[j] + out, (uint32_t)n, (size_t)rows, eps));
    });
    return failed != 0;
}
