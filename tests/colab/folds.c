/* Time the root and quotient folds against the same loops without them, on a
 * machine that has only this static binary. See benchmarks/folds-plan.md.
 * The driver and its inputs target baseline x86-64. Only the loops need v4. */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include "../../benchmarks/clock.h"

enum { BLOCKS = 30, MIN_NS = 1000000, WARM_NS = 20000000 };

typedef void root_fn(const void *, const void *, uint8_t *, size_t);
typedef void quot_fn(const void *, const void *, uint8_t *, size_t, double);
#define ARM(a)                                                                   \
    extern root_fn a##_root32_clt, a##_root64_clt;                               \
    extern quot_fn a##_filter32_one, a##_filter64_one;
ARM(stock) ARM(fold) ARM(again)

/* Input generators and the integer quotient oracle from the Zen 5 studies. */
void inputs32(float *, float *, size_t, unsigned, int);
void inputs64(double *, double *, size_t, unsigned, int);
void quotient_inputs(unsigned, void *, void *, uint8_t *, size_t, uint64_t, uint64_t,
                     unsigned, int, int);

struct arm { root_fn *root; quot_fn *quot; };
struct test { const char *name; unsigned width; struct arm base, cand; int control; };
#define ROOT(a, w) {a##_root##w##_clt, 0}
#define QUOT(a, w) {0, a##_filter##w##_one}
static const struct test tests[] = {
    {"root32", 32, ROOT(stock, 32), ROOT(fold, 32), 0},
    {"root64", 64, ROOT(stock, 64), ROOT(fold, 64), 0},
    {"quot32", 32, QUOT(stock, 32), QUOT(fold, 32), 0},
    {"quot64", 64, QUOT(stock, 64), QUOT(fold, 64), 0},
    /* Two copies of the stock loop. Their ratio shows the noise. */
    {"root32-same", 32, ROOT(stock, 32), ROOT(again, 32), 1},
    {"quot32-same", 32, QUOT(stock, 32), QUOT(again, 32), 1},
};
static const size_t sizes[] = {7, 17, 257, 2048, 65539, 8388608};
static const unsigned seeds[] = {11, 29, 47};

static void *buffer(size_t bytes, size_t offset) {
    char *p = aligned_alloc(64, (bytes + offset + 127) / 64 * 64);
    if (!p) abort();
    memset(p, 0, (bytes + offset + 127) / 64 * 64);
    return p + offset;
}

static uint64_t call(struct arm a, const void *x, const void *y, uint8_t *d, size_t n,
                     size_t reps) {
    uint64_t start = ns();
    for (size_t i = 0; i < reps; ++i)
        if (a.root) a.root(x, y, d, n);
        else a.quot(x, y, d, n, 1.0);
    return ns() - start;
}

/* Complement every byte first, so a skipped store cannot pass. */
static uint64_t checked(struct arm a, const void *x, const void *y, uint8_t *d,
                        const uint8_t *want, size_t n, size_t reps, const char *what) {
    for (size_t i = 0; i < n; ++i) d[i] = (uint8_t)~want[i];
    uint64_t t = call(a, x, y, d, n, reps);
    for (size_t i = 0; i < n; ++i)
        if (d[i] != want[i]) {
            fprintf(stderr, "%s n=%zu: byte %zu is %u, not %u\n", what, n, i, d[i], want[i]);
            exit(1);
        }
    return t;
}

static uint64_t draw(uint64_t *s) {
    *s ^= *s << 13;
    *s ^= *s >> 7;
    return *s ^= *s << 17;
}

static void run(const struct test *t, size_t n, unsigned seed, int timed) {
    /* Odd lengths start one element and three output bytes off a cache line. */
    size_t bytes = t->width / 8, off = n % 2;
    void *x = buffer(n * bytes, off * bytes), *y = buffer(n * bytes, off * bytes);
    uint8_t *want = buffer(n, 0), *d = buffer(n, 3 * off);
    if (t->base.quot) {
        uint64_t one = UINT64_C(0x3ff0000000000000);
        quotient_inputs(t->width, x, y, want, n, one, t->width == 32 ? 0x3f800000 : one,
                        seed, 0, 0);
    } else if (t->width == 32) {
        inputs32(x, y, n, seed, 0);
        for (size_t i = 0; i < n; ++i)
            want[i] = __builtin_sqrtf(((float *)x)[i]) < 0x1.800002p0f;
    } else {
        inputs64(x, y, n, seed, 0);
        for (size_t i = 0; i < n; ++i)
            want[i] = __builtin_sqrt(((double *)x)[i]) < 0x1.8000000000001p0;
    }
    size_t ones = 0;
    for (size_t i = 0; i < n; ++i) ones += want[i];
    checked(t->base, x, y, d, want, n, 1, t->name);
    checked(t->cand, x, y, d, want, n, 1, t->name);
    if (timed) {
        size_t reps = 1;
        for (uint64_t spent = 0; spent < WARM_NS;) {
            uint64_t a = checked(t->base, x, y, d, want, n, reps, t->name);
            uint64_t b = checked(t->cand, x, y, d, want, n, reps, t->name);
            spent += a + b;
            if ((a < b ? a : b) < MIN_NS) reps *= 2, spent = 0;
        }
        uint64_t state = UINT64_C(0x9e3779b97f4a7c15) ^ seed;
        for (int block = 0; block < BLOCKS; ++block) {
            int first = (int)(draw(&state) >> 63);
            uint64_t time[2];
            for (int k = 0; k < 2; ++k) {
                int arm = first ^ k;
                time[arm] = checked(arm ? t->cand : t->base, x, y, d, want, n, reps, t->name);
            }
            printf("%s,%zu,%u,%d,%s,%zu,%" PRIu64 ",%" PRIu64 "\n", t->name, n, seed, block,
                   first ? "fold" : "stock", reps, time[0], time[1]);
        }
        fflush(stdout);
    } else {
        printf("%s n=%zu seed=%u matches, %zu true\n", t->name, n, seed, ones);
    }
    free((char *)x - off * bytes);
    free((char *)y - off * bytes);
    free(want);
    free(d - 3 * off);
}

int main(int argc, char **argv) {
    int timed = argc == 2 && !strcmp(argv[1], "time");
    if (!timed && !(argc == 2 && !strcmp(argv[1], "check"))) return 2;
    if (timed) puts("case,n,seed,block,first,reps,stock_ns,fold_ns");
    for (size_t s = 0; s < sizeof seeds / sizeof *seeds; ++s)
        for (size_t i = 0; i < sizeof tests / sizeof *tests; ++i)
            for (size_t k = 0; k < sizeof sizes / sizeof *sizes; ++k)
                if (!tests[i].control || sizes[k] == 2048)
                    run(&tests[i], sizes[k], seeds[s], timed);
}
