/* Compare the public functions of the image with those that Clang makes from the headers with other
 * flags: image64 LIBRARY NAME COUNT. NaN results agree by class.
 *
 * This is a sample. A quarter of the inputs are words with any bits, and the others have exponents
 * around that of 1, where most functions are neither 0 nor infinite. The first ones are all pairs
 * and triples of a few special words. */
#include <dlfcn.h>
#include <inttypes.h>
#include <stdio.h>

#include "functions.h" /* written by image64_test.py: the headers, and the list FUNCTIONS */

typedef union {
    double (*d1)(double);
    double (*d2)(double, double);
    double (*d3)(double, double, double);
    float (*f2)(float, float);
    float (*f3)(float, float, float);
    void *symbol;
} function;

static const struct {
    const char *name;
    int kind; /* the number of arguments, and 10 more for binary32 */
    function plain;
} ALL[] = {FUNCTIONS};

static const uint64_t SPECIAL[] = {
    0, 1, 0x000fffffffffffff, 0x0010000000000000, 0x3c90000000000000, 0x3fdfffffffffffff,
    0x3fe0000000000000, 0x3feccccccccccccd, 0x3fefffffffffffff, 0x3ff0000000000000,
    0x3ff0000000000001, 0x4000000000000000, 0x4008000000000000, 0x4024000000000000,
    0x4086232bdd7abcd2, 0x40862e42fefa39ef, 0x4090cc0000000000, 0x4340000000000000,
    0x7fefffffffffffff, 0x7ff0000000000000, 0x7ff8000000000000,
};
#define SPECIALS (sizeof SPECIAL / sizeof *SPECIAL)

static uint64_t state = 0x9e3779b97f4a7c15;
static uint64_t next(void) {
    state ^= state >> 12;
    state ^= state << 25;
    state ^= state >> 27;
    return state * 0x2545f4914f6cdd1d;
}

/* Argument k of input i as a binary64 word. */
static uint64_t word(uint64_t i, int k) {
    uint64_t base = 2 * SPECIALS, at = i;
    for (int j = 0; j < k; j++) at /= base;
    if (i < base * base * base) return SPECIAL[at % base / 2] | (at % base & 1) << 63;
    uint64_t r = next();
    if (i % 4 == 0) return r;
    uint64_t wide = i % 4 == 1 ? 70 : i % 4 == 2 ? 24 : 6;
    uint64_t e = 0x3ff + 10 * (i % 4 != 3) + 1 - next() % wide;
    return (r & 0x800fffffffffffff) | e << 52;
}

static uint32_t narrow(uint64_t u) {
    uint32_t s = (uint32_t)(u >> 32) & 0x80000000;
    int e = (int)(u >> 52 & 0x7ff) - 1023 + 127;
    uint32_t f = (uint32_t)(u >> 29) & 0x7fffff;
    if ((u >> 52 & 0x7ff) == 0x7ff) return s | 0x7f800000 | f;
    return e < 0 || e > 254 ? s | f : s | (uint32_t)e << 23 | f;
}

static uint64_t call(function f, int kind, const uint64_t *w) {
    double x = asif_m64_u2d(w[0]), y = asif_m64_u2d(w[1]), z = asif_m64_u2d(w[2]);
    float a = asif_m64_u2f((uint32_t)w[0]), b = asif_m64_u2f((uint32_t)w[1]);
    float c = asif_m64_u2f((uint32_t)w[2]);
    switch (kind) {
    case 1: return asif_m64_d2u(f.d1(x));
    case 2: return asif_m64_d2u(f.d2(x, y));
    case 3: return asif_m64_d2u(f.d3(x, y, z));
    case 12: return asif_m64_f2u(f.f2(a, b));
    default: return asif_m64_f2u(f.f3(a, b, c));
    }
}

static int nan_word(uint64_t u, int kind) {
    return kind > 10 ? (u & 0x7fffffff) > 0x7f800000 : u << 1 > 0xffe0000000000000;
}

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    void *library = dlopen(argv[1], RTLD_NOW);
    if (!library) return fprintf(stderr, "%s\n", dlerror()), 2;
    uint64_t count = strtoull(argv[3], NULL, 10), wrong = 0, nans = 0;
    for (size_t j = 0; j < sizeof ALL / sizeof *ALL; j++) {
        if (strcmp(ALL[j].name, argv[2]) != 0) continue;
        function image = {.symbol = dlsym(library, ALL[j].name)};
        if (!image.symbol || image.symbol == ALL[j].plain.symbol) return 2;
        for (uint64_t i = 0; i < count; i++) {
            uint64_t w[3];
            for (int k = 0; k < 3; k++) {
                w[k] = word(i, k);
                if (ALL[j].kind > 10) w[k] = narrow(w[k]);
            }
            uint64_t want = call(ALL[j].plain, ALL[j].kind, w), got = call(image, ALL[j].kind, w);
            int both = nan_word(want, ALL[j].kind) && nan_word(got, ALL[j].kind);
            nans += (uint64_t)both;
            if (want == got || both) continue;
            if (wrong++ < 3)
                printf("%s of %" PRIx64 " %" PRIx64 " %" PRIx64 ": %" PRIx64 " and not %" PRIx64
                       "\n", argv[2], w[0], w[1], w[2], got, want);
        }
        printf("%s: %" PRIu64 " inputs, %" PRIu64 " differ, %" PRIu64 " NaN\n", argv[2], count,
               wrong, nans);
        return wrong != 0;
    }
    return 2;
}
