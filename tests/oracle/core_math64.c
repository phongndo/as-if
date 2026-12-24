/* Compare one function of kernels/math64 with CORE-MATH on pseudorandom words, with threads, and on
 * the hardest inputs that CORE-MATH lists for it, with both signs.
 *
 * core_math64.py defines NAME, HEADER and one of UNARY64, BINARY64 and BINARY32. A third of the
 * inputs are uniform words. The others have exponents near that of 1, where most functions have most
 * of their finite results. NaN results only have to be quiet. For a signaling NaN as an argument C
 * leaves the result open: CORE-MATH always returns a NaN, and kernels/math64 treats it like a quiet
 * one. */
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include HEADER

#define PASTE(a, b, c) a##b##c
#define OURS(name) PASTE(as_if_, name, _cr)
#define THEIRS(name) PASTE(cr_, name, )

static uint64_t inputs, seed, planted;
static int threads;
static atomic_uint_fast64_t wrong, flipped;

/* 1 for the first number among the results from the input `planted` on: the control flips its last
 * bit. A NaN would hide that. */
static uint64_t flip(uint64_t i, int nan) {
    return i >= planted && !nan && atomic_exchange(&flipped, 1) == 0;
}

static uint64_t mix(uint64_t z) {
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9;
    z = (z ^ (z >> 27)) * 0x94d049bb133111eb;
    return z ^ (z >> 31);
}

#ifndef BINARY32
static int signaling(uint64_t u) { return (u << 1) > 0xffe0000000000000 && !(u >> 51 & 1); }

static uint64_t number(const char *s, char **end) { return asif_m64_d2u(strtod(s, end)); }
#define SIGNALING 0x7ff0000000000001
#define SIGN 0x8000000000000000
#endif

#if defined BINARY64
double THEIRS(NAME)(double, double);

/* A uniform word, or one with an exponent in a window of 8 or of 128 around that of 1. */
static uint64_t word(uint64_t i, uint64_t u) {
    if (i % 3 == 0) return u;
    uint64_t e = i % 3 == 1 ? 1023 - 4 + (u >> 52) % 8 : 1023 - 64 + (u >> 52) % 128;
    return (u & 0x800fffffffffffff) | e << 52;
}

static int differ(uint64_t x, uint64_t y, uint64_t i) {
    uint64_t a = asif_m64_d2u(OURS(NAME)(asif_m64_u2d(x), asif_m64_u2d(y)));
    a ^= flip(i, (a << 1) > 0xffe0000000000000);
    uint64_t b = asif_m64_d2u(THEIRS(NAME)(asif_m64_u2d(x), asif_m64_u2d(y)));
    if (a == b) return 0;
    uint64_t quiet = 0x7ff8000000000000;
    if ((b & quiet) == quiet && ((a & quiet) == quiet || signaling(x) || signaling(y))) return 0;
    if (atomic_load(&wrong) < 5)
        printf("%016llx %016llx: %016llx, CORE-MATH %016llx\n", (unsigned long long)x,
               (unsigned long long)y, (unsigned long long)a, (unsigned long long)b);
    return 1;
}

static int random_differs(uint64_t i) {
    uint64_t u = mix(seed + i * 0x9e3779b97f4a7c15), v = mix(u + 0x9e3779b97f4a7c15);
    return differ(word(i, u), word(i / 3, v), i);
}
#elif defined UNARY64
double THEIRS(NAME)(double);

/* A uniform word, or one with an exponent in a window of 32 or of 128 around that of 1. */
static uint64_t word(uint64_t i) {
    uint64_t u = mix(seed + i * 0x9e3779b97f4a7c15);
    if (i % 3 == 0) return u;
    uint64_t e = i % 3 == 1 ? 1023 - 20 + (u >> 52) % 32 : 1023 - 64 + (u >> 52) % 128;
    return (u & 0x800fffffffffffff) | e << 52;
}

static int differ(uint64_t u, uint64_t unused, uint64_t i) {
    (void)unused;
    uint64_t a = asif_m64_d2u(OURS(NAME)(asif_m64_u2d(u)));
    a ^= flip(i, (a << 1) > 0xffe0000000000000);
    uint64_t b = asif_m64_d2u(THEIRS(NAME)(asif_m64_u2d(u)));
    if (a == b) return 0;
    uint64_t quiet = 0x7ff8000000000000;
    if ((b & quiet) == quiet && ((a & quiet) == quiet || signaling(u))) return 0;
    if (atomic_load(&wrong) < 5)
        printf("%016llx: %016llx, CORE-MATH %016llx\n", (unsigned long long)u,
               (unsigned long long)a, (unsigned long long)b);
    return 1;
}

static int random_differs(uint64_t i) { return differ(word(i), 0, i); }
#else
float THEIRS(NAME)(float, float);

static int signaling(uint32_t u) { return (u << 1) > 0xff000000 && !(u >> 22 & 1); }

static uint32_t word(uint64_t i, uint32_t u) {
    if (i % 3 == 0) return u;
    uint32_t e = i % 3 == 1 ? 127 - 4 + (u >> 23) % 8 : 127 - 32 + (u >> 23) % 64;
    return (u & 0x807fffff) | e << 23;
}

static int differ(uint64_t xx, uint64_t yy, uint64_t i) {
    uint32_t x = (uint32_t)xx, y = (uint32_t)yy;
    uint32_t a = asif_m64_f2u(OURS(NAME)(asif_m64_u2f(x), asif_m64_u2f(y)));
    a ^= (uint32_t)flip(i, (a << 1) > 0xff000000);
    uint32_t b = asif_m64_f2u(THEIRS(NAME)(asif_m64_u2f(x), asif_m64_u2f(y)));
    if (a == b) return 0;
    uint32_t quiet = 0x7fc00000;
    if ((b & quiet) == quiet && ((a & quiet) == quiet || signaling(x) || signaling(y))) return 0;
    if (atomic_load(&wrong) < 5) printf("%08x %08x: %08x, CORE-MATH %08x\n", x, y, a, b);
    return 1;
}

static int random_differs(uint64_t i) {
    uint64_t u = mix(seed + i * 0x9e3779b97f4a7c15);
    return differ(word(i, (uint32_t)u), word(i / 3, (uint32_t)(u >> 32)), i);
}

static uint64_t number(const char *s, char **end) { return asif_m64_f2u(strtof(s, end)); }
#define SIGNALING 0x7f800001
#define SIGN 0x80000000
#endif

/* The word that s starts with, or 0 for none. */
static int read_word(char **s, uint64_t *w) {
    char *end, *t = *s + (**s == '+' || **s == '-');
    if (strncmp(t, "snan", 4) == 0) {
        *w = SIGNALING | (**s == '-' ? SIGN : 0);
        end = t + 4;
    } else {
        *w = number(*s, &end);
        if (end == *s) return 0;
    }
    *s = end;
    return 1;
}

/* Lines "x" or "x,y", and comments after a #. */
static uint64_t listed(const char *path) {
    FILE *f = fopen(path, "r");
    if (!f) exit(2);
    char line[512];
    uint64_t n = 0;
    while (fgets(line, sizeof line, f)) {
        char *s = line;
        uint64_t x, y = 0;
        if (*s == '#' || *s == '\n') continue;
        if (!read_word(&s, &x) || (*s == ',' && (s++, !read_word(&s, &y)))) {
            printf("cannot read %s", line);
            exit(2);
        }
        for (int k = 0; k < 4; k++, n++)
            if (differ(x ^ (k & 1 ? SIGN : 0), y ^ (k & 2 ? SIGN : 0), 0))
                atomic_fetch_add(&wrong, 1);
    }
    fclose(f);
    return n;
}

static void *work(void *arg) {
    uint64_t t = (uint64_t)(uintptr_t)arg;
    for (uint64_t i = t; i < inputs; i += (uint64_t)threads)
        if (random_differs(i)) atomic_fetch_add(&wrong, 1);
    return NULL;
}

int main(int argc, char **argv) {
    if (argc != 6) return 2;
    threads = atoi(argv[1]);
    inputs = strtoull(argv[2], NULL, 10);
    seed = strtoull(argv[3], NULL, 10);
    planted = strtoull(argv[4], NULL, 10);
    pthread_t pool[256];
    if (threads < 1 || threads > 256) return 2;
    for (int t = 0; t < threads; t++)
        if (pthread_create(&pool[t], NULL, work, (void *)(uintptr_t)t)) return 2;
    for (int t = 0; t < threads; t++) pthread_join(pool[t], NULL);
    uint64_t hard = argv[5][0] ? listed(argv[5]) : 0, n = atomic_load(&wrong);
    printf("inputs=%llu listed=%llu mismatches=%llu\n", (unsigned long long)inputs,
           (unsigned long long)hard, (unsigned long long)n);
    return n != 0;
}
