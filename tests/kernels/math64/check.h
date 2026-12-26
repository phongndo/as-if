/* Shared parts of the tests in this directory: a reference from MPFR, inputs and a report.
 *
 * A test compares words with the one rounding, to nearest even with gradual underflow, of a number
 * that MPFR computes. NaNs agree by class. */
#ifndef ASIF_MATH64_CHECK_H
#define ASIF_MATH64_CHECK_H

#include <float.h>
#include <mpfr.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* The arrays of limbs that a function allocated and did not free. The model in Lean does not see
 * them, so `report` counts them. */
static long arrays;
static void *counted_calloc(size_t n, size_t size) {
    void *p = calloc(n, size);
    arrays += p != NULL;
    return p;
}
/* The ln_side initialization defect changes calloc to malloc. Its free
 * still belongs in the same ledger. */
static void *counted_malloc(size_t size) {
    void *p = malloc(size);
    arrays += p != NULL;
    return p;
}
static void counted_free(void *p) {
    arrays -= p != NULL;
    free(p);
}
#define calloc counted_calloc
#define malloc counted_malloc
#define free counted_free
#include "kernels/math64/base.h"
#undef calloc
#undef malloc
#undef free

#define COUNT(a) (sizeof(a) / sizeof *(a))
#define D2U asif_m64_d2u
#define U2D asif_m64_u2d
#define F2U asif_m64_f2u
#define U2F asif_m64_u2f

/* A number as MPFR has it: 200 bits, rounded toward zero, and whether something was cut off. The
 * callers compute with MPFR_RNDZ and pass on the ternary value. One sticky bit then keeps the exact
 * number on its side of every midpoint, so the one rounding below is that of the exact number. */
#define PRECISION 200

static void sticky(mpfr_t out, mpfr_srcptr x, int inexact) {
    mpfr_set(out, x, MPFR_RNDZ); /* `out` has more bits than x. */
    if (inexact && mpfr_regular_p(out)) {
        if (mpfr_sgn(out) > 0) mpfr_nextabove(out);
        else mpfr_nextbelow(out);
    }
}

static inline void range(long emin, long emax) { mpfr_set_emin(emin); mpfr_set_emax(emax); }

/* The nearest word to the exact value of `x`, of any precision. */
static double exact_to_double(mpfr_srcptr x) {
    mpfr_t r;
    mpfr_init2(r, 53);
    long emin = mpfr_get_emin(), emax = mpfr_get_emax();
    int t = mpfr_set(r, x, MPFR_RNDN);
    range(-1073, 1024);
    t = mpfr_check_range(r, t, MPFR_RNDN);
    mpfr_subnormalize(r, t, MPFR_RNDN);
    double d = mpfr_get_d(r, MPFR_RNDN);
    range(emin, emax);
    mpfr_clear(r);
    return d;
}

static float exact_to_float(mpfr_srcptr x) {
    mpfr_t r;
    mpfr_init2(r, 24);
    long emin = mpfr_get_emin(), emax = mpfr_get_emax();
    int t = mpfr_set(r, x, MPFR_RNDN);
    range(-148, 128);
    t = mpfr_check_range(r, t, MPFR_RNDN);
    mpfr_subnormalize(r, t, MPFR_RNDN);
    float f = mpfr_get_flt(r, MPFR_RNDN);
    range(emin, emax);
    mpfr_clear(r);
    return f;
}

/* The same for a number that MPFR_RNDZ computed with PRECISION bits and this ternary value. */
static double to_double(mpfr_srcptr x, int inexact) {
    mpfr_t s;
    mpfr_init2(s, PRECISION + 64);
    sticky(s, x, inexact);
    double d = exact_to_double(s);
    mpfr_clear(s);
    return d;
}

static float to_float(mpfr_srcptr x, int inexact) {
    mpfr_t s;
    mpfr_init2(s, PRECISION + 64);
    sticky(s, x, inexact);
    float f = exact_to_float(s);
    mpfr_clear(s);
    return f;
}

/* xorshift64* with a fixed seed. */
static uint64_t rng_state = 0x9e3779b97f4a7c15ull;
static inline uint64_t rng(void) {
    rng_state ^= rng_state >> 12;
    rng_state ^= rng_state << 25;
    rng_state ^= rng_state >> 27;
    return rng_state * 0x2545f4914f6cdd1dull;
}

static const uint64_t EDGES64[] = {
    0, 1, 2, 3, 0x000fffffffffffff, 0x0010000000000000, 0x0010000000000001, 0x001fffffffffffff,
    0x0020000000000000, 0x3c90000000000000, 0x3c9fffffffffffff, 0x3ca0000000000000,
    0x3ca0000000000001, 0x3cb0000000000000, 0x3e40000000000000, 0x3f50000000000000,
    0x3fd0000000000000, 0x3fdfffffffffffff, 0x3fe0000000000000, 0x3fe0000000000001,
    0x3fe62e42fefa39ef, 0x3fefffffffffffff, 0x3ff0000000000000, 0x3ff0000000000001,
    0x3ff8000000000000, 0x3fffffffffffffff, 0x4000000000000000, 0x4005bf0a8b145769,
    0x4008000000000000, 0x400921fb54442d18, 0x4024000000000000, 0x403e000000000000,
    0x4086232bdd7abcd2, 0x40862e42fefa39ef, 0x40862e42fefa39f0, 0x4087000000000000,
    0x408fffffffffffff, 0x4090000000000000, 0x4090c80000000000, 0x4090cc0000000000,
    0x41dfffffffc00000, 0x41e0000000000000, 0x432fffffffffffff, 0x4330000000000000,
    0x4330000000000001, 0x433fffffffffffff, 0x4340000000000000, 0x4350000000000000,
    0x43e0000000000000, 0x43f0000000000000, 0x7fdfffffffffffff, 0x7fe0000000000000,
    0x7fefffffffffffff, 0x7ff0000000000000, 0x7ff0000000000001, 0x7ff8000000000000,
    0x7fffffffffffffff,
};
static const uint32_t EDGES32[] = {
    0, 1, 2, 3, 0x003fffff, 0x00400000, 0x007fffff, 0x00800000, 0x00800001, 0x00ffffff, 0x01000000,
    0x1a000000, 0x1fffffff, 0x20000000, 0x32ffffff, 0x33000000, 0x33000001, 0x337fffff, 0x33800000,
    0x33800001, 0x34000000, 0x3b000000, 0x3dcccccd, 0x3effffff, 0x3f000000, 0x3f000001, 0x3f317218,
    0x3f7fffff, 0x3f800000, 0x3f800001, 0x3fbfffff, 0x3fc00000, 0x3fffffff, 0x40000000, 0x40400000,
    0x40490fdb, 0x40800000, 0x40a00000, 0x41200000, 0x42fe0000, 0x43000000, 0x43160000, 0x4affffff,
    0x4b000000, 0x4b000001, 0x4b7fffff, 0x4b800000, 0x4b800001, 0x4e800000, 0x4f000000, 0x5effffff,
    0x5f000000, 0x5f800000, 0x7effffff, 0x7f000000, 0x7f7fffff, 0x7f800000, 0x7f800001, 0x7fc00000,
    0x7fffffff,
};

static unsigned long long tested, wrong;

/* `run.py --modes` also calls the public functions while the processor rounds in another direction
 * or flushes subnormal numbers. See modes.h. */
#ifdef ASIF_MODES
void asif_modes(const char *name, const uint64_t *in);
int asif_modes_report(void);
#define OTHER_MODES() asif_modes(noted, noted_words)
#else
#define OTHER_MODES() (void)0
#endif

/* The PTX input dumper uses ASIF_MODES without the sanitizer or watchdog. */
#if defined(ASIF_MODES) && defined(ASIF_SANITIZE)
void asif_watch(void);
const char *asif_rounding(void);
void asif_watch_input(const char *name, const uint64_t *in, int n);
#define PROGRESS() asif_watch_input(noted, noted_words, noted_count)
#else
#define PROGRESS() (void)0
#endif

/* The input under test. With `run.py --sanitize` the first undefined operation stops the program,
 * and this input is part of the report. */
static const char *noted = "nothing";
static uint64_t noted_words[8];
static int noted_count;

static void note(const char *name, const uint64_t *in, int n) {
    noted = name;
    noted_count = n;
    for (int i = 0; i < n; i++) noted_words[i] = in[i];
    PROGRESS();
}

static inline void note32(const char *name, const uint32_t *in, int n) {
    noted = name;
    noted_count = n;
    for (int i = 0; i < n; i++) noted_words[i] = in[i];
    PROGRESS();
}

#ifdef ASIF_SANITIZE
#include <sanitizer/common_interface_defs.h>
static void show_noted(void) {
    /* LeakSanitizer can invoke this at exit, after report has accounted
     * for all inputs. The last input need not have caused the leak. */
    if (!noted) return;
    printf("stopped at the input %s(", noted);
    for (int i = 0; i < noted_count; i++)
        printf(i ? ", %llx" : "%llx", (unsigned long long)noted_words[i]);
    printf(")");
#ifdef ASIF_MODES
    const char *way = asif_rounding();
    if (*way) printf(", rounding %s", way);
#endif
    printf("\n");
    fflush(stdout);
}
__attribute__((constructor)) static void watch(void) {
    __sanitizer_set_death_callback(show_noted);
#ifdef ASIF_MODES
    asif_watch();
#endif
}
#endif

/* Both note the input before they evaluate the result. The input is the array and its length. */
#define compare64(name, got, want, ...) \
    (note(name, __VA_ARGS__), OTHER_MODES(), (compare64)(name, got, want, __VA_ARGS__))
#define compare32(name, got, want, ...) \
    (note32(name, __VA_ARGS__), OTHER_MODES(), (compare32)(name, got, want, __VA_ARGS__))

static inline void (compare64)(const char *name, uint64_t got, uint64_t want,
                                const uint64_t *in, int n) {
    tested++;
    int nan = (got << 1) > 0xffe0000000000000ull && (want << 1) > 0xffe0000000000000ull;
    if (got == want || nan) return;
    if (wrong++ < 10) {
        printf("%s(", name);
        for (int i = 0; i < n; i++) printf(i ? ", %016llx" : "%016llx", (unsigned long long)in[i]);
        printf(") = %016llx, not %016llx\n", (unsigned long long)got, (unsigned long long)want);
    }
}

static inline void (compare32)(const char *name, uint32_t got, uint32_t want,
                                const uint32_t *in, int n) {
    tested++;
    int nan = (got << 1) > 0xff000000u && (want << 1) > 0xff000000u;
    if (got == want || nan) return;
    if (wrong++ < 10) {
        printf("%s(", name);
        for (int i = 0; i < n; i++) printf(i ? ", %08x" : "%08x", in[i]);
        printf(") = %08x, not %08x\n", got, want);
    }
}

/* Count calls in the randomized guess panel. Some inputs bypass the guess
 * entirely. A slow path on this panel is independent of the final result. */
static inline int check_guesses(const char *name, unsigned long long missed,
                                unsigned long long tried, unsigned long long limit) {
    printf("%s: %llu of %llu guesses missed, limit %llu\n", name, missed, tried, limit);
    return !tried || missed > limit;
}

static int report(const char *name, unsigned long long least) {
    if (tested < least) {
        printf("%s: only %llu inputs\n", name, tested);
        return 1;
    }
    printf("%s: %llu of %llu inputs differ\n", name, wrong, tested);
    if (arrays) {
        printf("%s: %ld arrays of limbs are not free\n", name, arrays);
        fflush(stdout);
        noted = NULL;
    }
#ifdef ASIF_MODES
    if (asif_modes_report()) return 1;
#endif
    return wrong != 0 || arrays != 0;
}

/* The number of random inputs, from the command line. */
static unsigned long long amount(int argc, char **argv, unsigned long long usual) {
    return argc > 1 ? strtoull(argv[1], NULL, 0) : usual;
}

#endif
