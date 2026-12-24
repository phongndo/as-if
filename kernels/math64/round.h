/* The last step of the binary64 functions: from an approximation with an error bound to the
 * rounded result, or to the one midpoint that an exact method then has to settle.
 *
 * Integers do the rounding, so normal results, subnormal results and overflow take the same path.
 * The code of a number is its encoding without the sign. Codes count the numbers of the format in
 * increasing order. */
#ifndef ASIF_MATH64_ROUND_H
#define ASIF_MATH64_ROUND_H

#include "base.h"

/* The number v * 2^e. */
typedef struct asif_m64_fix {
    unsigned __int128 v;
    int e;
} asif_m64_fix;

/* hi + lo with an error below 2^e, for finite hi >= 2^-900 and |lo| <= 2^-51 * hi. The integer has
 * 113 to 115 bits, for all words hi and lo. If lo is too large, it does not count. */
static inline asif_m64_fix asif_m64_to_fix(double hi, double lo) {
    uint64_t u = asif_m64_d2u(hi);
    uint64_t b = u >> 52;
    uint64_t m = (u & 0xfffffffffffff) | 0x10000000000000;
    double s = lo * asif_m64_u2d((2159 - b) << 52);
    int64_t t = fabs(s) < 0x1p63 ? (int64_t)s : 0;
    unsigned __int128 v = ((unsigned __int128)m << 61) + (unsigned __int128)t;
    return (asif_m64_fix){v, (int)b - 1136};
}

/* Twice the code of the largest number that is at most v * 2^e, plus 1 if v * 2^e reaches the
 * midpoint after it. For 2^64 <= v and v * 2^e < 2^1024. */
static inline uint64_t asif_m64_halves(unsigned __int128 v, int e) {
    int n = 128 - __builtin_clzll((uint64_t)(v >> 64));
    int b = e + n + 1021;
    int s = n - 54;
    if (b < 0) {
        s = s - b;
        b = 0;
    }
    uint64_t h = s > 127 ? 0 : (uint64_t)(v >> s);
    return ((uint64_t)b << 53) + h;
}

/* The code nearest to v * 2^e. A midpoint goes up. */
static inline uint64_t asif_m64_nearest(unsigned __int128 v, int e) {
    return (asif_m64_halves(v, e) + 1) >> 1;
}

/* A code. If it is not `sure`, the result has this code or the next one. */
typedef struct asif_m64_guess {
    uint64_t c;
    uint32_t sure;
} asif_m64_guess;

/* The number m * 2^e, with 2^63 <= m. */
typedef struct asif_m64_point {
    uint64_t m;
    int e;
} asif_m64_point;

/* The midpoint between the numbers with the codes c and c + 1, for a finite c. */
static inline asif_m64_point asif_m64_mid(uint64_t c) {
    int b = (int)(c >> 52);
    uint64_t f = c & 0xfffffffffffff;
    uint64_t m = 2 * (b == 0 ? f : f | 0x10000000000000) + 1;
    int z = __builtin_clzll(m);
    return (asif_m64_point){m << z, (b == 0 ? 1 : b) - 1076 - z};
}

#endif
