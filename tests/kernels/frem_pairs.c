// Compare the pass with libm on pairs that reach each path, bit for bit. NaN
// results count too, because programs print their sign. REAL is float or double.
// With ERRNO each loop must also leave errno as the calls would.
#include <errno.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

// PLAIN and PLAIN2 bound the quotients of one and two steps without FMA.
#ifdef SINGLE
#define REAL float
#define WORD uint32_t
#define LIBM fmodf
enum { P = 24, BIAS_BITS = 8, PLAIN = 29, PLAIN2 = 57 };
#else
#define REAL double
#define WORD uint64_t
#define LIBM fmod
enum { P = 53, BIAS_BITS = 11, PLAIN = 26, PLAIN2 = 51 };
#endif
#define ARGS REAL *restrict, const REAL *restrict, const REAL *restrict, size_t
void take_two(ARGS);
void take_some(ARGS);

enum { N = 4096 };
static const WORD one = 1, sign = one << (P + BIAS_BITS - 1), man = (one << (P - 1)) - 1;
static const WORD inf = ((one << BIAS_BITS) - 1) << (P - 1);

static uint64_t state = 0x9e3779b97f4a7c15u;
static uint64_t next(void) {
    state ^= state << 13;
    state ^= state >> 7;
    return state ^= state << 17;
}
static REAL real(WORD u) { REAL x; memcpy(&x, &u, sizeof x); return x; }
static WORD word(REAL x) { WORD u; memcpy(&u, &x, sizeof u); return u; }

static WORD special(uint64_t r) {
    const WORD big = word((REAL)(one << (P - 1)));
    const WORD list[] = {0, 1, 2, man, man + 1, man + 2, word(1), word(1) - 1, word(1) + 1,
                         word(3), word((REAL)0.1), inf - 1, inf - 2, inf, inf + 1,
                         inf | one << (P - 2), big, big - 1, big + 1};
    return list[r / 2 % (sizeof list / sizeof *list)] | (r & 1 ? sign : 0);
}

static void draw(int mode, int i, REAL *x, REAL *d) {
    uint64_t p = next(), q = next();
    *x = real((WORD)p);
    *d = real((WORD)q);
    switch (mode) {
    case 0:  // Any words.
        break;
    case 1:  // An exact or nearly exact multiple of d.
        *x = *d * (REAL)(int64_t)(next() >> (65 - P));
        if (p & 1) *x = real(word(*x) + (WORD)(p >> 1) % 5 - 2);
        break;
    case 2: {  // Quotients on both sides of a step's limit, or of two steps'.
        const int limits[] = {PLAIN, PLAIN2, P + 1, 2 * P + 1};
        WORD e = 1 + (WORD)(next() % (uint64_t)(((one << BIAS_BITS) - 2)));
        WORD top = (one << BIAS_BITS) - 2, f = e + (WORD)limits[q >> 62] - 2 + (WORD)(next() % 5);
        *d = real(((WORD)q & (man | sign)) | e << (P - 1));
        *x = real(((WORD)p & (man | sign)) | (f < top ? f : top) << (P - 1));
        break;
    }
    case 3:  // Subnormal divisors.
        *d = real((WORD)q & (man >> next() % P));
        *x = real((WORD)p & (sign | man | (WORD)7 << (P - 1)));
        break;
    case 4:  // Small integers.
        *d = (REAL)(1 + (int64_t)(q % 1000));
        *x = (REAL)((int64_t)(p % 2000001) - 1000000);
        break;
    case 5: {  // Products near the largest word.
        REAL top = real(inf - 1 - (WORD)(p % 5000)), c = top / (REAL)(1 + q % 5000);
        *d = real(word(c) + (WORD)(next() % 5) - 2);
        if (p >> 63) *d = real(word(*d) & ~(((WORD)1 << P / 2) - 1));
        *x = p >> 62 & 1 ? -top : top;
        break;
    }
    default:  // Special values, with random partners.
        *x = i % 3 ? real(special(p)) : *x;
        *d = i % 5 ? real(special(q)) : *d;
    }
}

int main(void) {
    static REAL x[N], d[N], y[N], z[N];
    long pairs = 0, slow = 0, nans = 0, wrong = 0, set = 0, clear = 0;
    for (int round = 0; round < 1400; ++round) {
        for (int i = 0; i < N; ++i) draw(round % 7, i, x + i, d + i);
        // Whole vectors with a tail, then loops of 1 to 40 elements.
        int step = round % 14 < 7 ? N - round % 61 : 1 + round % 40;
        for (int i = 0; i + step <= N; i += step) {
            int two = 0, some = 0;
            for (int j = i; j < i + step; ++j) {
                errno = 0;
                (void)LIBM(x[j], d[j]);
                two |= errno;
                if (d[j] != 0) some |= errno;
            }
            errno = 0;
            take_two(y + i, x + i, d + i, (size_t)step);
            int got = errno;
            errno = 0;
            take_some(z + i, x + i, d + i, (size_t)step);
#ifdef ERRNO
            int masked = errno;
            if ((got != two || masked != some) && wrong++ == 0)
                printf("fmod errno %d bits: got %d/%d expected %d/%d at round %d i=%d n=%d\n",
                       P, got, masked, two, some, round, i, step);
#endif
            set += two != 0;
            clear += some == 0;
            (void)got;
        }
        for (int i = 0; i < N / step * step; ++i) {
            REAL want = LIBM(x[i], d[i]), some = d[i] == 0 ? x[i] : want;
            ++pairs;
            slow += !(fabs((double)x[i] / (double)d[i]) < (double)(one << (P - 1)));
            nans += want != want;
            // libm may return either of two NaN operands.
            if (x[i] != x[i] && d[i] != d[i] ? y[i] == y[i] || z[i] == z[i]
                                             : word(y[i]) != word(want) || word(z[i]) != word(some))
                if (wrong++ < 4)
                    printf("fmod(%a, %a) = %a, got %a and %a\n", (double)x[i], (double)d[i],
                           (double)want, (double)y[i], (double)z[i]);
        }
    }
    printf("%d bits: pairs %ld slow or no quotient %ld nan %ld wrong %ld\n", P, pairs, slow, nans, wrong);
    return wrong != 0 || slow == 0 || nans == 0 || set == 0 || clear == 0;
}
