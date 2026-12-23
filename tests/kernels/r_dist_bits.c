/* Every output bit of the patched R_distance against R's own, for all six methods, and the number of
 * warnings. Built by r_dist_bits.py. R's distance.c is included here, the patched file is linked in
 * under the name new_distance. usage: test CASES */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include "distance.c" /* R 4.6.2, src/library/stats/src, GPL: test only */
void new_distance(double *, int *, int *, double *, int *, int *, double *);
double R_NaReal, R_NaN; int R_num_math_threads = 1, R_max_num_math_threads = 1; static long warned;
void Rf_error(const char *f, ...) { puts(f); exit(9); }
void Rf_warning(const char *f, ...) { warned++; }
double R_pow(double x, double y) { return pow(x, y); }
int R_finite(double x) { return isfinite(x); }
static char *held[64]; static int nheld;
char *R_alloc(size_t n, int s) { if (nheld == 64) abort(); return held[nheld++] = malloc(n * s + !(n * s)); }
void *vmaxget(void) { return (void *)(intptr_t)nheld; }
void vmaxset(const void *v) { while (nheld > (int)(intptr_t)v) free(held[--nheld]); }
static void rig_init(void) { union { uint64_t u; double d; } v = { 0x7ff00000000007a2ull }; R_NaReal = v.d; R_NaN = NAN; }
static uint64_t z = 88172645463325252ull;
static uint64_t rnd(void) { z ^= z << 13; z ^= z >> 7; z ^= z << 17; return z * 0x2545F4914F6CDD1Dull; }
static double u01(void) { return (rnd() >> 11) * 0x1p-53; }
static double word(uint64_t b) { double d; memcpy(&d, &b, 8); return d; }
enum { KINDS = 16 };
static double val(int k)
{
    double g = (u01() + u01() + u01() + u01() - 2) * 1.7;
    switch (k) {
    case 0: return g;
    case 1: return (double)(int)(g * 4);
    case 2: return word(rnd() & ~(1ull << 62));                            /* tiny, subnormal, up to 2 */
    case 3: { double v = word(rnd()); return isfinite(v) ? v : 1; }        /* any finite word: squares overflow and underflow */
    case 4: return rnd() % 8 ? g : R_NaReal;
    case 5: { int r = rnd() % 12; return r == 0 ? INFINITY : r == 1 ? -INFINITY : r == 2 ? NAN : r == 3 ? R_NaReal : g; }
    case 6: return rnd() % 3 ? R_NaReal : g;                               /* mostly missing: counts of 0 */
    case 7: return rnd() % 4 ? 0.0 : -0.0;
    case 8: return rnd() % 200 ? g : word(rnd() | 0x7ff0000000000001ull);  /* NaN of any payload, signaling too, rare */
    case 9: return rnd() % 200 ? g * 1e300 : INFINITY;
    case 10: return rnd() % 2 ? 1 : 0;
    case 11: return word(rnd() & 0x800fffffffffffffull);                   /* subnormal */
    case 12: return rnd() % 300 ? (double)(rnd() % 2) : R_NaReal;
    case 13: return rnd() % 2 ? word(0x0010000000000000ull + rnd() % 3 - 1) * (rnd() % 2 ? 1 : -1) : 0; /* around DBL_MIN: the Canberra test */
    case 14: { int r = rnd() % 5; return r == 0 ? DBL_MAX : r == 1 ? -DBL_MAX : r == 2 ? 0.75 * DBL_MAX : r == 3 ? INFINITY : g; } /* sums and differences overflow */
    default: return g * exp2((int)(rnd() % 120) - 60);
    }
}
int main(int c, char **v)
{
    long cases = c > 1 ? atol(v[1]) : 20000, pairs = 0, bad = 0, first = 1, na = 0, warn = 0, by[7] = { 0 }; rig_init();
    for (long t = 0; t < cases; t++) {
        int big = t % 50 == 0, nr = big ? 65 + rnd() % 200 : rnd() % 101, nc = big ? rnd() % 300 : rnd() % 40, kind = rnd() % KINDS;
        size_t N = nr > 1 ? (size_t)nr * (nr - 1) / 2 : 0, cells = (size_t)nr * nc;
        double *x = malloc((cells + 1) * 8), *want = malloc((N + 1) * 8), *got = malloc((N + 1) * 8), p = rnd() % 3 ? 3 : 0.5; int diag = 0;
        for (size_t i = 0; i < cells; i++) x[i] = val(kind);
        if ((kind == 4 || kind == 5) && rnd() % 2) /* missing values in a few rows only: clean and dirty tiles meet */
            for (size_t i = 0; i < cells; i++) if (i % nr % 37) x[i] = val(0);
        for (int m = 1; m <= 6; m++) {
            memset(want, 0x55, (N + 1) * 8); memset(got, 0x55, (N + 1) * 8);
            warned = 0; R_distance(x, &nr, &nc, want, &diag, &m, &p); long w = warned;
            warned = 0; new_distance(x, &nr, &nc, got, &diag, &m, &p); vmaxset(NULL);
            for (size_t i = 0; i < N; i++) { uint64_t b; memcpy(&b, want + i, 8); na += b == 0x7ff00000000007a2ull; }
            pairs += N; warn += w > 0;
            if (w != warned || memcmp(got, want, (N + 1) * 8)) {
                size_t i = 0; while (i <= N && !memcmp(got + i, want + i, 8)) i++;
                if (first && i <= N) { first = 0; printf("first: method %d kind %d nr %d nc %d at %zu: %a want %a\n", m, kind, nr, nc, i, got[i], want[i]); }
                bad++; by[m]++;
            }
        }
        free(x); free(want); free(got);
    }
    printf("cases %ld pairs compared %ld wrong calls %ld (by method %ld %ld %ld %ld %ld %ld) | NA results %ld, calls with a warning %ld\n",
           cases, pairs, bad, by[1], by[2], by[3], by[4], by[5], by[6], na, warn);
    return bad != 0;
}
