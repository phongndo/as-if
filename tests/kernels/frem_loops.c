// Loops with fmod, built with and without the pass.
#include <errno.h>
#include <math.h>
#include <stddef.h>
#ifndef REAL
#define REAL double
#endif
#define FMOD(x, y) _Generic((x), float: fmodf, double: fmod)(x, y)
#ifndef F
#define F(x) x
#endif
#define ARGS REAL *restrict y, const REAL *restrict x, const REAL *restrict d, size_t n
#define EACH for (size_t i = 0; i < n; ++i)

// The pass must take these.
void F(take_two)(ARGS) { EACH y[i] = FMOD(x[i], d[i]); }
void F(take_one)(ARGS) { EACH y[i] = FMOD(x[i], d[0]); }
void F(take_wrap)(ARGS) { EACH y[i] = FMOD(x[i] + d[0], (REAL)360) - d[0]; }
void F(take_some)(ARGS) { EACH y[i] = d[i] == 0 ? x[i] : FMOD(x[i], d[i]); }

// And leave these alone. The first two need each result before the next
// division, where fmod can return early.
void F(keep_chain)(ARGS) {
    REAL s = 0;
    EACH { s = FMOD(s + x[i], d[i]); y[i] = s; }
}
void F(keep_power)(ARGS) {
    REAL s = 1;
    EACH s = FMOD(s * x[0], d[0]);
    y[0] = s;
}
REAL F(keep_scalar)(REAL a, REAL b) { return FMOD(a, b); }
__attribute__((minsize)) void F(keep_small)(ARGS) { EACH y[i] = FMOD(x[i], d[i]); }
void F(keep_strict)(ARGS) {
#pragma STDC FENV_ACCESS ON
    EACH y[i] = FMOD(x[i], d[i]);
}

// These may see errno during the loop, so they stay when fmod sets it.
void F(errno_alias)(REAL *y, const REAL *x, const int *k, size_t n) {
    EACH y[i] = FMOD(x[i], (REAL)k[i]);
}
int F(errno_read)(ARGS) {
    int seen = 0;
    EACH { y[i] = FMOD(x[i], d[i]); seen += errno == EDOM; }
    return seen;
}
