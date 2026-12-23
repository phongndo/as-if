// Loop nests whose inner loop is a strict recurrence, compiled with and without the RowNest
// pass. F names each copy. All take three inputs, one output, m rows, n columns, a stride k
// and a scalar z. Outputs may overlap inputs in any way.
#include <math.h>
#include <stddef.h>
#include <stdint.h>

#define ARGS const void *A, const void *B, const void *C, void *Y, long m, long n, long k, double z
#define IN(T) const T *a = A, *b = B, *c = C; (void)a, (void)b, (void)c, (void)k, (void)z
#define OUT(T) T *y = Y; (void)y
#define ROWS for (long i = 0; i < m; i++)
#define COLS for (long j = 0; j < n; j++)

#ifndef CONTROLS

double F(gemv)(ARGS) { IN(float); OUT(float); ROWS { float s = 0; COLS s += a[i * n + j] * b[j]; y[i] = s; } return 0; }
// matmul of llama2.c: the counters are int and nothing is restrict
double F(llama)(ARGS) {
    float *xout = Y;
    const float *x = B, *w = A;
    int N = (int)n, d = (int)m, i;
    (void)C, (void)k, (void)z;
    for (i = 0; i < d; i++) {
        float val = 0.0f;
        for (int j = 0; j < N; j++) val += w[i * N + j] * x[j];
        xout[i] = val;
    }
    return 0;
}
double F(l2)(ARGS) { IN(float); OUT(float); ROWS { float s = 0; COLS { float t = a[i * n + j] - b[j]; s += t * t; } y[i] = s; } return 0; }
double F(l2root)(ARGS) { IN(float); OUT(float); ROWS { float s = 0; COLS { float t = a[i * k + j] - b[j]; s += t * t; } y[i] = __builtin_sqrtf(s); } return 0; }
double F(cosine)(ARGS) { IN(float); OUT(float); ROWS { float s = 0, t = 0, u = 0; COLS { s += a[i * k + j] * b[j]; t += a[i * k + j] * a[i * k + j]; u += b[j] * b[j]; } y[i] = s / __builtin_sqrtf(t * u); } return 0; }
double F(add)(ARGS) { IN(float); OUT(float); ROWS COLS y[i] += a[i * k + j] * b[j]; return 0; }
double F(sub)(ARGS) { IN(double); OUT(double); ROWS { double s = y[i]; COLS s -= a[i * k + j] * b[j]; y[i] = s; } return 0; }
double F(gemvd)(ARGS) { IN(double); OUT(double); ROWS { double s = 0; COLS s += a[i * k + j] * b[j]; y[i] = s; } return 0; }
double F(mixed)(ARGS) { IN(float); OUT(double); ROWS { double s = 0; COLS s += (double)a[i * k + j] * b[j]; y[i] = s; } return 0; }
double F(fir)(ARGS) { IN(float); OUT(float); ROWS { float s = 0; COLS s += a[i + j] * b[j]; y[i] = s; } return 0; }
double F(firdown)(ARGS) { IN(double); OUT(double); ROWS { double s = 0; COLS s += a[i + n - 1 - j] * b[j]; y[i] = s; } return 0; }
double F(col)(ARGS) { IN(float); OUT(float); ROWS { float s = 0; COLS s += a[j * m + i] * b[j]; y[i] = s; } return 0; }
double F(product)(ARGS) { IN(float); OUT(float); for (long h = 0; h < 3; h++) ROWS { float s = 0; COLS s += a[h * n + j] * b[j * m + i]; y[h * m + i] = s; } return 0; }
double F(nearest)(ARGS) { IN(float); OUT(float); float best = INFINITY; long at = -1; ROWS { float s = 0; COLS { float t = a[i * k + j] - b[j]; s += t * t; } if (s < best) { best = s; at = i; } } y[0] = best; return at; }
double F(horner)(ARGS) { IN(double); OUT(double); ROWS { double s = 0; COLS s = s * b[i] + a[j]; y[i] = s; } return 0; }
double F(bias)(ARGS) { IN(float); OUT(float); ROWS { float s = c[i]; COLS s += a[i * k + j] * b[j]; y[i] = s; } return 0; }
double F(scaled)(ARGS) { IN(float); OUT(float); ROWS { float s = 0; COLS s += a[i * k + j] * b[j]; y[i] = s * c[i] + (float)z; } return 0; }
double F(factor)(ARGS) { IN(float); OUT(float); ROWS { float f = c[i], s = (float)z; COLS s += f * (a[i * k + j] - b[j]); y[i] = s; } return 0; }
double F(incx)(ARGS) { IN(double); OUT(double); ROWS { double s = 0; COLS s += a[i * n + j] * b[j * k]; y[i * k] = s; } return 0; }
double F(two)(ARGS) { IN(float); OUT(float); ROWS { float s = 0, t = 0; COLS { s += a[i * k + j] * b[j]; t += c[i * k + j] * b[j]; } y[i] = 2 * s + 3 * t; } return 0; }
double F(ema)(ARGS) { IN(float); OUT(float); ROWS { float s = 0; COLS s = 0.9f * s + 0.1f * a[i * k + j]; y[i] = s; } return 0; }
double F(unsign)(ARGS) { IN(float); OUT(float); unsigned M = (unsigned)m, N = (unsigned)n; for (unsigned i = 0; i < M; i++) { float s = 0; for (unsigned j = 0; j < N; j++) s += a[i * N + j] * b[j]; y[i] = s; } return 0; }
double F(down)(ARGS) { IN(float); OUT(float); for (long i = m - 1; i >= 0; i--) { float s = 0; COLS s += a[i * n + j] * b[j]; y[i] = s; } return 0; }
double F(back)(ARGS) { IN(float); OUT(float); ROWS { float s = 0; for (long j = n - 1; j >= 0; j--) s += a[i * n + j] * b[j]; y[i] = s; } return 0; }
double F(least)(ARGS) { IN(float); OUT(float); ROWS { float s = 0; COLS { float t = __builtin_fabsf(a[i * k + j] - b[j]); s = t < s ? s * 0.5f : s + t; } y[i] = s; } return 0; }
double F(bytes)(ARGS) { const int8_t *a = A; const float *b = B; OUT(float); (void)C, (void)k, (void)z; ROWS { float s = 0; COLS s += (float)a[i * n + j] * b[j]; y[i] = s; } return 0; }
// Values that leave the nest, stores around the inner loop, branches behind it
double F(counted)(ARGS) { IN(float); OUT(float); long h = 0; double t = 0; ROWS { float s = 0; COLS s += a[i * k + j] * b[j]; y[i] = s; if (s > 0) h++; t += s; } return t + (double)h; }
double F(before)(ARGS) { IN(float); OUT(float); ROWS { y[i] = 1; float s = 0; COLS s += a[i * k + j] * b[j]; y[i] += s; } return 0; }
double F(norms)(ARGS) { IN(float); OUT(float); ROWS { float s = 0; COLS s += a[i * k + j] * a[i * k + j]; y[i] = s; } return 0; }
double F(crossed)(ARGS) { IN(float); OUT(float); ROWS { float s = 0; COLS s += a[i * k + j] * b[j * k + i]; y[i] = s; } return 0; }
double F(gap)(ARGS) { IN(float); OUT(float); ROWS { float s = 0; COLS s += a[i * k + 2 * j] * b[j]; y[i] = s; } return 0; }
double F(kept)(ARGS) { IN(float); OUT(float); float s = 0; ROWS { s = 0; COLS s += a[i * k + j] * b[j]; y[i] = s; } return s; }
double F(tiny)(ARGS) { IN(float); OUT(float); (void)n; ROWS { float s = 0; for (long j = 0; j < 9; j++) s += a[i * k + j] * b[j]; y[i] = s; } return 0; }
double F(either)(ARGS) { IN(float); OUT(float); ROWS { float s = 0; COLS s += a[i * k + j] * b[j]; if (c[i] > 0) y[i] = s; } return 0; }
double F(place)(ARGS) { IN(float); OUT(float); ROWS { float s = 0; COLS s += a[i * k + j] * b[j]; y[2 * i] = s; y[2 * i + 1] = -s; } return 0; }
double F(update)(ARGS) { IN(double); double *restrict y = Y; ROWS COLS y[i] += a[i * k + j] * b[j]; return 0; }
double F(erased)(ARGS) { IN(float); OUT(float); ROWS { y[i] = 0; float s = 0; COLS s += a[i * k + j] * b[j] * b[j]; if (s > 1) y[i] = 1 / s; else if (s < -1) y[i] = s; } return 0; }
// A square nest: both counts are the same value in the compiler.
double F(square)(ARGS) { IN(float); OUT(float); (void)m; for (long i = 0; i < n; i++) { float s = 0; COLS s += a[i * n + j] * b[j]; y[i] = s; } return 0; }
// The index leaves its type
double F(wrap)(ARGS) { IN(float); OUT(float); ROWS { float s = 0; for (int j = 0; j < (int)n; j++) s += a[(uint8_t)((int)i * (int)k + j)] * b[j]; y[i] = s; } return 0; }
// If z is not positive the driver passes an unreadable a
double F(guarded)(ARGS) { IN(float); OUT(float); ROWS { float s = c[i]; if (z > 0) COLS s += a[i * k + j] * b[j]; y[i] = s; } return 0; }
// Two nests, and the second reads what the first wrote
double F(chain)(ARGS) { IN(float); OUT(float); ROWS { float s = 0; COLS s += a[i * k + j] * b[j]; y[i] = s; } ROWS { float s = 1; COLS s = s * 0.5f + a[i * k + j] * y[i]; y[m + i] = s; } return 0; }
double F(fnv)(ARGS) { const uint32_t *a = A; uint32_t *y = Y; (void)B, (void)C, (void)z; ROWS { uint32_t s = 2166136261u; COLS s = (s ^ a[i * k + j]) * 16777619u; y[i] = s; } return 0; }
double F(pearson)(ARGS) { const uint8_t *a = A; uint8_t *y = Y; (void)B, (void)C, (void)z; ROWS { uint8_t s = 7; COLS s = (uint8_t)((s ^ a[i * k + j]) + (s << 3)); y[i] = s; } return 0; }
double F(mixhash)(ARGS) { const uint64_t *a = A, *b = B; uint64_t *y = Y; (void)C, (void)z; ROWS { uint64_t s = b[i]; COLS s = (s << 5 | s >> 59) ^ a[i * k + j]; y[i] = s; } return 0; }
double F(clampsum)(ARGS) { const int16_t *a = A; int16_t *y = Y; (void)B, (void)C, (void)z; ROWS { int16_t s = 0; COLS { int t = s + a[i * k + j]; s = (int16_t)(t > 9999 ? 9999 : t); } y[i] = s; } return 0; }

#else // Nests that must keep their code, byte for byte

typedef _Atomic float AF;
float opaque(float);
void see(void);
double volatile_in(ARGS) { const volatile float *a = A; const float *b = B; float *y = Y; (void)C, (void)z; ROWS { float s = 0; COLS s += a[i * k + j] * b[j]; y[i] = s; } return 0; }
double volatile_out(ARGS) { IN(float); volatile float *y = Y; ROWS { float s = 0; COLS s += a[i * k + j] * b[j]; y[i] = s; } return 0; }
double atomic_in(ARGS) { const AF *a = A; const float *b = B; float *y = Y; (void)C, (void)z; ROWS { float s = 0; COLS s += __c11_atomic_load(&a[i * k + j], __ATOMIC_RELAXED) * b[j]; y[i] = s; } return 0; }
double atomic_out(ARGS) { IN(float); AF *y = Y; ROWS { float s = 0; COLS s += a[i * k + j] * b[j]; __c11_atomic_store(&y[i], s, __ATOMIC_RELEASE); } return 0; }
double fence(ARGS) { IN(float); float *restrict y = Y; ROWS { float s = 0; COLS s += a[i * k + j] * b[j]; y[i] = s; __c11_atomic_thread_fence(__ATOMIC_ACQUIRE); } return 0; }
double call_in(ARGS) { IN(float); OUT(float); ROWS { float s = 0; COLS s += opaque(a[i * k + j]) * b[j]; y[i] = s; } return 0; }
double call_out(ARGS) { IN(float); OUT(float); ROWS { float s = 0; COLS s += a[i * k + j] * b[j]; y[i] = s; see(); } return 0; }
double leaves(ARGS) { IN(float); OUT(float); ROWS { float s = 0; COLS s += a[i * k + j] * b[j]; if (s != s) return 1; y[i] = s; } return 0; }
double leaves_row(ARGS) { IN(float); OUT(float); ROWS { float s = 0; COLS { if (b[j] == 0) break; s += a[i * k + j] * b[j]; } y[i] = s; } return 0; }
double triangle(ARGS) { IN(float); OUT(float); (void)n; ROWS { float s = 0; for (long j = 0; j < i; j++) s += a[i * k + j] * b[j]; y[i] = s; } return 0; }
double solve(ARGS) { IN(float); OUT(float); (void)n; ROWS { float s = b[i]; for (long j = 0; j < i; j++) s -= a[i * k + j] * y[j]; y[i] = s; } return 0; }
double pointers(ARGS) { const float *const *a = A; const float *b = B; float *y = Y; (void)C, (void)k, (void)z; ROWS { float s = 0; COLS s += a[i][j] * b[j]; y[i] = s; } return 0; }
double sparse(ARGS) { const float *a = A, *b = B; const int *c = C; float *y = Y; (void)k, (void)z, (void)n; ROWS { float s = 0; for (long j = c[i]; j < c[i + 1]; j++) s += a[j] * b[c[m + j]]; y[i] = s; } return 0; }
double divide(ARGS) { const int *a = A, *b = B; float *y = Y; (void)C, (void)z; ROWS { float s = 0; COLS s += (float)(a[i * k + j] / b[j]); y[i] = s; } return 0; }
double carried(ARGS) { IN(float); OUT(float); float s = 0; ROWS { COLS s += a[i * k + j] * b[j]; y[i] = s; } return s; }
double into(ARGS) { IN(float); float *p = (float *)A; (void)Y; ROWS { float s = 0; COLS s += a[i * k + j] * b[j]; p[(i + 1) * k + (long)b[i]] = s; } return 0; }
double integers(ARGS) { const int *a = A, *b = B; int *y = Y; (void)C, (void)z; ROWS { int s = 0; COLS s += a[i * k + j] * b[j]; y[i] = s; } return 0; }
double saxpy(ARGS) { IN(float); OUT(float); ROWS COLS y[j] += a[i * k + j] * b[i]; return 0; }
double far(ARGS) { const float __attribute__((address_space(257))) *a = (const float __attribute__((address_space(257))) *)(uintptr_t)A; const float *b = B; float *y = Y; (void)C, (void)z; ROWS { float s = 0; COLS s += a[i * k + j] * b[j]; y[i] = s; } return 0; }
__attribute__((minsize)) double small(ARGS) { IN(float); OUT(float); ROWS { float s = 0; COLS s += a[i * k + j] * b[j]; y[i] = s; } return 0; }
#pragma clang fp reassociate(on)
double relaxed(ARGS) { IN(float); OUT(float); ROWS { float s = 0; COLS s += a[i * k + j] * b[j]; y[i] = s; } return 0; }
#pragma clang fp reassociate(off)
// Loops with a pragma belong to LoopVectorize, which may then reorder even a strict sum.
#define TOLD(name, HOW) \
    double name(ARGS) { IN(float); OUT(float); ROWS { float s = 0; _Pragma(HOW) COLS s += a[i * k + j] * b[j]; y[i] = s; } return 0; }
TOLD(off, "clang loop vectorize(disable)")
TOLD(forced, "clang loop vectorize(enable)")
TOLD(width, "clang loop vectorize_width(4) interleave_count(2)")
TOLD(simd, "omp simd reduction(+ : s)")
double outer_off(ARGS) {
    IN(float);
    OUT(float);
#pragma clang loop vectorize(disable)
    ROWS { float s = 0; COLS s += a[i * k + j] * b[j]; y[i] = s; }
    return 0;
}

#endif
