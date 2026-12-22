// Loops over binary32 arrays with the vector kernels of
// kernels/x86_64/vmath_*.h and with the vector functions of SLEEF and glibc's
// libmvec. See vmath-plan.md. Compiled once for each instruction set. Every
// vector arm has the same loop: whole vectors, then one masked vector.
#include "clock.h"
#include <math.h>
#include <sleef.h>
#include <string.h>

#ifdef __AVX512F__
#include "../kernels/x86_64/math_core_avx512.h"
#include "../kernels/x86_64/vmath_avx512.h"
typedef __m512 Vector;
enum { Lanes = 16 };
#define MEASURE vmath_measure_avx512
#define SET(v) _mm512_set1_ps(v)
#define OP(name, a, b) _mm512_##name##_ps(a, b)
#define KERNEL(f) as_if_##f##_rn16
#define SLEEF(f, u) Sleef_##f##16_##u##avx512f
#define LIBMVEC(f) _ZGVeN16v_##f
#define LOOP(name, value)                                                      \
  static __attribute__((noinline)) void name(float *y, const float *x,         \
                                             size_t n) {                       \
    size_t i = 0;                                                              \
    for (; i + Lanes <= n; i += Lanes) {                                       \
      Vector v = _mm512_loadu_ps(x + i);                                       \
      _mm512_storeu_ps(y + i, value);                                          \
    }                                                                          \
    if (i < n) {                                                               \
      __mmask16 m = (__mmask16)((1u << (n - i)) - 1);                          \
      Vector v = _mm512_maskz_loadu_ps(m, x + i);                              \
      _mm512_mask_storeu_ps(y + i, m, value);                                  \
    }                                                                          \
  }
#else
#include "../kernels/x86_64/vmath_avx2.h"
typedef __m256 Vector;
enum { Lanes = 8 };
#define MEASURE vmath_measure_avx2
#define SET(v) _mm256_set1_ps(v)
#define OP(name, a, b) _mm256_##name##_ps(a, b)
#define KERNEL(f) as_if_##f##_rn8
#define SLEEF(f, u) Sleef_##f##8_##u##avx2
#define LIBMVEC(f) _ZGVdN8v_##f
static const int32_t masks[16] = {-1, -1, -1, -1, -1, -1, -1, -1};
#define LOOP(name, value)                                                      \
  static __attribute__((noinline)) void name(float *y, const float *x,         \
                                             size_t n) {                       \
    size_t i = 0;                                                              \
    for (; i + Lanes <= n; i += Lanes) {                                       \
      Vector v = _mm256_loadu_ps(x + i);                                       \
      _mm256_storeu_ps(y + i, value);                                          \
    }                                                                          \
    if (i < n) {                                                               \
      __m256i m =                                                              \
          _mm256_loadu_si256((const __m256i *)(masks + Lanes - (n - i)));      \
      Vector v = _mm256_maskload_ps(x + i, m);                                 \
      _mm256_maskstore_ps(y + i, m, value);                                    \
    }                                                                          \
  }
#endif

Vector LIBMVEC(tanhf)(Vector), LIBMVEC(expf)(Vector), LIBMVEC(log1pf)(Vector),
    LIBMVEC(cbrtf)(Vector), LIBMVEC(erff)(Vector);

LOOP(tanhf_kernel, KERNEL(tanhf)(v))
LOOP(softplusf_kernel, KERNEL(softplusf)(v))
LOOP(erff_kernel, KERNEL(erff)(v))
LOOP(geluf_kernel, KERNEL(geluf)(v))
LOOP(cbrtf_kernel, KERNEL(cbrtf)(v))

// This repository's older vector core: correct too, binary32 only, and
// difficult lanes call the scalar code.
#ifdef __AVX512F__
LOOP(tanhf_core, as_if_tanhf_avx512(v))
LOOP(softplusf_core, as_if_softplusf_avx512(v))
LOOP(cbrtf_core, as_if_cbrtf_avx512(v))
LOOP(erff_core, as_if_erff_avx512(v))
LOOP(geluf_core, as_if_geluf_avx512(v))
#endif

LOOP(tanhf_sleef_u10, SLEEF(tanhf, u10)(v))
LOOP(tanhf_sleef_u35, SLEEF(tanhf, u35)(v))
LOOP(tanhf_libmvec, LIBMVEC(tanhf)(v))
LOOP(cbrtf_sleef_u10, SLEEF(cbrtf, u10)(v))
LOOP(cbrtf_sleef_u35, SLEEF(cbrtf, u35)(v))
LOOP(cbrtf_libmvec, LIBMVEC(cbrtf)(v))
LOOP(erff_sleef_u10, SLEEF(erff, u10)(v))
LOOP(erff_libmvec, LIBMVEC(erff)(v))

// Neither library has softplus or gelu. These are the usual binary32 formulas.
#define SOFTPLUS(exp, log1p)                                                   \
  OP(add, OP(max, v, SET(0)),                                                  \
     log1p(exp(OP(sub, OP(min, v, SET(0)), OP(max, v, SET(0))))))
#define GELU_ERF(erf)                                                          \
  OP(mul, OP(mul, SET(0.5f), v),                                               \
     OP(add, SET(1), erf(OP(mul, v, SET(0x1.6a09e6p-1f)))))
#define GELU_ERFC(erfc)                                                        \
  OP(mul, OP(mul, SET(0.5f), v), erfc(OP(mul, v, SET(-0x1.6a09e6p-1f))))
LOOP(softplusf_sleef_u10, SOFTPLUS(SLEEF(expf, u10), SLEEF(log1pf, u10)))
LOOP(softplusf_libmvec, SOFTPLUS(LIBMVEC(expf), LIBMVEC(log1pf)))
LOOP(geluf_sleef_u10, GELU_ERF(SLEEF(erff, u10)))
LOOP(geluf_sleef_erfc, GELU_ERFC(SLEEF(erfcf, u15)))
LOOP(geluf_libmvec, GELU_ERF(LIBMVEC(erff)))

// One call to glibc's scalar function for each value.
#define SCALAR(name, value)                                                    \
  static __attribute__((noinline)) void name##_scalar(                         \
      float *restrict y, const float *restrict x, size_t n) {                  \
    _Pragma("clang loop vectorize(disable)") for (size_t i = 0; i < n; i++) {  \
      float v = x[i];                                                          \
      y[i] = value;                                                            \
    }                                                                          \
  }
SCALAR(tanhf, tanhf(v))
SCALAR(softplusf, (v > 0 ? v : 0) + log1pf(expf(-fabsf(v))))
SCALAR(cbrtf, cbrtf(v))
SCALAR(erff, erff(v))
SCALAR(geluf, 0.5f * v * erfcf(v * -0x1.6a09e6p-1f))

static const struct {
  const char *function, *arm;
  void (*run)(float *, const float *, size_t);
} loops[] = {
#define ROW(function, arm) {#function, #arm, function##_##arm}
#ifdef __AVX512F__
    ROW(tanhf, core),          ROW(softplusf, core),    ROW(cbrtf, core),
    ROW(erff, core),           ROW(geluf, core),
#endif
    ROW(tanhf, kernel),        ROW(tanhf, sleef_u10),   ROW(tanhf, sleef_u35),
    ROW(tanhf, libmvec),       ROW(tanhf, scalar),      ROW(softplusf, kernel),
    ROW(softplusf, sleef_u10), ROW(softplusf, libmvec), ROW(softplusf, scalar),
    ROW(cbrtf, kernel),        ROW(cbrtf, sleef_u10),   ROW(cbrtf, sleef_u35),
    ROW(cbrtf, libmvec),       ROW(cbrtf, scalar),      ROW(erff, kernel),
    ROW(erff, sleef_u10),      ROW(erff, libmvec),      ROW(erff, scalar),
    ROW(geluf, kernel),        ROW(geluf, sleef_u10),   ROW(geluf, sleef_erfc),
    ROW(geluf, libmvec),       ROW(geluf, scalar)};

// Time in ns of reps passes over rows arrays of n values. 0 for an unknown arm.
uint64_t MEASURE(const char *function, const char *arm, float *y,
                 const float *x, size_t n, size_t rows, size_t reps) {
  void (*run)(float *, const float *, size_t) = 0;
  for (size_t i = 0; i < sizeof loops / sizeof *loops; i++)
    if (!strcmp(function, loops[i].function) && !strcmp(arm, loops[i].arm))
      run = loops[i].run;
  if (!run)
    return 0;
  uint64_t begin = ns();
  for (size_t r = 0; r < reps; r++)
    for (size_t k = 0; k < rows; k++)
      run(y + k * n, x + k * n, n);
  return ns() - begin;
}
