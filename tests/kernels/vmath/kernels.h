// The vector kernels of one instruction set behind one interface: Lanes values.
#ifndef AS_IF_VMATH_KERNELS_H
#define AS_IF_VMATH_KERNELS_H
#ifdef __AVX512F__
#include "../../../kernels/x86_64/vmath_avx512.h"
#define ISA "avx512"
enum { Lanes = 16 };
#define KERNEL(name)                                                           \
  static __attribute__((noinline)) void name##_run(const float *x, float *y) { \
    _mm512_storeu_ps(y, as_if_##name##_rn16(_mm512_loadu_ps(x)));              \
  }
KERNEL(tanhf)
KERNEL(softplusf)
KERNEL(cbrtf)
KERNEL(erff)
KERNEL(geluf)
#else
#include "../../../kernels/x86_64/vmath_avx2.h"
#define ISA "avx2"
enum { Lanes = 8 };
#define KERNEL(name)                                                           \
  static __attribute__((noinline)) void name##_run(const float *x, float *y) { \
    _mm256_storeu_ps(y, as_if_##name##_rn8(_mm256_loadu_ps(x)));               \
  }
KERNEL(tanhf)
KERNEL(softplusf)
KERNEL(cbrtf)
KERNEL(erff)
KERNEL(geluf)
#endif
#undef KERNEL
#endif
