#ifndef AS_IF_DOT_H
#define AS_IF_DOT_H
#include <immintrin.h>
#include <stddef.h>

/* k > 0 and k % 64 == 0. Read 4*k and 2*k consecutive BF16s.
 * result[column*4+row] uses a[row], b[column]. DAZ and FTZ off. */
extern __m256 as_if_bf16_4x2(const void *a, const void *b, size_t k)
    __attribute__((target("avx512f,avx512dq,avx512bf16")));
extern const unsigned char as_if_bf16_4x2_end[];
extern __m256 as_if_bf16_4x2_narrow(const void *a, const void *b, size_t k)
    __attribute__((target("avx512f,avx512dq,avx512bf16")));
extern const unsigned char as_if_bf16_4x2_narrow_end[];
#endif
