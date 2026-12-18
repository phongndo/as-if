#ifndef AS_IF_FIXED_H
#define AS_IF_FIXED_H
#include <immintrin.h>
#include <stddef.h>

/* k equals the suffix of the called function, in BF16 elements.
 * A and B contain m and n consecutive rows of length k. For i<m*n,
 * ZMM0[i] contains the dot of A[i%m] and B[i/m]. Clear DAZ and FTZ. */
typedef __m512 fixed_fn(const void *, const void *, size_t);
#define FIXED(name,m,n,k) \
    extern fixed_fn name __attribute__((target("avx512f,avx512dq,avx512bf16"))); \
    extern const unsigned char name##_end[];
#include "fixed.inc"
#undef FIXED
#endif
