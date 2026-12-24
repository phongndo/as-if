/* The kernels of the device test. They are a module of their own that calls the tracked modules of
 * kernels/ptx, so the text of the library is the same in the test and in the repository. */
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#define KERNEL __attribute__((nvptx_kernel)) void

static inline uint64_t thread(void) {
    return (uint64_t)__nvvm_read_ptx_sreg_ctaid_x() * __nvvm_read_ptx_sreg_ntid_x() +
           __nvvm_read_ptx_sreg_tid_x();
}
static inline void add(uint64_t *p, uint64_t v) { __atomic_fetch_add(p, v, __ATOMIC_RELAXED); }

#ifndef MATH32

#define UNARY64(name) double as_if_##name##_cr(double);
#define BINARY64(name) double as_if_##name##_cr(double, double);
#define TERNARY64(name) double as_if_##name##_cr(double, double, double);
#define BINARY32(name) float as_if_##name##_cr(float, float);
#define TERNARY32(name) float as_if_##name##_cr(float, float, float);
#include "ptx64_functions.inc"
#undef UNARY64
#undef BINARY64
#undef TERNARY64
#undef BINARY32
#undef TERNARY32

#define CALL(name) as_if_##name##_cr
#include "ptx64_calls.h"

/* NAME_digest: `each` inputs a thread from the number `first` on. The digest of block b, of 2^bits
 * inputs, goes to sums[b - (first >> bits)], and the number of inputs to sums[blocks].
 * NAME_random: the results themselves, for the inputs from the number `first` on.
 * NAME_list: the results for the words in x, y and z. */
#define KERNELS(name)                                                                       \
    KERNEL name##_digest(uint64_t *sums, uint64_t first, uint32_t each, uint32_t bits,      \
                         uint32_t blocks) {                                                 \
        uint64_t from = first + thread() * each, sum = 0;                                   \
        for (uint32_t k = 0; k < each; k++) {                                               \
            asif_input a = name##_input(from + k);                                          \
            sum += asif_digest(a, name##_words(a));                                         \
        }                                                                                   \
        add(&sums[(from >> bits) - (first >> bits)], sum);                                  \
        add(&sums[blocks], each);                                                           \
    }                                                                                       \
    KERNEL name##_random(uint64_t *out, uint64_t first, uint64_t count) {                   \
        uint64_t i = thread();                                                              \
        if (i < count) out[i] = name##_words(name##_input(first + i));                      \
    }                                                                                       \
    KERNEL name##_list(uint64_t *out, const uint64_t *x, const uint64_t *y,                 \
                       const uint64_t *z, uint64_t count) {                                 \
        uint64_t i = thread();                                                              \
        if (i < count) out[i] = name##_words((asif_input){x[i], y[i], z[i]});               \
    }
#define UNARY64 KERNELS
#define BINARY64 KERNELS
#define TERNARY64 KERNELS
#define BINARY32 KERNELS
#define TERNARY32 KERNELS
#include "ptx64_functions.inc"

#else

static inline uint64_t mix(uint64_t z) {
    z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9ull;
    z = (z ^ z >> 27) * 0x94d049bb133111ebull;
    return z ^ z >> 31;
}

/* NAME_sweep: `each` words a thread from `base` on, with the digest of tests/oracle/neon_sweep.c. If
 * `plant`, the last bit of the result for `word` is wrong. */
#define FUNCTION(name)                                                                      \
    float as_if_##name(float);                                                              \
    KERNEL name##_sweep(uint64_t *sums, uint32_t base, uint32_t each, uint32_t plant,       \
                        uint32_t word) {                                                    \
        uint32_t from = base + (uint32_t)thread() * each;                                   \
        uint64_t sum = 0;                                                                   \
        for (uint32_t k = 0; k < each; k++) {                                               \
            uint32_t u = from + k, w;                                                       \
            float x, r;                                                                     \
            memcpy(&x, &u, 4);                                                              \
            r = as_if_##name(x);                                                            \
            memcpy(&w, &r, 4);                                                              \
            if (plant && u == word) w ^= 1;                                                 \
            if ((w & 0x7fffffffu) >= 0x7fc00000u) w = 0x7fc00000u;                          \
            sum += mix((uint64_t)u << 32 | w);                                              \
        }                                                                                   \
        add(&sums[0], sum);                                                                 \
        add(&sums[1], each);                                                                \
    }
#include "../oracle/functions.inc"

#endif
