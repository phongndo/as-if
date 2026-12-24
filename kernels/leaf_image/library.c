/* Two decisions of the ordered RMSNorm kernels as one object, for the proofs about its machine
 * code.
 *
 * The headers are included as they are, with their portable branch. In a result the high half says
 * whether the function accepts, and the low half has the bits of the number, or 0 without one. The
 * image for arm64 also has kernels/aarch64/bf16.S, from an object file of its own. */
#include <stdint.h>
#include <string.h>

#include "../square_mean.h"
#include "../observed_scale.h"
#include "boundary.h"

static inline uint32_t asif_leaf_bits(float x) {
    uint32_t u;
    memcpy(&u, &x, sizeof u);
    return u;
}

uint64_t as_if_mean_guard_leaf(double t, uint32_t n) {
    float value = 0;
    int accepted = as_if_mean_guard(t, n, &value);
    return (uint64_t)accepted << 32 | (accepted ? asif_leaf_bits(value) : 0);
}

uint64_t as_if_try_scale_leaf(double sum, uint32_t n, double reciprocal, float eps) {
    float value = 0;
    int accepted = as_if_try_scale(sum, n, reciprocal, eps, &value);
    return (uint64_t)accepted << 32 | (accepted ? asif_leaf_bits(value) : 0);
}

#if defined(__aarch64__)
/* 16 bytes behind the last instruction, as x86.ld adds them on x86-64. A decoder that looks at this
 * many bytes then stays inside of the text. Nothing comes here. */
__attribute__((naked, used, visibility("hidden"))) void asif_leaf_end(void) {
    __asm__("brk #0\n brk #0\n brk #0\n brk #0");
}
#endif
