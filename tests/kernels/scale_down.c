// Reference is C scalbnf for finite words under RNE, gradual underflow.
// Compare even the sign bit of an underflowed zero. Keep this fixture
// buildable against the original headers (which used duplicate names).
#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "../../kernels/x86_64/llm_softmax.h"
#include "../../kernels/x86_64/sci_linalg.h"

static uint64_t checked, wrong;
static void check(uint32_t bits, int s) {
    checked++;
    float x;
    memcpy(&x, &bits, sizeof(x));
    uint32_t want = asif_sm_f2u(scalbnf(x, -s));
    uint32_t llm = asif_sm_f2u(asif_scale_pow2_down(x, s));
    uint32_t sci = asif_sm_f2u(asif_sla_scale_pow2_down(x, s));
    if ((llm != want || sci != want) && wrong++ < 10)
        printf("%08" PRIx32 " s=%d want=%08" PRIx32 " llm=%08" PRIx32
               " sci=%08" PRIx32 "\n", bits, s, want, llm, sci);
}

int main(int argc, char **argv) {
    check(0x7f7fffff, 254);
    check(0xff7fffff, 277);
    check(0x3e800005, 127);
    check(0x0000000b, 1);
    // Every finite exponent, both signs, and all nontrivial shift sizes.
    const uint32_t frac[] = {0, 1, 2, 3, 0x3fffff, 0x400000, 0x7ffffe, 0x7fffff};
    for (unsigned i = 0; i < 512; ++i) {
        if (i % 256 == 255) continue;
        for (unsigned j = 0; j < sizeof(frac) / sizeof(*frac); ++j) {
            uint32_t bits = (i << 23) | frac[j];
            for (int s = 0; s <= 278; ++s) check(bits, s);
            check(bits, INT32_MAX);
        }
    }
    if (argc == 2 && !strcmp(argv[1], "--classes")) {
        // In the underflow path, the result magnitude depends only on
        // the full significand m and the number k of discarded bits.
        for (int k = 1; k <= 25; ++k)
            for (uint32_t m = 0; m < (1u << 24); ++m) {
                if (m < (1u << 23)) check(m, k);
                else check((253u << 23) + m, 253 + k);
            }
    } else if (argc != 1) {
        return 2;
    }
    printf("checked=%" PRIu64 " wrong=%" PRIu64 "\n", checked, wrong);
    return wrong != 0;
}
