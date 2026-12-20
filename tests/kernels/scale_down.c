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

static unsigned wrong;
static void check(uint32_t bits, int s) {
    float x;
    memcpy(&x, &bits, sizeof(x));
    uint32_t want = asif_sm_f2u(scalbnf(x, -s));
    uint32_t llm = asif_sm_f2u(asif_scale_pow2_down(x, s));
    uint32_t sci = asif_sm_f2u(asif_sla_scale_pow2_down(x, s));
    if ((llm != want || sci != want) && wrong++ < 10)
        printf("%08" PRIx32 " s=%d want=%08" PRIx32 " llm=%08" PRIx32
               " sci=%08" PRIx32 "\n", bits, s, want, llm, sci);
}

int main(void) {
    check(0x7f7fffff, 254);
    check(0xff7fffff, 277);
    check(0x3e800005, 127);
    check(0x0000000b, 1);
    return wrong != 0;
}
