// Exercise the plain-Clang NVPTX probe's source path on a host.
// The nvcc device path and CPU fallback instead call the system ldexpf.
#include <math.h>
#include <stdio.h>
#include <string.h>
#define __NVPTX__ 1
#include "../../kernels/cuda/asif_cuda_math.h"

int main(void) {
    const uint32_t inputs[] = {0x3f800000, 1, 0x7fffff};
    const int shifts[] = {-127, 1, -1};
    unsigned wrong = 0;
    for (unsigned i = 0; i < sizeof(inputs)/sizeof(*inputs); ++i) {
        float x = asif_u2f(inputs[i]);
        int s = shifts[i];
        uint32_t got = asif_f2u(asif_ldexp(x, s));
        uint32_t want = asif_f2u(scalbnf(x, s));
        if (got == want) continue;
        ++wrong;
        printf("%08x n=%d want=%08x got=%08x\n", inputs[i], s, want, got);
    }
    return wrong != 0;
}
