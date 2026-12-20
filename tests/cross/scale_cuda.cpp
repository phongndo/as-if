// Exercise standalone CUDA sources on the host without an SDK or driver.
#include "scale_vectors.h"
#include <climits>
#define ASIF_HOST_ONLY 1
#define main asif_embedded_main
#if defined(ASIF_SCIENCE)
#include "../../kernels/cuda/asif_math_sci_cuda.cu"
#define SCALE sla_scale_pow2_down
#elif defined(ASIF_SMOL)
#include "../../kernels/cuda/asif_smol_cuda.cu"
#define SCALE asif_scale_pow2_down
#else
#include "../../kernels/cuda/asif_cuda_math.h"
#define SCALE asif_scale_pow2_down
#endif
#undef main

static unsigned wrong, checked;
static void compare(uint32_t w, int s, uint32_t want, float got) {
    ++checked;
    uint32_t u = asif_f2u(got);
    if (want != u && wrong++ < 5)
        printf("input=%08x exponent=%d want=%08x got=%08x\n", w, s, want, u);
}

int main() {
    if (scaled_word(1, 1) != 2 || scaled_word(5, -1) != 2) return 2;
    for (unsigned i = 0; i < vector_count; ++i) {
        uint32_t w = vector_word(i);
        float x = asif_u2f(w);
        int s = i % scale_shifts;
        compare(w, -s, expected_word(i, w), SCALE(x, s));
#if defined(__NVPTX__)
        compare(w, s, scaled_word(w, s), asif_ldexp(x, s));
        compare(w, -s, expected_word(i, w), asif_ldexp(x, -s));
#endif
        if (s == 0) {
            compare(w, INT_MAX, w, SCALE(x, INT_MIN));
            compare(w, -INT_MAX, scaled_word(w, -INT_MAX), SCALE(x, INT_MAX));
#if defined(__NVPTX__)
#ifdef ASIF_EXTREME_EXPONENT
            compare(w, INT_MIN, scaled_word(w, INT_MIN), asif_ldexp(x, INT_MIN));
            compare(w, INT_MAX, scaled_word(w, INT_MAX), asif_ldexp(x, INT_MAX));
#endif
#endif
        }
    }
    printf("host checked=%u wrong=%u\n", checked, wrong);
    return wrong != 0;
}
