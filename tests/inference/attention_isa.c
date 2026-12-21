/* Compile only. These paths declare AVX-512F as their prerequisite.
 * Force code generation even on a machine that cannot execute them. */
#if !defined(__AVX512F__) || defined(__AVX512DQ__) || defined(__AVX512VNNI__)
#error "run this test on the AVX-512F target without DQ or VNNI"
#endif

#ifdef TEST_SOFTMAX
#include "../../kernels/x86_64/llm_softmax.h"
void weights(const float *x, float *out, size_t n) {
    asif_softmax_online_pow2_avx512(x, out, n);
}
void attention(const float *x, const float *v, float *out, size_t n, size_t d) {
    asif_attn_online_pow2_avx512(x, v, out, n, d);
}
#else
#include "../../kernels/x86_64/llm_transformer.h"
float tree(const float *x, const float *y) {
    return asif_dot_tree64(x, y);
}
void blocks(const float *x, AsIfQ8Block *out, size_t n) {
    asif_e8m0_quantize_q8(x, out, n);
}
#endif
