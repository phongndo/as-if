/* Unmodified strict-IEEE C activation-gating loops for the actgate study.
 * Compiled twice with identical flags (-O3 -fno-fast-math -ffp-contract=off -fno-math-errno):
 *   stock: opt -passes="default<O3>"
 *   opt  : opt -load-pass-plugin=build/AsIf.so -passes="function(as-if-actgate),default<O3>"
 */
#include <math.h>
#include <stddef.h>
#include <stdint.h>

#ifdef ASIF_VARIANT
#define FN(name) opt_llvm_##name
#else
#define FN(name) stock_llvm_##name
#endif

void FN(sigf_gt08)(const float *restrict x, uint8_t *restrict out, size_t n) {
    for (size_t i = 0; i < n; i++)
        out[i] = (uint8_t)((1.0f / (1.0f + expf(-x[i]))) > 0.8f);
}

void FN(tanhf_gt05)(const float *restrict x, uint8_t *restrict out, size_t n) {
    for (size_t i = 0; i < n; i++)
        out[i] = (uint8_t)(tanhf(x[i]) > 0.5f);
}

void FN(erff_gt05)(const float *restrict x, uint8_t *restrict out, size_t n) {
    for (size_t i = 0; i < n; i++)
        out[i] = (uint8_t)(erff(x[i]) > 0.5f);
}

void FN(sig_gt08)(const double *restrict x, uint8_t *restrict out, size_t n) {
    for (size_t i = 0; i < n; i++)
        out[i] = (uint8_t)((1.0 / (1.0 + exp(-x[i]))) > 0.8);
}

void FN(tanh_gt05)(const double *restrict x, uint8_t *restrict out, size_t n) {
    for (size_t i = 0; i < n; i++)
        out[i] = (uint8_t)(tanh(x[i]) > 0.5);
}

void FN(erf_gt05)(const double *restrict x, uint8_t *restrict out, size_t n) {
    for (size_t i = 0; i < n; i++)
        out[i] = (uint8_t)(erf(x[i]) > 0.5);
}
