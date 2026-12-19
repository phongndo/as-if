/* Unmodified strict-IEEE C threshold loops for the explog study.
 * Compiled twice with identical flags (-O3 -fno-fast-math -ffp-contract=off -fno-math-errno):
 *   stock: opt -passes="default<O3>"
 *   opt  : opt -load-pass-plugin=build/AsIf.so -passes="function(as-if-explog),default<O3>"
 */
#include <math.h>
#include <stddef.h>
#include <stdint.h>

#ifdef ASIF_VARIANT
#define FN(name) opt_llvm_##name
#else
#define FN(name) stock_llvm_##name
#endif

void FN(expf_gt05)(const float *restrict x, uint8_t *restrict out, size_t n) {
    for (size_t i = 0; i < n; i++)
        out[i] = (uint8_t)(expf(x[i]) > 0.5f);
}

void FN(logf_gtneg1)(const float *restrict x, uint8_t *restrict out, size_t n) {
    for (size_t i = 0; i < n; i++)
        out[i] = (uint8_t)(logf(x[i]) > -1.0f);
}

void FN(exp_gt05)(const double *restrict x, uint8_t *restrict out, size_t n) {
    for (size_t i = 0; i < n; i++)
        out[i] = (uint8_t)(exp(x[i]) > 0.5);
}

void FN(log_gtneg1)(const double *restrict x, uint8_t *restrict out, size_t n) {
    for (size_t i = 0; i < n; i++)
        out[i] = (uint8_t)(log(x[i]) > -1.0);
}
