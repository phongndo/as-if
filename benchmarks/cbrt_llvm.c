/* Plain portable C loops compiled identically as stock vs through `as-if-cbrt`
 * (zero manual SIMD intrinsics; strict -fno-fast-math -ffp-contract=off -fno-math-errno). */
#include <math.h>
#include <stddef.h>
#include <stdint.h>

#ifdef ASIF_VARIANT
#define SYM(name) opt_##name
#else
#define SYM(name) stock_##name
#endif

void SYM(llvm_cbrtf_lt_2)(const float *restrict x, uint8_t *restrict out, size_t n) {
    for (size_t i = 0; i < n; i++)
        out[i] = (uint8_t)(cbrtf(x[i]) < 2.0f);
}

void SYM(llvm_cbrtf_lt_neg1p5)(const float *restrict x, uint8_t *restrict out, size_t n) {
    for (size_t i = 0; i < n; i++)
        out[i] = (uint8_t)(cbrtf(x[i]) < -1.5f);
}

void SYM(llvm_cbrt_lt_3)(const double *restrict x, uint8_t *restrict out, size_t n) {
    for (size_t i = 0; i < n; i++)
        out[i] = (uint8_t)(cbrt(x[i]) < 3.0);
}
