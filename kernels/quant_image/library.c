/* Three small functions of two experiments with quantized weights as one object, for the proofs about
 * its machine code.
 *
 * - `as_if_q4_scales_ok` is `asif_q4_columns_scales_ok` of kernels/x86_64/q4_columns.h, word for
 *   word. That header hides it from a compiler without AVX-512 VNNI, so it is copied.
 * - `as_if_q4_weights_ok` is the test inside of `asif_q4_columns_pack` in the same header, in a loop
 *   of its own over the blocks of one row. The original does it for a whole matrix while it packs.
 * - `as_if_nearest_int` is `nearest_int` of llama.cpp's ggml-quants.c without its `assert`, which
 *   stops for numbers above 4194303 of either sign. See docs/gguf-quant.md.
 *
 * A theorem about this image is about these copies, and not about the machine code of a kernel or of
 * llama.cpp, where a compiler puts the functions into their callers.
 *
 * `nearest_int` is derived from llama.cpp, MIT. See notices/ggml.txt. */
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#include "../x86_64/llm_quantdot.h"
#include "boundary.h"

static inline uint32_t asif_q4_columns_bits(float x) {
    uint32_t u;
    memcpy(&u, &x, sizeof(u));
    return u;
}

int as_if_q4_weights_ok(const AsIfQ4Block *w, size_t n) {
    int safe = 1;
    for (size_t b = 0; b < n; ++b) {
        uint32_t u = asif_q4_columns_bits(w[b].scale);
        safe &= !(u & 0xffffu) && (u & 0x7fffffffu) < 0x40000000u;
    }
    return safe;
}

int as_if_q4_scales_ok(const AsIfQ8Block *x, size_t n) {
    for (size_t i = 0; i < n; ++i) {
        uint32_t u = asif_q4_columns_bits(x[i].scale);
        if (u <= 0x77800000u && !(u & 0x007fffffu)) continue;
        if (u == 0x80000000u || (u < 0x00800000u && !(u & (u - 1u)))) continue;
        return 0;
    }
    return 1;
}

int as_if_nearest_int(float fval) {
    float val = fval + 12582912.f;
    int i;
    memcpy(&i, &val, sizeof(int));
    return (i & 0x007fffff) - 0x00400000;
}

#if defined(__aarch64__)
/* 16 bytes behind the last instruction, as x86.ld adds them on x86-64. A decoder that looks at this
 * many bytes then stays inside of the text. Nothing comes here. */
__attribute__((naked, used, visibility("hidden"))) void asif_quant_end(void) {
    __asm__("brk #0\n brk #0\n brk #0\n brk #0");
}
#endif
