/* The functions of the image of the Q4 dot product. They have the C calling convention of the
 * target, and every argument is in a register. They write no memory. `n` is the number of blocks. */
#ifndef ASIF_QUANT_IMAGE_BOUNDARY_H
#define ASIF_QUANT_IMAGE_BOUNDARY_H

#ifndef ASIF_QUANT_PUBLIC
#define ASIF_QUANT_PUBLIC __attribute__((noinline, visibility("default")))
#endif

ASIF_QUANT_PUBLIC int as_if_q4_weights_ok(const AsIfQ4Block *w, size_t n);
ASIF_QUANT_PUBLIC int as_if_q4_scales_ok(const AsIfQ8Block *x, size_t n);
ASIF_QUANT_PUBLIC int as_if_nearest_int(float fval);

#endif
