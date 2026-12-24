/* The functions of the leaf image: small decisions of kernels/square_mean.h and
 * kernels/observed_scale.h with every argument and result in registers. They call nothing and have
 * the C calling convention of the target. */
#ifndef ASIF_LEAF_IMAGE_BOUNDARY_H
#define ASIF_LEAF_IMAGE_BOUNDARY_H

#ifndef ASIF_LEAF_PUBLIC
#define ASIF_LEAF_PUBLIC __attribute__((noinline, visibility("default")))
#endif

ASIF_LEAF_PUBLIC uint64_t as_if_mean_guard_leaf(double t, uint32_t n);
ASIF_LEAF_PUBLIC uint64_t as_if_try_scale_leaf(double sum, uint32_t n, double reciprocal, float eps);

#endif
