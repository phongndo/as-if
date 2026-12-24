/* The functions of the image of loops over arrays. They have the C calling convention of the target.
 * No array that a function writes meets another one, but for `y` of the RMSNorm, which may be `x`.
 * Every argument is in a register. A function with more arguments than registers gets some of them in
 * a struct, which it reads once, before its loops, and does not write. */
#ifndef ASIF_LOOP_IMAGE_BOUNDARY_H
#define ASIF_LOOP_IMAGE_BOUNDARY_H

#ifndef ASIF_LOOP_PUBLIC
#define ASIF_LOOP_PUBLIC __attribute__((noinline, visibility("default")))
#endif

/* `symmetric` is 1 or -1 if both halves of `fw` are equal or opposite, and else 0. */
typedef struct {
    const double *fw;
    ptrdiff_t size1, size2;
    int symmetric;
} as_if_filter;

typedef struct {
    const double *x;
    const int64_t *xone;
    const double *vy, *ok;
    const int64_t *one;
    ptrdiff_t step;
    const double *rec;
    ptrdiff_t rows, n;
} as_if_lanes;

ASIF_LOOP_PUBLIC void as_if_uniform_group(const double *iline, double *oline, ptrdiff_t length,
                                          ptrdiff_t size);
ASIF_LOOP_PUBLIC void as_if_uniform_line(const double *iline, double *oline, ptrdiff_t length,
                                         ptrdiff_t size);
ASIF_LOOP_PUBLIC void as_if_correlate_group(const double *iline, double *oline, ptrdiff_t length,
                                            const as_if_filter *filter);
ASIF_LOOP_PUBLIC void as_if_correlate_line(const double *iline, double *oline, ptrdiff_t length,
                                           const as_if_filter *filter);
ASIF_LOOP_PUBLIC void as_if_corr_columns(const double *restrict v, double rec,
                                         double *restrict mean, double *restrict ssq,
                                         double *restrict d, double *restrict e, ptrdiff_t K);
ASIF_LOOP_PUBLIC void as_if_corr_cross(double *restrict c, const double *restrict m,
                                       const double *restrict w, ptrdiff_t step, ptrdiff_t rows,
                                       ptrdiff_t n);
ASIF_LOOP_PUBLIC void as_if_corr_lanes(const as_if_lanes *a, double *restrict state,
                                       int64_t *restrict count);
ASIF_LOOP_PUBLIC void as_if_rms_ordered_rows(const float *x, float *y, uint32_t n, float epsilon);
ASIF_LOOP_PUBLIC void as_if_rms_observed_rows(const float *x, float *y, uint32_t n, size_t rows,
                                              float epsilon);

#endif
