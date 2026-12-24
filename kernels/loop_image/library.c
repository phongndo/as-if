/* The loops over arrays of three experiments as one object, for the proofs about its machine code.
 *
 * `_uniform_filter_group` and `_correlate_group` are the functions that
 * benchmarks/scipy_ndimage/lines.patch adds to SciPy, word for word. `as_if_uniform_line` and
 * `as_if_correlate_line` filter one line, in the order of operations of SciPy's own loops.
 * `as_if_corr_columns`, `as_if_corr_cross` and `as_if_corr_lanes` are the loops of
 * benchmarks/pandas/shared_corr.pyx in C. The last one works on its state in place, where the
 * original copies it to arrays of its own first. The ordered RMSNorm comes from
 * kernels/square_mean.h and kernels/observed_scale.h as they are, with their portable branch, and
 * three of its loops stay functions of their own.
 *
 * as_if_correlate_group, as_if_correlate_line and as_if_corr_lanes take a struct in memory, which
 * their sources do not. With the arguments of the sources the C calling convention puts some on
 * the stack of the caller: on x86-64 one of 7 for the first two and 5 of 11 for the last one, and
 * on AArch64 3 of these 11. A contract about machine code has only arguments in registers. So a
 * theorem about one of the three is about the function in this image, and not about the entry of
 * the shipped kernel, which is `_correlate_group` in SciPy and `corr_lanes` in pandas. SciPy has
 * no function for one line. In the bytes of the image the structs make 3, 3 and 4 more
 * instructions, which load the fields, and other registers for integers. The instructions for
 * floating-point numbers stay the same, in the same order: `entries` in tests/isa/image64_test.py
 * checks this. It does not look at the shipped kernels, which other builds compile with other
 * flags.
 *
 * Derived from SciPy and pandas, BSD 3-Clause. See notices/scipy.txt and notices/pandas.txt.
 *
 * Loops with a constant number of turns are unrolled, so that an array of the C code is in registers
 * or at fixed places of the stack. */
#include <stddef.h>
#include <stdint.h>
#include <string.h>

/* These stay out of line. `used` keeps the C calling convention. */
#define ASIF_LOOP_PIECE __attribute__((noinline, used)) static
ASIF_LOOP_PIECE double as_if_mean_serial_sum(const float *x, uint32_t n);
ASIF_LOOP_PIECE double as_if_mean_tree(const float *x, uint32_t n);
ASIF_LOOP_PIECE void as_if_mean_apply(const float *x, float *y, uint32_t n, float mean, float epsilon);

#include "../observed_scale.h"
#include "../square_mean.h"
#include "boundary.h"

typedef ptrdiff_t npy_intp;
#define NI_LINE_GROUP 16

#define GROUP_RESULTS (NI_LINE_GROUP / 2)

#define CORRELATE_GROUP(_first, _count, _value)                         \
for (jj = _first; jj < _count; jj++) {                                  \
    const npy_intp step = jj * NI_LINE_GROUP;                           \
    for (kk = 0; kk < GROUP_RESULTS; kk++) {                            \
        sum[kk] += (_value) * fw[jj];                                   \
    }                                                                   \
}

static void
_correlate_group(const double *restrict iline, double *restrict oline,
                 npy_intp length, const double *restrict fw, npy_intp size1,
                 npy_intp size2, int symmetric)
{
    const npy_intp first = symmetric ? 0 : size2;
    npy_intp jj, ll;
    int kk;

    for (ll = 0; ll < length * NI_LINE_GROUP; ll += GROUP_RESULTS) {
        double sum[GROUP_RESULTS];

        for (kk = 0; kk < GROUP_RESULTS; kk++) {
            sum[kk] = iline[first * NI_LINE_GROUP + kk] * fw[first];
        }
        if (symmetric > 0) {
            CORRELATE_GROUP(-size1, 0, iline[step + kk] + iline[kk - step])
        }
        else if (symmetric < 0) {
            CORRELATE_GROUP(-size1, 0, iline[step + kk] - iline[kk - step])
        }
        else {
            CORRELATE_GROUP(-size1, size2, iline[step + kk])
        }
        for (kk = 0; kk < GROUP_RESULTS; kk++) {
            oline[kk] = sum[kk];
        }
        iline += GROUP_RESULTS;
        oline += GROUP_RESULTS;
    }
}

/* Applies the uniform filter to a group of interleaved lines: */
static void
_uniform_filter_group(const double *restrict iline, double *restrict oline,
                      npy_intp length, npy_intp filter_size)
{
    const double *l1 = iline;
    const double *l2 = iline + filter_size * NI_LINE_GROUP;
    double tmp[NI_LINE_GROUP] = {0.0};
    npy_intp ll;
    int kk;

    for (ll = 0; ll < filter_size; ++ll) {
        for (kk = 0; kk < NI_LINE_GROUP; ++kk) {
            tmp[kk] += iline[ll * NI_LINE_GROUP + kk];
        }
    }
    for (kk = 0; kk < NI_LINE_GROUP; ++kk) {
        oline[kk] = tmp[kk] / filter_size;
    }
    for (ll = 1; ll < length; ++ll) {
        oline += NI_LINE_GROUP;
        for (kk = 0; kk < NI_LINE_GROUP; ++kk) {
            tmp[kk] += l2[kk] - l1[kk];
            oline[kk] = tmp[kk] / filter_size;
        }
        l1 += NI_LINE_GROUP;
        l2 += NI_LINE_GROUP;
    }
}

void as_if_correlate_group(const double *iline, double *oline, ptrdiff_t length,
                           const as_if_filter *filter) {
    _correlate_group(iline, oline, length, filter->fw, filter->size1, filter->size2,
                     filter->symmetric);
}

void as_if_uniform_group(const double *iline, double *oline, ptrdiff_t length, ptrdiff_t size) {
    _uniform_filter_group(iline, oline, length, size);
}

/* One line. `oline` holds the sum while it grows, as in SciPy. */
static inline void correlate_line(const double *iline, double *oline, ptrdiff_t length,
                                  const double *fw, ptrdiff_t size1, ptrdiff_t size2,
                                  int symmetric) {
    ptrdiff_t ll, jj;
    if (symmetric > 0) {
        for (ll = 0; ll < length; ll++) {
            const double *l = iline + ll;
            oline[ll] = l[0] * fw[0];
            for (jj = -size1; jj < 0; jj++) oline[ll] += (l[jj] + l[-jj]) * fw[jj];
        }
    } else if (symmetric < 0) {
        for (ll = 0; ll < length; ll++) {
            const double *l = iline + ll;
            oline[ll] = l[0] * fw[0];
            for (jj = -size1; jj < 0; jj++) oline[ll] += (l[jj] - l[-jj]) * fw[jj];
        }
    } else {
        for (ll = 0; ll < length; ll++) {
            const double *l = iline + ll;
            oline[ll] = l[size2] * fw[size2];
            for (jj = -size1; jj < size2; jj++) oline[ll] += l[jj] * fw[jj];
        }
    }
}

void as_if_correlate_line(const double *iline, double *oline, ptrdiff_t length,
                          const as_if_filter *filter) {
    correlate_line(iline, oline, length, filter->fw, filter->size1, filter->size2,
                   filter->symmetric);
}

void as_if_uniform_line(const double *iline, double *oline, ptrdiff_t length, ptrdiff_t size) {
    const double *l1 = iline, *l2 = iline + size;
    double tmp = 0.0;
    ptrdiff_t ll;
    for (ll = 0; ll < size; ++ll) tmp += iline[ll];
    oline[0] = tmp / size;
    for (ll = 1; ll < length; ++ll) {
        tmp += *l2++ - *l1++;
        oline[ll] = tmp / size;
    }
}

void as_if_corr_columns(const double *restrict v, double rec, double *restrict mean,
                        double *restrict ssq, double *restrict d, double *restrict e, ptrdiff_t K) {
    for (ptrdiff_t k = 0; k < K; k++) {
        double dx = v[k] - mean[k];
        double new = mean[k] + rec * dx;
        mean[k] = new;
        d[k] = dx;
        e[k] = v[k] - new;
        ssq[k] = ssq[k] + (v[k] - new) * dx;
    }
}

void as_if_corr_cross(double *restrict c, const double *restrict m, const double *restrict w,
                      ptrdiff_t step, ptrdiff_t rows, ptrdiff_t n) {
    ptrdiff_t r = 0, y;
    while (r + 4 <= rows) {
        const double *m0 = m + r * step, *m1 = m0 + step, *m2 = m1 + step, *m3 = m2 + step;
        double w0 = w[r * step], w1 = w[(r + 1) * step];
        double w2 = w[(r + 2) * step], w3 = w[(r + 3) * step];
        for (y = 0; y < n; y++)
            c[y] = c[y] + w0 * m0[y] + w1 * m1[y] + w2 * m2[y] + w3 * m3[y];
        r += 4;
    }
    while (r < rows) {
        const double *m0 = m + r * step;
        double w0 = w[r * step];
        for (y = 0; y < n; y++) c[y] = c[y] + w0 * m0[y];
        r += 1;
    }
}

enum { CORR_PANEL = 32 };

static inline void corr_lanes(const double *restrict x, const int64_t *restrict xone,
                              const double *restrict vy, const double *restrict ok,
                              const int64_t *restrict one, ptrdiff_t step,
                              const double *restrict rec, ptrdiff_t rows, ptrdiff_t n,
                              double *restrict state, int64_t *restrict count) {
    double *restrict meanx = state, *restrict meany = state + CORR_PANEL;
    double *restrict ssqdmx = state + 2 * CORR_PANEL, *restrict ssqdmy = state + 3 * CORR_PANEL;
    double *restrict covxy = state + 4 * CORR_PANEL;
    for (ptrdiff_t i = 0; i < rows; i++) {
        if (xone[i * step]) {
            double vx = x[i * step];
            for (ptrdiff_t y = 0; y < n; y++) {
                int64_t k = count[y] + one[y];
                double dx = (vx - meanx[y]) * ok[y];
                double dy = (vy[y] - meany[y]) * ok[y];
                double newx = meanx[y] + rec[k] * dx;
                double newy = meany[y] + rec[k] * dy;
                count[y] = k;
                meanx[y] = newx;
                meany[y] = newy;
                ssqdmx[y] = ssqdmx[y] + (vx - newx) * dx;
                ssqdmy[y] = ssqdmy[y] + (vy[y] - newy) * dy;
                covxy[y] = covxy[y] + (vx - newx) * dy;
            }
        }
        vy += step;
        ok += step;
        one += step;
    }
}

void as_if_corr_lanes(const as_if_lanes *a, double *restrict state, int64_t *restrict count) {
    corr_lanes(a->x, a->xone, a->vy, a->ok, a->one, a->step, a->rec, a->rows, a->n, state, count);
}

void as_if_rms_ordered_rows(const float *x, float *y, uint32_t n, float epsilon) {
    as_if_rms_ordered(x, y, n, epsilon);
}

void as_if_rms_observed_rows(const float *x, float *y, uint32_t n, size_t rows, float epsilon) {
    as_if_rms_observed(x, y, n, rows, epsilon);
}

#if defined(__aarch64__)
/* 16 bytes behind the last instruction, as x86.ld adds them on x86-64. A decoder that looks at this
 * many bytes then stays inside of the text. Nothing comes here. */
__attribute__((naked, used, visibility("hidden"))) void asif_loop_end(void) {
    __asm__("brk #0\n brk #0\n brk #0\n brk #0");
}
#endif
