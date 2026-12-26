/* SciPy 1.18.1 uniform_filter1d experiment on x86-64 Linux. The first
 * allocation determines the visit, exactly as in NI_AllocateLineBuffer.
 * Keep completed output words private until the visit's last input read.
 *
 * The storage model requires aligned words, private scratch, stable pages
 * and no concurrent access. Equal physical words must have equal offsets
 * within a 4 KiB page. Neither user pointer has a restrict qualifier.
 */
#include <float.h>
#include <math.h>
#include <stdatomic.h>
#include <stdint.h>
#include <string.h>
#include <xmmintrin.h>

_Static_assert(sizeof(npy_intp) == 8 && sizeof(double) == 8 &&
               sizeof(float) == 4 && BUFFER_SIZE == 256000, "unexpected target");

#ifndef SNAPSHOT_VISIT
#define SNAPSHOT_VISIT(...) ((void)0)
#endif

enum { PAGE_WORDS = 4096 / sizeof(float) };

static int
snapshot_eligible(PyArrayObject *input, PyArrayObject *output, int axis,
                  npy_intp size, NI_ExtendMode mode, npy_intp origin)
{
    if (PyArray_NDIM(input) != 2 || (axis != 0 && axis != 1) ||
            !PyArray_SAMESHAPE(input, output) ||
            PyArray_TYPE(input) != NPY_FLOAT || PyArray_TYPE(output) != NPY_FLOAT ||
            !PyArray_ISCARRAY_RO(input) || !PyArray_ISCARRAY(output) ||
            mode != NI_EXTEND_REFLECT || origin != 0 ||
            (size != 3 && size != 5 && size != 7) ||
            (_mm_getcsr() & 0xffc0) != 0x1f80) {
        return 0;
    }
    npy_intp n = PyArray_DIM(input, axis), total = PyArray_DIM(input, 1 - axis);
    return n >= size && n <= 32000 - size + 1 && total > 0 &&
           total <= INTPTR_MAX / 4 / n;
}

static int
snapshot_finite(const float *src, npy_intp count)
{
    uint32_t bad = 0;
    for (npy_intp i = 0; i < count; ++i) {
        uint32_t bits;
        memcpy(&bits, src + i, sizeof(bits));
        bad |= (bits & 0x7f800000u) == 0x7f800000u;
    }
    return !bad;
}

/* Keep finite overshoots out of an out-of-range narrowing cast. */
static inline float
snapshot_float(double x)
{
    if (x > FLT_MAX) {
        return x >= 0x1.ffffffp+127 ? INFINITY : FLT_MAX;
    }
    if (x < -FLT_MAX) {
        return x <= -0x1.ffffffp+127 ? -INFINITY : -FLT_MAX;
    }
    return (float)x;
}

/* Consecutive columns, or one contiguous horizontal line. Reflect once,
 * since n >= size. The first addition is to +0. The subtraction and
 * subsequent addition are separate binary64 operations, in that order.
 */
static inline void
snapshot_lines(const float *src, npy_intp step, npy_intp lanes, npy_intp n,
               npy_intp size, double *restrict sums, float *restrict tmp)
{
    npy_intp radius = size / 2;
    for (npy_intp k = 0; k < lanes; ++k) {
        sums[k] = 0.0;
    }
    for (npy_intp i = -radius; i <= radius; ++i) {
        const float *first = src + (i < 0 ? -1 - i : i) * step;
        for (npy_intp k = 0; k < lanes; ++k) {
            sums[k] += first[k];
        }
    }
    for (npy_intp k = 0; k < lanes; ++k) {
        tmp[k] = snapshot_float(sums[k] / size);
    }
    for (npy_intp i = 1; i < n; ++i) {
        npy_intp hi = i + radius, lo = i - 1 - radius;
        const float *enter = src + (hi < n ? hi : 2 * n - 1 - hi) * step;
        const float *leave = src + (lo < 0 ? -1 - lo : lo) * step;
        for (npy_intp k = 0; k < lanes; ++k) {
            sums[k] += (double)enter[k] - (double)leave[k];
            tmp[i * lanes + k] = snapshot_float(sums[k] / size);
        }
    }
}

/* A reversed pair of writes needs row gap d > 0, column gap e > 0
 * and d * width congruent to e. The least positive residue is the
 * largest safe strip, since e must be strictly less than the strip.
 */
static npy_intp
snapshot_strip(npy_intp height, npy_intp width)
{
    npy_intp strip = width;
    for (npy_intp d = 1; d < height && strip > 1; ++d) {
        npy_intp gap = 1 + (d * width - 1) % PAGE_WORDS;
        strip = Py_MIN(strip, gap);
    }
    return strip;
}

/* These are compiler barriers between potentially colliding ranges.
 * Every single copy has at most PAGE_WORDS consecutive destinations.
 * There is no assumption about libc's order within such a copy.
 */
static inline void
snapshot_copy(float *dst, const float *tmp, npy_intp count)
{
    if (count == 1) {
        *dst = *tmp;
    }
    else {
        memcpy(dst, tmp, count * sizeof(float));
    }
    atomic_signal_fence(memory_order_seq_cst);
}

NPY_NOINLINE int
snapshot_filter(const float *src, float *dst, int axis, npy_intp n,
                npy_intp total, npy_intp size, npy_intp capacity, double *sums)
{
    if (!snapshot_finite(src, n * total)) {
        return 0;
    }
    /* The original allocation holds (n + size - 1) * capacity doubles.
     * Use capacity doubles and at most n * capacity binary32 outputs.
     */
    float *tmp = (float *)(sums + capacity);
    npy_intp strip = axis == 1 ? PAGE_WORDS : snapshot_strip(n, total);
    for (npy_intp pos = 0; pos < total; ) {
        npy_intp lines = Py_MIN(capacity, total - pos);
        npy_intp copies = 0;
        if (axis == 1) {
            for (npy_intp j = 0; j < lines; ++j) {
                snapshot_lines(src + (pos + j) * n, 1, 1, n, size, sums, tmp + j * n);
            }
            atomic_signal_fence(memory_order_seq_cst);
            for (npy_intp i = 0; i < lines * n; i += strip) {
                snapshot_copy(dst + pos * n + i, tmp + i, Py_MIN(strip, lines * n - i));
                ++copies;
            }
        }
        else {
            snapshot_lines(src + pos, total, lines, n, size, sums, tmp);
            atomic_signal_fence(memory_order_seq_cst);
            for (npy_intp j = 0; j < lines; j += strip) {
                npy_intp count = Py_MIN(strip, lines - j);
                for (npy_intp i = 0; i < n; ++i) {
                    snapshot_copy(dst + i * total + pos + j, tmp + i * lines + j, count);
                    ++copies;
                }
            }
        }
        SNAPSHOT_VISIT(axis, n, total, size, capacity, pos, lines, strip, copies, src == dst);
        pos += lines;
    }
    return 1;
}
