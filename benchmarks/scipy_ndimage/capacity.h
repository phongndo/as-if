/* This experiment specializes odd reflect filters on contiguous binary32
 * images. The scalar path keeps SciPy's original line capacity and iteration
 * order. Assume the ordinary NumPy allocator on flat Linux addresses and
 * no aliases of owned allocations through a second virtual mapping.
 */
#include <stdint.h>

static npy_intp
_uniform_capacity(PyArrayObject *input, PyArrayObject *output, int axis,
                  npy_intp size, NI_ExtendMode mode, npy_intp origin)
{
    if (mode != NI_EXTEND_REFLECT || origin != 0 ||
            (size != 3 && size != 5 && size != 7) ||
            !PyArray_ISCARRAY_RO(input) || !PyArray_ISCARRAY(output) ||
            PyArray_TYPE(input) != NPY_FLOAT || PyArray_TYPE(output) != NPY_FLOAT ||
            !PyArray_SAMESHAPE(input, output) ||
            axis < 0 || axis >= PyArray_NDIM(input)) {
        return -1;
    }
    npy_intp length = PyArray_DIM(input, axis);
    if (length < size || length > BUFFER_SIZE / (npy_intp)sizeof(double) - size + 1) {
        return -1;
    }
    /* Only 2-D and 3-D images, with dimensions and byte extents
     * representable in the iterator and in uintptr_t. */
    int ndim = PyArray_NDIM(input);
    if (ndim < 2 || ndim > 3) {
        return -1;
    }
    uintptr_t bytes = sizeof(float);
    for (int j = 0; j < ndim; ++j) {
        npy_intp count = PyArray_DIM(input, j);
        if (count <= 0 || (uintptr_t)count > INTPTR_MAX / bytes) {
            return -1;
        }
        bytes *= (uintptr_t)count;
    }
    uintptr_t src = (uintptr_t)PyArray_DATA(input);
    uintptr_t dst = (uintptr_t)PyArray_DATA(output);
    /* Two nonoverlapping address ranges may refer to overlapping pages
     * of one file. Preserve the original visit order for external output
     * storage, even when the input and output look disjoint. */
    if (src != dst && (!PyArray_CHKFLAGS(output, NPY_ARRAY_OWNDATA) ||
            (src > dst ? src - dst : dst - src) < bytes)) {
        return -1;
    }
    npy_intp slots = BUFFER_SIZE / (sizeof(double) * (length + size - 1));
    return ((slots + NI_LINE_GROUP - 1) / NI_LINE_GROUP) * NI_LINE_GROUP;
}
