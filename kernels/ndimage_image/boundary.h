/* The function of the image of SciPy's uniform filter. It has the C calling convention of the target,
 * and every argument is in a register. It reads the two structs and the lines of the first one, and
 * writes the lines of the second one. */
#ifndef ASIF_NDIMAGE_IMAGE_BOUNDARY_H
#define ASIF_NDIMAGE_IMAGE_BOUNDARY_H

#ifndef ASIF_NDIMAGE_PUBLIC
#define ASIF_NDIMAGE_PUBLIC __attribute__((noinline, visibility("default")))
#endif

ASIF_NDIMAGE_PUBLIC npy_intp _uniform_filter_groups(NI_LineBuffer *iline_buffer,
    NI_LineBuffer *oline_buffer, npy_intp lines, npy_intp length, npy_intp filter_size);

#endif
