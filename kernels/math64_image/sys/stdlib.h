/* The functions of <stdlib.h> that kernels/math64 uses: the three imports of the image. */
#ifndef ASIF_MATH64_IMAGE_STDLIB_H
#define ASIF_MATH64_IMAGE_STDLIB_H
#include <stddef.h>
void *calloc(size_t, size_t);
void free(void *);
_Noreturn void abort(void);
#endif
