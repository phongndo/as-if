/* The function of <string.h> that kernels/math64 uses. Clang makes a move of it. */
#ifndef ASIF_MATH64_IMAGE_STRING_H
#define ASIF_MATH64_IMAGE_STRING_H
#include <stddef.h>
void *memcpy(void *, const void *, size_t);
#endif
