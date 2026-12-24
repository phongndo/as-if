/* The three functions of <stdlib.h> that the headers call. They have their own names here, because
 * `malloc` and `free` are system calls of the CUDA driver. memory.c defines them. */
#ifndef ASIF_PTX_STDLIB_H
#define ASIF_PTX_STDLIB_H

#include <stddef.h>

void *asif_ptx_calloc(size_t n, size_t size);
void asif_ptx_free(void *p);
_Noreturn void asif_ptx_abort(void);
#define calloc asif_ptx_calloc
#define free asif_ptx_free
#define abort asif_ptx_abort

#endif
