/* The memory of the slow paths on a device: `calloc`, `free` and `abort` of the headers.
 *
 * `malloc` and `free` here are the system calls of the CUDA driver. They use the heap of the device,
 * whose size the host sets before it loads the module. An allocation that finds no memory stops the
 * kernel, as the headers ask for. */
#include <stdint.h>
#include <stdlib.h>

#undef free

void *malloc(size_t bytes);
void free(void *p);

/* Zeroed memory. All sizes that the headers ask for are a number of limbs of 8 bytes. */
void *asif_ptx_calloc(size_t n, size_t size) {
    if (size != 8 || n > SIZE_MAX / 8) return 0;
    uint64_t *p = (uint64_t *)malloc(8 * n);
    if (p)
        for (size_t i = 0; i < n; i++) p[i] = 0;
    return p;
}

void asif_ptx_free(void *p) { free(p); }

_Noreturn void asif_ptx_abort(void) { __builtin_trap(); }
