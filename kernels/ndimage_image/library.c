/* The uniform filter for groups of 16 lines, as one function of SciPy's C code, for the proof about
 * its machine code.
 *
 * Source: SciPy 1.18.1 with benchmarks/scipy_ndimage/lines.patch of this repository at commit
 * a08d0658 (origin/main). `_uniform_filter_group`, `_uniform_filter_groups` and NI_LINE_GROUP are
 * in the patch, and NI_GET_LINE is in ni_support.h of SciPy. They stand here word for word.
 * NI_LineBuffer has only its first fields: the function reads no other, and the caller owns both
 * structs.
 *
 * Flags: those of SciPy's release build, `-std=c17 -O3 -DNDEBUG -fPIC` without a flag for the CPU,
 * so Clang makes SIMD code. SCIPY in tools/image64.py has them, with some more for the layout:
 * -fvisibility=hidden -ffunction-sections -fno-asynchronous-unwind-tables -fno-unwind-tables, and
 * -fcf-protection=none for x86-64. That tool compiles this file with the pinned Clang. SciPy's
 * wheels come from other compilers, and the patch is in no release of SciPy.
 *
 * Derived from SciPy, BSD 3-Clause. See notices/scipy.txt. */
#include <stddef.h>

typedef ptrdiff_t npy_intp;
/* the linebuffer structure: */
typedef struct {
    double *buffer_data;
    npy_intp buffer_lines, line_length, line_stride;
    npy_intp size1, size2, array_lines, next_line;
} NI_LineBuffer;

#include "boundary.h"

/* NumPy's macro also says `static`. Without it the library can export the function. The machine
 * code is the same. */
#define NPY_NOINLINE ASIF_NDIMAGE_PUBLIC

/* Get the next line being processed: */
#define NI_GET_LINE(_buffer, _line)                                      \
    ((_buffer).buffer_data + (_line) * ((_buffer).line_length +            \
                                                                            (_buffer).size1 + (_buffer).size2))

#define NI_LINE_GROUP 16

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

/* As _correlate_groups. */
NPY_NOINLINE npy_intp
_uniform_filter_groups(NI_LineBuffer *iline_buffer, NI_LineBuffer *oline_buffer,
                       npy_intp lines, npy_intp length, npy_intp filter_size)
{
    npy_intp kk;

    for(kk = 0; kk + NI_LINE_GROUP <= lines; kk += NI_LINE_GROUP) {
        _uniform_filter_group(NI_GET_LINE(*iline_buffer, kk),
                              NI_GET_LINE(*oline_buffer, kk), length,
                              filter_size);
    }
    return kk;
}

#if defined(__aarch64__)
/* 16 bytes behind the last instruction, as x86.ld adds them on x86-64. A decoder that looks at this
 * many bytes then stays inside of the text. Nothing comes here. */
__attribute__((naked, used, visibility("hidden"))) void asif_ndimage_end(void) {
    __asm__("brk #0\n brk #0\n brk #0\n brk #0");
}
#endif
