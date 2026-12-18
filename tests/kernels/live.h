#ifndef AS_IF_LIVE_H
#define AS_IF_LIVE_H

#include <stdint.h>
#include <stdio.h>

/* Linux x86-64 ELF with readable text. End labels are in the same input
 * section, immediately after the last instruction. Never take a range from
 * the command line. The file check separately uses ELF symbol size. */
static inline int dump_live_text(uintptr_t first, uintptr_t end) {
    if (end <= first || end - first > 65536) return 2;
    size_t n = (size_t)(end - first);
    return fwrite((const void *)first, 1, n, stdout) != n || fflush(stdout);
}

#endif
