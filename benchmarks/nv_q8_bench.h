#ifndef ASIF_NV_Q8_BENCH_H
#define ASIF_NV_Q8_BENCH_H
#include <stddef.h>
#include <stdint.h>

enum { ROWS = 2304 };
/* ggml_vec_dot_t in ggml-cpu.h at 1579b02. */
typedef void (*Dot)(int, float *, size_t, const void *, size_t, const void *, size_t, int);
typedef size_t (*Kernel)(Dot, const uint8_t *, uint8_t *, const uint8_t *, float *, unsigned,
                         unsigned);
#endif
