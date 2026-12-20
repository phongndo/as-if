/* One compensated step from +0. Outputs are raw words, including NaN sign
 * and payload. No FP state is changed by the harness. */
#include "report.h"

#if defined(__riscv)
extern void as_if_rvv_dot2_step(const float *, const float *, float *, float *, size_t);
enum { width = 4 };
#elif defined(__aarch64__)
extern void as_if_dot2_neon_loop(const float *, const float *, float *, size_t);
enum { width = 4 };
#elif defined(__x86_64__)
extern void as_if_dot2_avx512_loop(const float *, const float *, float *, size_t);
enum { width = 16 };
#endif

static int run(void) {
    static const uint32_t cases[][2] = {
        {0x3f800001, 0x3f800001}, {0x80000000, 0x3f800000},
        {0x00000001, 0x3f000000}, {0x00000001, 0x3f800000},
        {0x7f7fffff, 0x40000000}, {0x7f800000, 0x00000000},
        {0x7fc01234, 0x3f800000}, {0x7f801234, 0x3f800000},
        {0xffc01234, 0x7fc0abcd},
    };
#if defined(__riscv)
    unsigned long control;
    asm volatile("frcsr %0" : "=r"(control));
#elif defined(__aarch64__)
    unsigned long control;
    asm volatile("mrs %0, fpcr" : "=r"(control));
#else
    unsigned control;
    asm volatile("stmxcsr %0" : "=m"(control));
#endif
    word((uint32_t)control, '\n');
    for (size_t j = 0; j < sizeof cases / sizeof cases[0]; ++j) {
        float a[width], b[width], out[2 * width];
        for (int i = 0; i < width; i++) {
            a[i] = value(cases[j][0]);
            b[i] = value(cases[j][1]);
            out[i] = out[width + i] = 0;
        }
#if defined(__riscv)
        as_if_rvv_dot2_step(a, b, out, out + width, width);
#elif defined(__aarch64__)
        as_if_dot2_neon_loop(a, b, out, 1);
#else
        as_if_dot2_avx512_loop(a, b, out, 1);
#endif
        word(cases[j][0], ' ');
        word(cases[j][1], ' ');
        word(bits(out[0]), ' ');
        word(bits(out[width]), '\n');
        for (int i = 1; i < width; i++)
            if (bits(out[i]) != bits(out[0]) || bits(out[width+i]) != bits(out[width])) return 1;
    }
    return 0;
}
