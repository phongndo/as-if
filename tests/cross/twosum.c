/* Enumerate the finite-sum overflow family in Knuth TwoSum, both input
 * signs, both argument orders, with an adjacent exact-sum control. */
#include "report.h"

#if defined(__riscv)
enum { width = 4 };
extern void as_if_eft_twosum_rvv_step(float *, float *, const float *, const float *, size_t);
#define STEP(s,e,x,y) as_if_eft_twosum_rvv_step(s,e,x,y,width)
#elif defined(__aarch64__)
enum { width = 4 };
extern void as_if_eft_twosum_neon_loop(float *, float *, const float *, const float *, size_t);
#define STEP(s,e,x,y) as_if_eft_twosum_neon_loop(s,e,x,y,1)
#else
enum { width = 16 };
#ifdef ASIF_ABS
#define STEP as_if_eft_twosum_abs16_avx512
#else
#define STEP as_if_eft_twosum16_avx512
#endif
extern void STEP(float *, float *, const float *, const float *);
#endif

static int run(void) {
    enum { n = 1 << 23 };
    unsigned family = 0, swapped = 0;
    float a[width], b[width], s[width], e[width], t[width], r[width];
    for (unsigned base = 0; base < n; base += width) {
        for (unsigned j = 0; j < width; ++j) {
            uint32_t sign = (base + j) << 31;
            uint32_t i = (base + j) / 2;
            // 4i+3 has at most 24 bits. The multiplication is exact.
            float x = (float)(4*i+3) * 0x1p103f;
            a[j] = value(bits(x) ^ sign ^ 0x80000000u);
            b[j] = value(0x7f7fffffu | sign);
        }
        STEP(s,e,a,b);
        STEP(t,r,b,a);
        for (unsigned j = 0; j < width; ++j) {
            unsigned i = (base + j) / 2;
            uint32_t sign = (base + j) << 31;
            if (i == n/2-1) {
                if (bits(s[j]) != (sign | 0x7effffffu) || bits(t[j]) != bits(s[j]) ||
                    bits(e[j]) || bits(r[j])) return 1;
                continue;
            }
            uint32_t expected = sign | (0x7f7ffffeu - 2*i);
            if (bits(s[j]) != expected || bits(t[j]) != expected) return 1;
#ifdef ASIF_ABS
            if (bits(e[j]) != bits(r[j])) return 1;
#else
            if ((bits(e[j]) & 0x7fc00000u) != 0x7fc00000u) return 1;
#endif
            if (bits(r[j]) != (sign ^ 0xf3000000u)) return 1;
            if (i == 0) {
                word(bits(a[j]), ' ');
                word(bits(b[j]), ' ');
                word(bits(s[j]), ' ');
                word(bits(e[j]), ' ');
                word(bits(r[j]), '\n');
            }
            ++family;
            ++swapped;
        }
    }
    word(family, ' ');
    word(swapped, '\n');
    return family != n-2 || swapped != n-2;
}
