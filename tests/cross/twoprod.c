/* With finite rounded product p, is the fused residual exact?
 * The precision-48 product fits binary64. Subtracting p is exact by
 * Sterbenz when p != 0 (even a rounding up to the least subnormal
 * entails a ratio of at most two), and trivial when p == 0. */
#include "report.h"

#if defined(__riscv)
enum { width = 4 };
extern void as_if_eft_twoprod_rvv_step(float *, float *, const float *, const float *, size_t);
#define STEP(p,e,a,b) as_if_eft_twoprod_rvv_step(p,e,a,b,width)
#elif defined(__aarch64__)
enum { width = 4 };
extern void as_if_eft_twoprod_neon_loop(float *, float *, const float *, const float *, size_t);
#define STEP(p,e,a,b) as_if_eft_twoprod_neon_loop(p,e,a,b,1)
#else
enum { width = 16 };
extern void as_if_eft_twoprod16_avx512(float *, float *, const float *, const float *);
#define STEP as_if_eft_twoprod16_avx512
#endif

static int run(void) {
    const int exponents[] = {-126,-63,0,63};
    float a[width], b[width], p[width], e[width];
    unsigned checked = 0, lost = 0, normal = 0;
    for (int i = 0; i < 4; ++i) {
        int u = exponents[i];
        for (int v = -126; v <= 127; ++v) {
            /* All possible trailing-zero counts of each 24-bit significand.
             * The top bit is implicit. Count 23 represents a power of two. */
            for (unsigned base = 0; base < 24*24*4; base += width) {
                for (unsigned j = 0; j < width; ++j) {
                    unsigned k = base + j, l = k/4/24, r = k/4%24;
                    a[j] = value((k << 31) | ((unsigned)(u+127) << 23) | ((1u << l) & 0x7fffff));
                    b[j] = value(((k >> 1) << 31) | ((unsigned)(v+127) << 23) | ((1u << r) & 0x7fffff));
                }
                STEP(p,e,a,b);
                for (unsigned j = 0; j < width; ++j) {
                    unsigned k = base+j;
                    double exact = (double)a[j] * (double)b[j];
                    float high = (float)exact;
                    if (bits(p[j]) != bits(high)) return 1;
                    if ((bits(high) & 0x7fffffff) >= 0x7f800000) continue;
                    double residual = exact - high;
                    if (bits(e[j]) != bits((float)residual)) return 1;
                    int fits = u + v + (int)(k/4/24 + k/4%24) >= -103;
                    if ((e[j] == residual) != fits) return 1;
                    ++checked;
                    lost += !fits;
                    normal += !fits && (bits(high) & 0x7fffffff) >= 0x800000;
                    if (u == -63 && (v == -63 || v == -41 || v == -40) && k == 0) {
                        word(bits(a[j]),' ');
                        word(bits(b[j]),' ');
                        word(bits(p[j]),' ');
                        word(bits(e[j]),'\n');
                    }
                }
            }
        }
    }
    word(checked,' ');
    word(lost,' ');
    word(normal,'\n');
    return !(normal && lost > normal && checked > lost);
}
