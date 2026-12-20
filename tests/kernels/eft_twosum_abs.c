/* Check VRANGEPS tie and special rules separately from the sum kernel.
 * For the latter, compare both words, including both zero signs.
 * No use of either TwoSum implementation as an oracle. */
#include "live.h"
#include <immintrin.h>
#include <math.h>
#include <string.h>

extern void as_if_eft_twosum_abs16_avx512(float *, float *, const float *, const float *);
extern const uint8_t as_if_eft_twosum_abs16_avx512_end[];

static uint32_t bits(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }
static float value(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }

static int range_cases(void) {
    /* Expected MAX_ABS and MIN_ABS, Intel SDM Tables 5-21 through 5-23. */
    static const uint32_t spec[][4] = {
        {0,0x80000000,0,0x80000000},
        {0x80000000,0,0,0x80000000},
        {1,0x80000001,1,0x80000001},
        {0x80000002,1,0x80000002,1},
        {0xbf800000,0x3f800000,0x3f800000,0xbf800000},
        {0x3f800000,0xbf800000,0x3f800000,0xbf800000},
        {0xff800000,0x7f800000,0x7f800000,0xff800000},
        {0xffc11111,0x7fc22222,0xffc11111,0xffc11111},
        {0xffc11111,0x7f822222,0x7fc22222,0x7fc22222},
        {0xff811111,0x7fc22222,0xffc11111,0xffc11111},
        {0xff811111,0x7f822222,0xffc11111,0xffc11111},
        {0xff811111,1,0xffc11111,0xffc11111},
        {1,0xff811111,0xffc11111,0xffc11111},
        {0xffc11111,1,1,1},
        {1,0xffc11111,1,1},
        {0xff800000,1,0xff800000,1},
    };
    uint32_t a[16], b[16], hi[16], lo[16];
    for (int i = 0; i < 16; ++i) { a[i] = spec[i][0]; b[i] = spec[i][1]; }
    __m512 x = _mm512_castsi512_ps(_mm512_loadu_si512(a));
    __m512 y = _mm512_castsi512_ps(_mm512_loadu_si512(b));
    _mm512_storeu_si512(hi, _mm512_castps_si512(_mm512_range_ps(x, y, 7)));
    _mm512_storeu_si512(lo, _mm512_castps_si512(_mm512_range_ps(x, y, 6)));
    for (int i = 0; i < 16; ++i) {
        if (hi[i] != spec[i][2] || lo[i] != spec[i][3]) {
            fprintf(stderr,"range case %d got %08x %08x\n", i, hi[i], lo[i]);
            return 1;
        }
    }
    return 0;
}

static void reference(float a, float b, float *s, float *e) {
    unsigned x = bits(a) & 0x7fffffff, y = bits(b) & 0x7fffffff;
    unsigned u = x >> 23, v = y >> 23;
    if (!u) u = 1;
    if (!v) v = 1;
    /* With exponent gap >=26 the smaller operand has magnitude
     * <1/4 ulp, below even the lower midpoint of a binade boundary.
     * Otherwise the exact sum fits in <=50 bits, including a carry. */
    if (u >= v + 26) { *s = a; *e = b; return; }
    if (v >= u + 26) { *s = b; *e = a; return; }
    double sum = (double)a + (double)b;
    *s = (float)sum;
    *e = (float)(sum - *s);
    /* The selected low term is -0 if either input is -0.
     * s - high is +0 in that case and -0 - +0 is -0. */
    if (bits(a) == 0x80000000 || bits(b) == 0x80000000) *e = -0.0f;
}

static uint32_t next_word(uint32_t *s) {
    *s ^= *s << 13;
    *s ^= *s >> 17;
    *s ^= *s << 5;
    return *s;
}

int main(int argc, char **argv) {
    if (argc == 3 && !strcmp(argv[1],"--text") &&
        !strcmp(argv[2],"as_if_eft_twosum_abs16_avx512"))
        return dump_live_text((uintptr_t)as_if_eft_twosum_abs16_avx512,
                              (uintptr_t)as_if_eft_twosum_abs16_avx512_end);
    if (argc != 1 || (_mm_getcsr() & 0xffc0) != 0x1f80 || range_cases()) return 1;
    const uint32_t edge[] = {0,1,2,0x7fffff,0x800000,0x800001,0x1000000,
        0x32ffffff,0x33000000,0x33800000,0x3f7fffff,0x3f800000,0x3f800001,
        0x73c00000,0x7f7ffffe,0x7f7fffff};
    uint32_t rng = 0x6518ac3f;
    unsigned checked = 0, negative_zero = 0;
    for (unsigned block = 0; block < 65536; ++block) {
        float a[16], b[16], s[16], e[16];
        for (unsigned j = 0; j < 16; ++j) {
            unsigned i = block*16+j;
            uint32_t x = next_word(&rng), y = next_word(&rng);
            if (i < 1024) {
                x = edge[i & 15] | ((i >> 8) & 1) << 31;
                y = edge[(i >> 4) & 15] | (i >> 9) << 31;
            } else if ((block & 15) == 0) {
                y = x ^ 0x80000000;
            }
            a[j] = value(x); b[j] = value(y);
        }
        as_if_eft_twosum_abs16_avx512(s, e, a, b);
        for (int j = 0; j < 16; ++j) {
            if (!isfinite(a[j]) || !isfinite(b[j])) continue;
            float h, l;
            reference(a[j],b[j],&h,&l);
            if (!isfinite(h)) continue;
            if (bits(s[j]) != bits(h) || bits(e[j]) != bits(l)) {
                fprintf(stderr,"%08x + %08x got %08x %08x expected %08x %08x\n",
                    bits(a[j]),bits(b[j]),bits(s[j]),bits(e[j]),bits(h),bits(l));
                return 1;
            }
            ++checked;
            negative_zero += bits(l) == 0x80000000;
        }
    }
    printf("ordered FastTwoSum checked=%u negative_zero=%u\n", checked,negative_zero);
    return !checked || !negative_zero;
}
