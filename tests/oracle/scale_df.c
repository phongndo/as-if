// Counterexamples for rounding (hi + lo) * 2^k to the subnormal grid.
// The input pairs are normalized, with an exact FastTwoSum residual.
#include "math_core_cr.h"
#include <limits.h>
#include <stdio.h>

static const struct {
    float hi, lo;
    int k;
    uint32_t want;
} cases[] = {
    {0x1p-149f, 0.0f, INT_MIN, 0},
    {0x1p127f, 0.0f, INT_MAX, 0x7f800000},
    {0x1.fffffep127f, 0x1.fffffep127f, -1, 0x7f7fffff},
    {0x1p-126f, -0x1.fffffcp-127f, 149, 0x3f800000},
    {0x1p-149f, 0.0f, 276, 0x7f000000},
    {0x1p127f, 0.0f, -253, 0x00800000},
    {1.0f, 0x1p-149f, -150, 1},
    {1.0f, 0x1p-27f, -150, 1},
    {1.5f, -0x1p-27f, -149, 1},
    {0x1.fffffep0f, -0x1p-60f, -127, 0x007fffff},
    {1.0f, 0.0f, -150, 0},
    {1.5f, 0.0f, -149, 2},
    {0x1.fffffep0f, 0.0f, -127, 0x00800000},
};

int main(void) {
    int bad = 0;
    for (int i = 0; i < (int)(sizeof(cases) / sizeof(*cases)); ++i) {
        for (int sign = 0; sign <= 1; ++sign) {
            float hi = sign ? -cases[i].hi : cases[i].hi;
            float lo = sign ? -cases[i].lo : cases[i].lo;
            int k = cases[i].k;
            uint32_t want = ((uint32_t)sign << 31) | cases[i].want;
            uint32_t got = asif_mc_f2u(asif_mc_scale_df_pow2((AsIfDF){hi, lo}, k));
            uint32_t swapped = asif_mc_f2u(asif_mc_scale_df_pow2((AsIfDF){lo, hi}, k));
            if (got != want || swapped != want) {
                printf("hi=%a lo=%a k=%d got=%08x swap=%08x want=%08x\n",
                       hi, lo, k, got, swapped, want);
                ++bad;
            }
        }
    }
    printf("scale_df failures=%d\n", bad);
    return bad != 0;
}
