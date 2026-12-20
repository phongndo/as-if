// A scaled family of rounding-cell witnesses. See docs/hypot-audit.md.
#include "../../kernels/x86_64/hypot.h"
#include "../../kernels/hypot_midpoint.h"
#include <stdio.h>

int main(void) {
    unsigned checked = 0, provisional = 0, flagged = 0;
    float x[16], y[16], raw[16], rounded[16];
    for (int b = -15; b <= 15; ++b) {
        int m = 9440256 + 3*b;
        int n = 12584960 + 2*b;
        int64_t d = (int64_t)n*n - ((int64_t)(4*m + 1) << 22);
        if (d != 8192*b + 4*b*b || d <= -131072 || d >= 131072)
            return 2;
        for (int e = -137; e <= 104; ++e) {
            float a = scalbnf((float)m, e);
            float c = scalbnf((float)n, e-12);
            float want = scalbnf((float)(m + (b > 0)), e);
            float tie = scalbnf((float)(m + (m & 1)), e);
            for (int i = 0; i < 16; ++i) {
                x[i] = (i & 4 ? c : a) * (i & 1 ? -1.f : 1.f);
                y[i] = (i & 4 ? a : c) * (i & 2 ? -1.f : 1.f);
            }
            as_if_hypotf_midpoint_array(x, y, rounded, 16);
            for (int i = 0; i < 16; ++i)
                if (rounded[i] != want || as_if_hypotf_midpoint(x[i], y[i]) != want)
                    return 1;
            uint32_t slow = as_if_hypotf_cr_block8(x, y, raw);
            as_if_hypotf_cr_array(x, y, rounded, 16);
            if (!e && (b == -1 || b == 2))
                printf("x=%08x y=%08x want=%08x provisional=%08x slow=%02x repaired=%08x\n",
                       as_if_f32_bits(a), as_if_f32_bits(c), as_if_f32_bits(want),
                       as_if_f32_bits(raw[0]), slow, as_if_f32_bits(rounded[0]));
            for (int i = 0; i < 8; ++i) {
                ++checked;
                provisional += raw[i] != want;
                flagged += (slow >> i) & 1;
                if (raw[i] != tie || rounded[i] != want || rounded[i+8] != want ||
                    as_if_hypotf_cr_scalar(x[i], y[i]) != want || slow != 255)
                    return 1;
            }
        }
    }
    printf("distinct=%u provisional_wrong=%u slow=%u repaired_wrong=0\n",
           checked, provisional, flagged);
    return provisional != 15*242*8;
}
