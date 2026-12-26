// A separate translation unit, compiled without LTO. Keep all returned
// words. A disagreement in a single lane is observable in the experiment.
#include "norm_packet.h"
#include "../../kernels/hypot_midpoint.h"
#ifdef NORM_CORE
extern float cr_hypotf(float, float);
#else
#include "../../kernels/x86_64/hypot.h"
#endif

void norm_packet(const float x[8], const float y[8], NormPacket *out) {
#if defined(__aarch64__)
    for (int i = 0; i < 8; i += 2) {
        float32x2_t r = as_if_hypotf_midpoint2(vld1_f32(x+i), vld1_f32(y+i));
        vst1_u32(out->vector+i, vreinterpret_u32_f32(r));
    }
#else
    __m256 v = as_if_hypotf_midpoint8(_mm256_loadu_ps(x), _mm256_loadu_ps(y));
    _mm256_storeu_si256((__m256i_u *)out->vector, _mm256_castps_si256(v));
#endif
    for (int i = 0; i < 8; ++i) {
        double s = (double)x[i] * x[i] + (double)y[i] * y[i];
        out->rounded_sum[i] = s;
        out->rounded_root[i] = sqrt(s);
        out->naive[i] = as_if_mid_word((float)out->rounded_root[i]);
        out->scalar[i] = as_if_mid_word(as_if_hypotf_midpoint(x[i], y[i]));
#ifdef NORM_CORE
        out->reference[i] = as_if_mid_word(cr_hypotf(x[i], y[i]));
#else
        out->reference[i] = as_if_f32_bits(as_if_hypotf_cr_scalar(x[i], y[i]));
#endif
        out->host[i] = as_if_mid_word(hypotf(x[i], y[i]));
    }
}
