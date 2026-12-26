// A separate translation unit, compiled without LTO. Keep all returned
// words. A disagreement in a single lane is observable in the experiment.
#include "norm_packet.h"
#include "../../kernels/hypot_midpoint.h"
#include "../../kernels/x86_64/hypot.h"

void norm_packet(const float x[8], const float y[8], NormPacket *out) {
    __m256 v = as_if_hypotf_midpoint8(_mm256_loadu_ps(x), _mm256_loadu_ps(y));
    _mm256_storeu_si256((__m256i_u *)out->vector, _mm256_castps_si256(v));
    for (int i = 0; i < 8; ++i) {
        double s = (double)x[i] * x[i] + (double)y[i] * y[i];
        out->rounded_sum[i] = s;
        out->rounded_root[i] = sqrt(s);
        out->naive[i] = as_if_mid_word((float)out->rounded_root[i]);
        out->scalar[i] = as_if_mid_word(as_if_hypotf_midpoint(x[i], y[i]));
        out->previous[i] = as_if_f32_bits(as_if_hypotf_cr_scalar(x[i], y[i]));
        out->host[i] = as_if_mid_word(hypotf(x[i], y[i]));
    }
}
