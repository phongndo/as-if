/* Keep the paths independent, including under constant propagation. */
#include "nv_scale_probe.h"
#include "x86_64/nv_q8_scale.h"

void probe_late(const uint8_t *w, const uint8_t *x, float *y) {
    asif_nv_q8_late(64, y, 0, w, 0, x, 0, 1);
}

void probe_split(const uint8_t *w, const uint8_t *x, float *y) {
    asif_nv_q8_split(64, y, 0, w, 0, x, 0, 1);
}

int probe_matrix(const uint8_t *w, const uint8_t *x, float *y) {
    return asif_nv_q8_scaled(w, 36, x, 68, y, 1);
}

void probe_interleave(const uint8_t *w, const uint8_t *x, float *y) {
    asif_nv_q8_interleave(64, y, 0, w, 0, x, 0, 1);
}

int probe_grouped(const uint8_t *w, const uint8_t *x, float *y) {
    return asif_nv_q8_grouped(w, 144, x, 68, y, 4);
}

/* Sensitive to FTZ and DAZ independently. Do not assume the effect
 * of a mode change just from reading back the control bits. */
void probe_mode(const float *in, float *out) {
    out[0] = in[0] * 0.5f;
    out[1] = in[1] * 2.0f;
}
