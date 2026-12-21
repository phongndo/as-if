/* External calls in a separate translation unit, built without LTO.
 * Values are checked by the caller after restoring its environment. */
#ifndef ASIF_NV_SCALE_PROBE_H
#define ASIF_NV_SCALE_PROBE_H
#include <stdint.h>

void probe_late(const uint8_t *w, const uint8_t *x, float *y);
void probe_split(const uint8_t *w, const uint8_t *x, float *y);
int probe_matrix(const uint8_t *w, const uint8_t *x, float *y);
void probe_interleave(const uint8_t *w, const uint8_t *x, float *y);
int probe_grouped(const uint8_t *w, const uint8_t *x, float *y);
void probe_mode(const float *in, float *out);
#endif
