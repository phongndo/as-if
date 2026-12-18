#include <stdint.h>

static inline uint8_t finish(float q) {
    if (q >= 255.0f) return 255;
    return (uint8_t)(q + 0.5f);
}

uint8_t baseline(float x) {
    if (!(x > 0.0f)) return 0;
    return finish(x / 257.0f);
}

uint8_t candidate(float x) {
    if (!(x > 0.0f)) return 0;
    return finish(x * (1.0f / 257.0f));
}

// Negative controls: a different divisor, or a caller that observes the quotient.
uint8_t control_div(float x) { return x > 0.0f ? finish(x / 255.0f) : 0; }
uint8_t control_mul(float x) { return x > 0.0f ? finish(x * (1.0f / 255.0f)) : 0; }
float expose_div(float x) { return x / 257.0f; }
float expose_mul(float x) { return x * (1.0f / 257.0f); }
