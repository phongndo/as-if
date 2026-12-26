// Built with diagnostic flags, independently of the pinned candidate.o.
// Keep the function and both stores of sincosf inside this translation unit.
#include <math_core_cr.h>

float (*const checked[])(float) = {
#define FUNCTION(name) as_if_##name##_cr,
#include "functions.inc"
#undef FUNCTION
};

void checked_pair(float x, float *s, float *c) { as_if_sincosf_cr(x, s, c); }
