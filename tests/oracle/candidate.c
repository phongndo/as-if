// The only translation unit in the oracle build that sees the candidate.
#ifdef NO_TABLES
#include "no-tables.h"
#else
#include "../../kernels/x86_64/math_core_cr.h"
#endif

static float (*const functions[])(float) = {
#define FUNCTION(name) as_if_##name##_cr,
#include "functions.inc"
#undef FUNCTION
};

float candidate(unsigned index, float x) { return functions[index](x); }
