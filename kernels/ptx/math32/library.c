/* The 100 functions of the binary32 math core as one PTX module.
 *
 * The header is included as it is. It is shared with the CPU, so it knows nothing of the device.
 * A helper that Clang does not inline is a `.func` without `.visible`. The module imports nothing. */
#include "../../x86_64/math_core_cr.h"

#define FUNCTION(name) \
    float as_if_##name(float x) { return as_if_##name##_cr(x); }
#include "../../../tests/oracle/functions.inc"
