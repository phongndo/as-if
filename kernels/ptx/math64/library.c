/* The 38 functions of kernels/math64 as one PTX module.
 *
 * The headers are included as they are. The list of the helpers that stay out of line is the one of
 * the CPU image. The module imports the three functions of memory.c and nothing else. */
#include <float.h>
#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#include "../../math64_image/boundary.h"

/* The headers write `static inline`. Without `static`, a function that boundary.h declares gets
 * external linkage. Every other one is an inline definition of C, of which Clang emits no copy, so
 * it has to be inlined into every caller. */
#define static
#define inline inline __attribute__((always_inline))

#include "../../math64/acos.h"
#include "../../math64/acosh.h"
#include "../../math64/acospi.h"
#include "../../math64/asin.h"
#include "../../math64/asinh.h"
#include "../../math64/asinpi.h"
#include "../../math64/atan2f.h"
#include "../../math64/atan2.h"
#include "../../math64/atan.h"
#include "../../math64/atanh.h"
#include "../../math64/atanpi.h"
#include "../../math64/cbrt.h"
#include "../../math64/cos.h"
#include "../../math64/cosh.h"
#include "../../math64/cospi.h"
#include "../../math64/exp10.h"
#include "../../math64/exp2.h"
#include "../../math64/exp.h"
#include "../../math64/expm1.h"
#include "../../math64/fmaf.h"
#include "../../math64/fma.h"
#include "../../math64/fmodf.h"
#include "../../math64/fmod.h"
#include "../../math64/hypotf.h"
#include "../../math64/hypot.h"
#include "../../math64/log10.h"
#include "../../math64/log1p.h"
#include "../../math64/log2.h"
#include "../../math64/log.h"
#include "../../math64/powf.h"
#include "../../math64/pow.h"
#include "../../math64/rsqrt.h"
#include "../../math64/sin.h"
#include "../../math64/sinh.h"
#include "../../math64/sinpi.h"
#include "../../math64/tan.h"
#include "../../math64/tanh.h"
#include "../../math64/tanpi.h"

#undef static
#undef inline
