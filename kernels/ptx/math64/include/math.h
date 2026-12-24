/* The six functions of <math.h> that the headers call, as PTX instructions. */
#ifndef ASIF_PTX_MATH_H
#define ASIF_PTX_MATH_H

#define fma __builtin_fma
#define sqrt __builtin_sqrt
#define rint __builtin_rint
#define floor __builtin_floor
#define trunc __builtin_trunc
#define fabs __builtin_fabs
#define fmaf __builtin_fmaf
#define sqrtf __builtin_sqrtf
#define rintf __builtin_rintf
#define floorf __builtin_floorf
#define fabsf __builtin_fabsf

#endif
