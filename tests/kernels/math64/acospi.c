// defect: u < 0x3c80000000000000 => u < 0x3cb0000000000000
// defect: ? 1.0 : 0.0 => ? 1.0 : -0.0
// defect: ? 1.0 : 0.0 => ? 0.0 : 0.0
// defect: return (x - x) / (x - x) => return 0.0
// defect: side ^ left => side ^ (left & 0)
// defect: 1075 - (uint32_t) => 1074 - (uint32_t)
// defect: 0x40000000000000 - (z.m >> 10) => z.m >> 10
// defect: {v, 0.0}, left) => {v, 0.0}, 0)
// defect atan_core.h: PI_HI 0x1.45f306dc9c883p-2 => PI_HI 0x1.45f306dc9c882p-2
// undefined atan_core.h [out of bounds for type 'const double[129][2]']: j < 128 ? j : 128 => j + 1
#include "kernels/math64/acospi.h"

#define FUNCTION acospi
#define INVERSE mpfr_cospi
#define LAST 0x3ff0000000000000
#define LEAST (1023 - 55)
#define EXACT LEAST
#define MOST 1023

static asif_m64_dd core(double v, uint32_t left) {
    return asif_m64_atan_half_turns(
        asif_m64_atan_core(asif_m64_atan_leg(v), (asif_m64_dd){v, 0.0}, left));
}

static uint64_t exact(uint64_t u, uint32_t left, uint64_t c) {
    return asif_m64_acospi_near(u, left, c);
}

#include "tests/kernels/math64/arc.h"
