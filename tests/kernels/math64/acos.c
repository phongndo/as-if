// defect: ? 0x3c80000000000000 : => ? 0x3cb0000000000000 :
// defect: : 0x3ca0000000000000 => : 0x3cc0000000000000
// defect: ? 0x1.921fb54442d18p+1 : 0.0 => ? 0x1.921fb54442d18p+1 : -0.0
// defect: ? 0x1.921fb54442d18p+1 : 0.0 => ? 0x1.921fb54442d19p+1 : 0.0
// defect: return (x - x) / (x - x) => return 0.0
// defect: side ^ left => side ^ (left & 0)
// defect: 1075 - (uint32_t) => 1074 - (uint32_t)
// defect: trig_above(1, => trig_above(0,
// defect: {v, 0.0}, left) => {v, 0.0}, 0)
// defect atan_core.h: {0x1.921fb54442d18p+1, 0x1.1a62633145c07p-53} => {0x1.921fb54442d18p+1, 0x1.1a62633145c07p-54}
// defect atan_core.h: (2 * steep + left) & => (2 * steep) &
// defect atan_core.h: hi = steep == left => hi = steep != left
// undefined atan_core.h [out of bounds for type 'const double[129][2]']: j < 128 ? j : 128 => j + 1
#include "kernels/math64/acos.h"

#define FUNCTION acos
#define INVERSE mpfr_cos
#define LAST 0x400921fb54442d18
#define LEAST (1023 - 53)
#define EXACT LEAST
#define MOST 1023

static asif_m64_dd core(double v, uint32_t left) {
    return asif_m64_atan_core(asif_m64_atan_leg(v), (asif_m64_dd){v, 0.0}, left);
}

static uint64_t exact(uint64_t u, uint32_t left, uint64_t c) {
    return asif_m64_acos_near(u, left, c);
}

#include "tests/kernels/math64/arc.h"
