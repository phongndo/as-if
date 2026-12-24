// defect: u < 0x3db0000000000000 => u < 0x3e30000000000000
// defect: sign | 0x3fe0000000000000 => 0x3fe0000000000000
// defect: sign | r.c => r.c
// defect: sign | c) => c)
// defect: return (x - x) / (x - x) => return x
// defect: return c + 1 - below => return c + below
// defect: 1074 : 1075 - e => 1075 : 1075 - e
// defect: 1074 : 1075 - e => 1074 : 1074 - e
// defect atan_core.h: {ASIF_M64_INV_PI_HI, ASIF_M64_INV_PI_LO}); => {ASIF_M64_INV_PI_HI, 0.0});
// undefined [passing zero to __builtin_clz()]: if (u == 0) return x; => 
#include "kernels/math64/asinpi.h"

#define FUNCTION asinpi
#define INVERSE mpfr_sinpi
#define LAST 0x3fe0000000000000
#define LEAST (1023 - 36)
#define EXACT 0
#define MOST 1023

static asif_m64_dd core(double v, uint32_t left) {
    (void)left;
    return asif_m64_atan_half_turns(
        asif_m64_atan_core((asif_m64_dd){v, 0.0}, asif_m64_atan_leg(v), 0));
}

static uint64_t exact(uint64_t u, uint32_t left, uint64_t c) {
    return (void)left, asif_m64_asinpi_near(u, c);
}

#include "tests/kernels/math64/arc.h"
