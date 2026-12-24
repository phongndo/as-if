// defect: u < 0x3db0000000000000 => u < 0x3e30000000000000
// defect: u >= 0x4370000000000000 => u >= 0x4320000000000000
// defect: sign | 0x3fd0000000000000 => 0x3fd0000000000000
// defect: sign | 0x3fe0000000000000 => sign | 0x3fdfffffffffffff
// defect: sign | r.c => r.c
// defect: sign | c) => c)
// defect: k < 1075 ? 1075 - k => k < 1075 ? 1074 - k
// defect: 0 : k - 1075 => 0 : 0
// defect: e == 0 ? 1 : e => e
// defect: return c + side => return c + (side | 1)
// defect: return c + side => return c + (side & 0)
// defect atan_core.h: PI_LO -0x1.6b01ec5417056p-56 => PI_LO 0x1.6b01ec5417056p-56
// defect atan_core.h: (int)n.e - 1126 => (int)n.e - 1125
// undefined [passing zero to __builtin_clz()]: if (u == 0) return x; => 
#include "kernels/math64/atanpi.h"

#define FUNCTION atanpi
#define INVERSE mpfr_tanpi
#define LAST 0x3fe0000000000000
#define LEAST (1023 - 36)
#define EXACT 0
#define MOST (1023 + 56)

static asif_m64_dd core(double v, uint32_t left) {
    (void)left;
    return asif_m64_atan_half_turns(asif_m64_atan_word(v));
}

static uint64_t exact(uint64_t u, uint32_t left, uint64_t c) {
    return (void)left, asif_m64_atanpi_near(u, c);
}

#include "tests/kernels/math64/arc.h"
