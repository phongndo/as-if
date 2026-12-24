// defect: u < 0x3e50000000000000 => u < 0x3e60000000000000
// defect: sign | 0x3ff921fb54442d18 => 0x3ff921fb54442d18
// defect: sign | r.c => r.c
// defect: sign | c) => c)
// defect: return (x - x) / (x - x) => return x
// defect: return c + 1 - below => return c + below
// defect: 1075 - (uint32_t) => 1074 - (uint32_t)
// defect: z.m >> 10, 2, => z.m >> 10, 1,
// defect: asif_m64_atan_leg(v), 0) => asif_m64_atan_leg(v), 1)
// defect atan_core.h: s.lo - p.lo => s.lo + p.lo
// defect atan_core.h: s.hi, s.lo - p.lo => s.hi, s.lo
// defect atan_core.h: x.hi < y.hi => 2.0 * x.hi < y.hi
// undefined atan_core.h [out of bounds for type 'const double[129][2]']: j < 128 ? j : 128 => j + 1
#include "kernels/math64/asin.h"

#define FUNCTION asin
#define INVERSE mpfr_sin
#define LAST 0x3ff921fb54442d18
#define LEAST (1023 - 26)
#define EXACT LEAST
#define MOST 1023

static asif_m64_dd core(double v, uint32_t left) {
    (void)left;
    return asif_m64_atan_core((asif_m64_dd){v, 0.0}, asif_m64_atan_leg(v), 0);
}

static uint64_t exact(uint64_t u, uint32_t left, uint64_t c) {
    return (void)left, asif_m64_asin_near(u, c);
}

#include "tests/kernels/math64/arc.h"
