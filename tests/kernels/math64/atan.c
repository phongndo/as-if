// defect: u < 0x3e40000000000000 => u < 0x3e50000000000000
// defect: u >= 0x4370000000000000 => u >= 0x4330000000000000
// defect: sign | 0x3ff921fb54442d18 => 0x3ff921fb54442d18
// defect: sign | r.c => r.c
// defect: sign | c) => c)
// defect: (int)(u >> 52) - 1023 => (int)(u >> 52) - 1022
// defect: return x + x => return 0.0
// defect atan_near.h: return c + side => return c + (side | 1)
// defect atan_near.h: return c + side => return c + (side & 0)
// defect atan_near.h: k < 0 ? 0 : (uint32_t)k => 0
// defect atan_near.h: k < 0 ? (uint32_t)-k : 0 => 0
// defect atan_core.h: 1.0 < v => 2.0 < v
// defect atan_core.h: j < 128 ? j : 128 => j < 128 ? j : 127
// defect atan_core.h: fma(c, q.lo, p.lo) => p.lo
// defect atan_core.h: -0x1.5555555555555p-2 => -0x1.55555555p-2
// defect atan_core.h: 0x1.c71c71c71c71cp-4 => 0.0
// defect atan_core.h: ASIF_M64_ATAN[i][1] + (t.lo + w) => ASIF_M64_ATAN[i][1] + w
// defect atan_core.h: {0x1.921fb54442d18p-1, 0x1.1a62633145c07p-55} => {0x1.921fb54442d18p-1, 0.0}
// defect atan_core.h: {0x1.fffd555bbba97p-8, 0x1.68062351fbbe6p-63} => {0x1.fffd555bbba97p-8, -0x1.68062351fbbe6p-63}
// defect atan_core.h: + lo)); => - lo));
// defect atan_core.h: ? a.hi : -a.hi => ? a.hi : a.hi
// undefined atan_core.h [out of bounds for type 'const double[129][2]']: j < 128 ? j : 128 => j + 129
#include "kernels/math64/atan.h"

#define FUNCTION atan
#define INVERSE mpfr_tan
#define LAST 0x3ff921fb54442d18
#define LEAST (1023 - 27)
#define EXACT LEAST
#define MOST (1023 + 56)

static asif_m64_dd core(double v, uint32_t left) { return (void)left, asif_m64_atan_word(v); }

static uint64_t exact(uint64_t u, uint32_t left, uint64_t c) {
    (void)left;
    return asif_m64_atan2_near((u & 0xfffffffffffff) | 0x10000000000000, 0x10000000000000,
                               (int)(u >> 52) - 1023, 0, c);
}

#include "tests/kernels/math64/arc.h"
