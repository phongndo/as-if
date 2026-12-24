// defect: u < 0x3e50000000000000 => u < 0x3e60000000000000
// defect: (uint64_t)t.q << 62 => (uint64_t)t.q << 63
// defect trig_reduce.h: ASIF_M64_TWO_OVER_PI[i + 1] >> 1 >> (63 - s) => ASIF_M64_TWO_OVER_PI[i + 1] >> 2 >> (63 - s)
// defect trig_reduce.h: asif_m64_turn_bits(i + 2, s) => asif_m64_turn_bits(i + 1, s)
// defect trig_reduce.h: + (uint64_t)(b >> 64) => + 0
// defect trig_reduce.h: (uint64_t)b ^ flip => (uint64_t)b
// defect trig_reduce.h: 0x6bfb5fb11f8d5d08 => 0x6bfb5fb11f8d5d09
// defect trig_reduce.h: v.lo + z => z
// defect trig_reduce.h: ASIF_M64_HALF_PI_LO, fma(d.lo => 0.0, fma(d.lo
// defect trig_reduce.h: fma(d.lo, ASIF_M64_HALF_PI_HI, h.lo) => h.lo
// defect trig_reduce.h: e > 1022 ? 0 : 1022 - e => 0
// defect trig_reduce.h: return c + side => return c + (side & 0)
// defect trig_core.h: ch * (x * b) => ch * (0.0 * b)
// defect trig_core.h: f.v >> 66 => f.v >> 90
// undefined [out of bounds]: if (u < 0x3e50000000000000) return x; => 
// modes trig_reduce.h [no result within 10 seconds]: & 2047) => & 0xfffff)
/* sin: MPFR on edges, random words, inputs near a midpoint, and inputs near a multiple of pi/2. */
#define FUNCTION sin
#define COSINE 0
#include "tests/kernels/math64/trig_radians.h"
