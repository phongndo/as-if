// defect: u < 0x3e40000000000000 => u < 0x3e50000000000000
// defect: (uint64_t)t.q << 62 & => (uint64_t)t.q << 63 &
// defect trig_reduce.h: (uint32_t)(t >> 62) + cosine => (uint32_t)(t >> 62) + cosine * 3
// defect trig_reduce.h: (t2 + 0x20000000000000) >> 54 => t2 >> 54
// defect trig_reduce.h: (uint64_t)c ^ flip => (uint64_t)c
// defect trig_reduce.h: t1 << 32 | t0 >> 32 => t1 << 32 | (t0 & 0)
// defect trig_reduce.h: 0x9c845f8bbdf9283b => 0x9c845f8bbdf9293b
// defect trig_reduce.h: asif_m64_trig_above(cosine, => asif_m64_trig_above(cosine & 0,
// defect trig_reduce.h: e > 1022 ? e - 1022 : 0 => e > 1022 ? e - 1021 : 0
// defect trig_reduce.h: return c + side => return c + (side | 1)
// defect trig_core.h: fma(sh, a, => fma(0.0 * sh, a,
// defect trig_core.h: p.hi * 0x1p-66 => p.hi * 0x1p-90
// undefined [out of bounds]: if (u < 0x3e40000000000000) return 1.0; => 
/* cos: MPFR on edges, random words, inputs near a midpoint, and inputs near a multiple of pi/2. */
#define FUNCTION cos
#define COSINE 1
#include "tests/kernels/math64/trig_radians.h"
