// defect: asif_m64_two_prod(x, x) => (asif_m64_dd){x * x, 0.0}
// defect: 0x3e50000000000000 => 0x3e60000000000000
// defect: u < 0x4270000000000000 => u < 0x7fe0000000000000
// defect: u < 0x3fe0000000000000 ? 64 => u < 0x3fe0000000000000 ? 75
// defect: (w ^ u) | r.c => r.c
// defect: return x + x => return x - x
// defect arc_core.h: above ^ 1 => above
// defect arc_core.h: (uint32_t)x.e - 1137 => (uint32_t)x.e - 1136
// defect arc_core.h: ASIF_M64_LN2_LO} => 0.0}
// defect dd.h: (e + x.lo) * 0.5 / r => e * 0.5 / r
// defect log_dd.h: y.lo + s.lo / s.hi => y.lo
// undefined arc_core.h [passing zero to __builtin_clz()]: asif_m64_scaled x = asif_m64_normalize(u) => asif_m64_scaled x = asif_m64_normalize(u >> 62 >> 2)
/* asinh against MPFR. */
#include "tests/kernels/math64/arc_cases.h"
#include "kernels/math64/asinh.h"

static const Target target = {"asinh", as_if_asinh_cr, mpfr_asinh, mpfr_sinh, ASIF_M64_SINH,
                              0x3e50000000000000, 0x7ff0000000000000, 0.0};

int main(int argc, char **argv) { return run(argc, argv); }
