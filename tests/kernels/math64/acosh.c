// defect: asif_m64_two_sum(x, 1.0) => (asif_m64_dd){x + 1.0, 0.0}
// defect: x - 1.0) => x)
// defect: u == 0x3ff0000000000000) return 0.0 => u == 0x3ff0000000000000) return -0.0
// defect: >= 0x3fffffffffffffff => > 0x3fffffffffffffff
// defect: 0x4270000000000000 => 0x41a0000000000000
// defect: u < 0x3ff2000000000000 ? 64 => u < 0x3ff2000000000000 ? 75
// defect: ASIF_M64_COSH => ASIF_M64_SINH
// defect arc_core.h: above ^ 1 => above
// defect dd.h: fma(x.lo, a, p.lo) => p.lo
// undefined arc_core.h [passing zero to __builtin_clz()]: asif_m64_ln(asif_m64_normalize(u)) => asif_m64_ln(asif_m64_normalize(u >> 62 >> 2))
/* acosh against MPFR. */
#include "tests/kernels/math64/arc_cases.h"
#include "kernels/math64/acosh.h"

static const Target target = {"acosh", as_if_acosh_cr, mpfr_acosh, mpfr_cosh, ASIF_M64_COSH,
                              0x3ff0000000000001, 0x7ff0000000000000, 1.0};

int main(int argc, char **argv) { return run(argc, argv); }
