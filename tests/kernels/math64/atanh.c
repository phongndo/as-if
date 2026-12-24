// defect: asif_m64_fast_two_sum(1.0, x) => (asif_m64_dd){1.0 + x, 0.0}
// defect: asif_m64_fast_two_sum(1.0, -x) => (asif_m64_dd){1.0 - x, 0.0}
// defect: 0x3e40000000000000 => 0x3e50000000000000
// defect: y.lo * 0.5 => y.lo
// defect: w ^ 0x4000000000000000 => 0x7ff0000000000000
// defect: u < 0x3fd0000000000000 ? 64 => u < 0x3fd0000000000000 ? 72
// defect: ASIF_M64_TANH => ASIF_M64_SINH
// defect arc_core.h: x.m << 11 => x.m << 10
// defect dd.h: r + x.lo => r
// undefined log_core.h [out of bounds for type 'const double[128][3]']: f >> 45 => f >> 44
/* atanh against MPFR. */
#include "tests/kernels/math64/arc_cases.h"
#include "kernels/math64/atanh.h"

static const Target target = {"atanh", as_if_atanh_cr, mpfr_atanh, mpfr_tanh, ASIF_M64_TANH,
                              0x3e40000000000000, 0x3ff0000000000000, 0.0};

int main(int argc, char **argv) { return run(argc, argv); }
