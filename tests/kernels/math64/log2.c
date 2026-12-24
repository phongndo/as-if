// defect: 0x1.777d0ffda0d24p-56 => 0x1.777p-56
// defect: fma(y.lo, ASIF_M64_INV_LN2_HI, z.lo) => fma(y.lo, 1.0, z.lo)
// defect: n.e - 1074 => n.e - 1073
// defect: 0x0200000000000000, 1 => 0x0300000000000000, 1
// defect log_round.h: c = c + 1 => c = c + 2
// defect log_core.h: -0x1.5439ce030a687p-44 => -0x1.5439p-44
// defect log_core.h: 0x1.999999999999ap-3 => 0x1.9999p-3
// defect log_core.h: ((0x3ff - half) << 52) + f => (0x3ffull << 52) + f
// defect wide.h: e + 51 => e + 50
// undefined [passing zero to __builtin_clz()]: u - 1 >= 0x7fefffffffffffff => u > 0x7ff0000000000000
/* log2 against MPFR. */
#include "tests/kernels/math64/log_cases.h"
#include "kernels/math64/log2.h"

int main(int argc, char **argv) {
    static const Target target = {"log2", as_if_log2_cr, mpfr_log2};
    return run(&target, amount(argc, argv, 100000));
}
