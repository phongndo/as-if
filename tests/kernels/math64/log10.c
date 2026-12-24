// defect: 0x1.95355baaafad3p-57 => 0x1.953p-57
// defect: fma(y.lo, ASIF_M64_INV_LN10_HI, z.lo) => fma(y.lo, 0.5, z.lo)
// defect: 0x0280000000000000, 3 => 0x0280000000000000, 2
// defect: 0x0280000000000000, 3 => 0x0280000000000001, 3
// defect: if (u == 0x3ff0000000000000) return 0.0; => if (u == 0x3ff0000000000000) return -0.0;
// defect log_round.h: c = c + 1 => c = c + 2
// defect log_core.h: -0x1.5439ce030a687p-44 => -0x1.5439p-44
// defect log_core.h: 0x1.999999999999ap-3 => 0x1.9999p-3
// defect wide.h: e + 51 => e + 50
// undefined log_core.h [out of bounds for type 'const double[128][3]']: f >> 45 => f >> 44
// modes [passing zero to __builtin_clz()]: asif_m64_normalize(u) => asif_m64_normalize(asif_m64_d2u(x + x * 0.0))
/* log10 against MPFR, and the powers of 10 with their neighbors. */
#include "tests/kernels/math64/log_cases.h"
#include "kernels/math64/log10.h"

int main(int argc, char **argv) {
    static const Target target = {"log10", as_if_log10_cr, mpfr_log10};
    /* 10^n is a binary64 number up to n = 22. The others are the nearest ones. */
    double p = 1.0;
    for (int n = 0; n <= 22; n++, p *= 10.0) {
        uint64_t u = D2U(p);
        compare64("log10", D2U(as_if_log10_cr(p)), D2U((double)n), &u, 1);
        around(&target, u, 1000);
    }
    for (int n = -323; n <= 308; n++) {
        char text[16];
        snprintf(text, sizeof text, "1e%d", n);
        around(&target, D2U(strtod(text, NULL)), 100);
    }
    return run(&target, amount(argc, argv, 100000));
}
