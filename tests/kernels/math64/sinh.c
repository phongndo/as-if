// defect: u < 0x3e50000000000000 => u < 0x3e60000000000000
// defect: 0x408633ce8fb9f87d => 0x408633ce8fb9f87c
// defect: asif_m64_dd_div(m, n) => asif_m64_dd_div(n, n)
// defect: asif_m64_sinh_dd(a), 65 => asif_m64_sinh_dd(a), 90
// defect: p.lo * 0.5 => 0.0
// defect: asif_m64_exp_far(a, 1) => asif_m64_exp_far(a, 0)
// defect: a < 40.0 => a < 0x1p-20
// defect: ASIF_M64_SINH => ASIF_M64_COSH
// defect dd.h: s.lo + (x.lo + y.lo) => s.lo + x.lo
// defect hyper_near.h: c + side => c + (side ^ 1)
// defect hyper_near.h: y.p.lo + 0x1.5p-69 => y.p.lo + 0x1.5p-90
// undefined [outside the range of representable values of type 'int']: u > 0x408633ce8fb9f87d => u > 0x7fefffffffffffff
/* sinh against MPFR. */
#define FUNCTION sinh
#define INVERSE asinh
#define LEFT -710.476
#define RIGHT 710.476
#include "tests/kernels/math64/hyper.h"
#include "kernels/math64/sinh.h"

static void pieces(double x) {
    if (fabs(x) < 0x1p-26 || fabs(x) > 40) return;
    part(accurate(asif_m64_sinh_dd(fabs(x)), mpfr_sinh, fabs(x), 65.2), "the pair", x);
}

int main(int argc, char **argv) {
    static const double borders[] = {
        0x1p-26, 0x1p-27, 0x1.3988e1409212ep-26, 0x1p-4, 40, 0x1.633ce8fb9f87dp+9,
        0x1.63108c75a1937p+9,
    };
    return run(borders, COUNT(borders), pieces, amount(argc, argv, 100000));
}
