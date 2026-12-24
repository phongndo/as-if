// defect: u < 0x3e40000000000000 => u < 0x3e60000000000000
// defect: 0x408633ce8fb9f87d => 0x408633ce8fb9f87e
// defect: {1.0, 0.0}, m => {0x1.0000000000001p+0, 0.0}, m
// defect: p.lo * 0.5 => p.lo
// defect: a < 40.0 => a < 10.0
// defect: ASIF_M64_COSH => ASIF_M64_SINH
// defect expm1_core.h: y.p.lo * t => 0.0
// defect hyper_near.h: c + side => c + (side & 0)
// undefined [outside the range of representable values of type 'int']: u > 0x408633ce8fb9f87d => u > 0x7fefffffffffffff
/* cosh against MPFR. */
#define FUNCTION cosh
#define INVERSE acosh
#define LEFT -710.476
#define RIGHT 710.476
#include "tests/kernels/math64/hyper.h"
#include "kernels/math64/cosh.h"

static void pieces(double x) {
    if (fabs(x) > 40) return;
    part(accurate(asif_m64_cosh_dd(fabs(x)), mpfr_cosh, x, 69.2), "the pair", x);
}

int main(int argc, char **argv) {
    static const double borders[] = {
        0x1p-26, 0x1p-27, 0x1.6a09e667f3bcdp-26, 0x1p-4, 40, 0x1.633ce8fb9f87dp+9,
        0x1.63108c75a1937p+9,
    };
    return run(borders, COUNT(borders), pieces, amount(argc, argv, 100000));
}
