// defect: u < 0x3c90000000000000 => u < 0x3cb0000000000000
// defect: x >= -39.0 => x >= -37.0
// defect: 0x1.62e42fefa39efp+9 => 0x1.62e42fefa39eep+9
// defect: x < 0.0 ? -p.lo : p.lo => p.lo
// defect: ASIF_M64_EXPM1 : ASIF_M64_REST => ASIF_M64_EXPM1 : ASIF_M64_EXPM1
// defect expm1_core.h: 0x1.5555555555555p-57 => 0.0
// defect expm1_core.h: v.lo + (u.lo + l) => v.lo + l
// defect expm1_core.h: 0x1.6c16c16c16c17p-10 => 0.0
// defect expm1_core.h: fma(y.p.lo, t, s.lo) => y.p.lo * t
// defect expm1_core.h: fabs(x) < 0x1p-4 => fabs(x) < 0x1p-2
// defect hyper_near.h: (int64_t)k << 52 => (int64_t)k << 51
// defect hyper_near.h: 1075 - (int)(u >> 52) => 1076 - (int)(u >> 52)
// defect hyper_near.h: c + side => c + (side & 0)
// defect hyper_near.h: c + side => c + (side | 1)
// undefined [outside the range of representable values of type 'int']: x >= -39.0 && x <= 0x1.62e42fefa39efp+9 => x == x
// undefined expm1_core.h [out of bounds for type 'const double[128][2]']: (uint32_t)n & 127 => (uint32_t)n & 255
/* expm1 against MPFR. */
#define FUNCTION expm1
#define INVERSE log1p
#define LEFT -39.0
#define RIGHT 709.79
#include "tests/kernels/math64/hyper.h"
#include "kernels/math64/expm1.h"

static void pieces(double x) {
    if (fabs(x) < 0x1p-54 || fabs(x) > 64) return;
    part(accurate(asif_m64_expm1_core(x), mpfr_expm1, x, 65.2), "the core", x);
}

int main(int argc, char **argv) {
    unsigned long long n = amount(argc, argv, 100000);
    static const double borders[] = {
        0x1p-53, 0x1p-54, 0x1p-4, 38, 39, 0x1.2b708872320e2p+5, 64, 0x1.62e42fefa39efp+9,
        0x1.62b7d369a5aa7p+9,
    };
    for (unsigned long long i = 0; i < n; i++) {
        double x = ldexp((double)(rng() >> 11), -53 - (int)(rng() % 12));
        pieces(rng() & 1 ? x : -x);
    }
    return run(borders, COUNT(borders), pieces, n);
}
