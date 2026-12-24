// defect: u < 0x3c90000000000000 => u < 0x3cb0000000000000
// defect: fma(s, asif_m64_ln_tail(x, s), u.lo) => s * asif_m64_ln_tail(x, s)
// defect: x * 0.5) => x * 0.5000000000000001)
// defect: fabs(x) < 0x1p-7 => fabs(x) < 0x1p-3
// defect: ? 64 : 69 => ? 90 : 90
// defect log_core.h: v - p.lo * 0.5 => v
// defect: ASIF_M64_EXPM1 : ASIF_M64_REST => ASIF_M64_REST : ASIF_M64_EXPM1
// defect: above == 0 ? c + 1 : c => above == 0 ? c : c + 1
// defect: - 1086 => - 1087
// defect: x < 0.0 ? -p.lo : p.lo => p.lo
// defect: 0xbff0000000000000) { => 0xbff0000000000001) {
// defect log_dd.h: y.lo + s.lo / s.hi => y.lo
// undefined log_core.h [out of bounds for type 'const double[128][3]']: f >> 45 => f >> 44
// undefined [passing zero to __builtin_clz()]: asif_m64_ln(asif_m64_normalize(asif_m64_d2u(x))) => asif_m64_ln(asif_m64_normalize(asif_m64_d2u(x - x)))
/* log1p against MPFR. */
#define FUNCTION log1p
#define INVERSE expm1
#define LEFT -1.0
#define RIGHT 16.0
#include "tests/kernels/math64/hyper.h"
#include "kernels/math64/log1p.h"

static void pieces(double x) {
    if (fabs(x) < 0x1p-54) return;
    double bits = fabs(x) < 0x1p-7 ? 66 : 64.8;
    part(accurate(asif_m64_log1p_dd(x), mpfr_log1p, x, bits), "the pair", x);
}

int main(int argc, char **argv) {
    unsigned long long n = amount(argc, argv, 100000);
    static const double borders[] = {
        0x1p-53, 0x1p-54, 0x1p-7, 0.25, 0x1.25d1fc1cb7a0ep-2, 1, 0x1p53, 0x1p54, 0x1p800,
        0x1.fffffffffffffp+1023,
    };
    for (unsigned long long i = 0; i < n; i++) {
        double x = ldexp((double)(rng() >> 11), -53 - (int)(rng() % 56));
        pieces(rng() & 1 ? x : -x);
        one(D2U(-x));
        x = ldexp((double)(rng() >> 11), (int)(rng() % 971));
        pieces(x);
        one(D2U(x));
        near(D2U(wanted(x)));
    }
    return run(borders, COUNT(borders), pieces, n);
}
