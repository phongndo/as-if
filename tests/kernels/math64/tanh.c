// defect: u < 0x3e40000000000000 => u < 0x3e60000000000000
// defect: a < 20.0 => a < 18.0
// defect: a + a => a
// defect: {2.0, 0.0} => {1.0, 0.0}
// defect: asif_m64_tanh_dd(a), 65 => asif_m64_tanh_dd(a), 90
// defect: ASIF_M64_TANH => ASIF_M64_SINH
// defect: sign | 0x3ff0000000000000 => 0x3ff0000000000000
// defect dd.h: r + x.lo) => r)
// undefined [outside the range of representable values of type 'int']: !(a < 20.0) => a != a
/* tanh against MPFR. */
#define FUNCTION tanh
#define INVERSE atanh
#define LEFT -20.0
#define RIGHT 20.0
#include "tests/kernels/math64/hyper.h"
#include "kernels/math64/tanh.h"

static void pieces(double x) {
    if (fabs(x) < 0x1p-27) return;
    part(accurate(asif_m64_tanh_dd(fabs(x)), mpfr_tanh, fabs(x), 65.2), "the pair", x);
}

int main(int argc, char **argv) {
    static const double borders[] = {
        0x1p-27, 0x1p-28, 0x1.bb67ae8584caap-27, 0x1p-5, 0x1.30fc1931f09cap+4, 20,
    };
    return run(borders, COUNT(borders), pieces, amount(argc, argv, 100000));
}
