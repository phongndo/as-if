// defect log_core.h: (s.lo + t.lo) => (s.lo - t.lo)
// defect log_core.h: fma(r, -0.125, => fma(r, -0.0625,
// defect log_core.h: p.lo * 0.5 => p.lo * 0.25
// defect log_core.h: 0x1.ef35793c7673p-45 => 0x1.ef3579p-45
// defect log_core.h: f + 0x000a000000000000 => f + 0x0009000000000000
// defect log_round.h: above == minus => above != minus
// defect log_round.h: n.m << 5 => n.m << 4
// defect log_round.h: (0 - y.e) => (1 - y.e)
// defect log_round.h: u << 1 == 0 => u == 0
// defect wide.h: 52 - s => 51 - s
// defect: y.lo + d => y.lo - d
// defect: u - 1 >= 0x7fefffffffffffff => u - 1 > 0x7fefffffffffffff
// undefined [passing zero to __builtin_clz()]: u - 1 >= 0x7fefffffffffffff => u > 0x7ff0000000000000
/* log against MPFR. */
#include "tests/kernels/math64/log_cases.h"
#include "kernels/math64/log.h"

/* The step for a rounding that the fast path cannot decide, also where it could. */
static void exact(uint64_t u) {
    asif_m64_scaled m = asif_m64_normalize(u);
    asif_m64_dd y = asif_m64_ln(m);
    compare64("the exact step", D2U(asif_m64_log_exact(y.hi, y.lo, m, 0, 0)),
              D2U(as_if_log_cr(U2D(u))), &u, 1);
}

int main(int argc, char **argv) {
    for (int i = 0; i < 100000; i++) exact(1 + rng() % 0x7fefffffffffffff);
    static const Target target = {"log", as_if_log_cr, mpfr_log};
    return run(&target, amount(argc, argv, 100000));
}
