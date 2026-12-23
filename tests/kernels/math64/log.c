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
/* log against MPFR. */
#include "tests/kernels/math64/log_cases.h"
#include "kernels/math64/log.h"

int main(int argc, char **argv) {
    static const Target target = {"log", as_if_log_cr, mpfr_log};
    return run(&target, amount(argc, argv, 100000));
}
