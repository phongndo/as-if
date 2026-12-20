#include "math_core_cr.h"
#include "read_pairs.h"

static int run(unsigned n) {
    for (unsigned i = 0; i < n; ++i) {
        AsIfDF v = {asif_mc_u2f(operands[i][0]), asif_mc_u2f(operands[i][1])};
        outputs[i] = asif_mc_f2u(asif_mc_scale_df_pow2(v, (int32_t)operands[i][2]));
    }
    return 0;
}

int main(void) {
    return compare_pairs(run);
}
