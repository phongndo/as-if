/* Audit the number of active e32,m1 lanes without assuming a VL policy.
 * The input and output arrays cover both allowed choices. */
#include "report.h"

extern void as_if_rmsnorm_sq_rvv_step(float *, const float *, size_t);
static int run(void) {
    size_t bytes;
    asm volatile("csrr %0, vlenb" : "=r"(bytes));
    size_t max = bytes / 4;
    if (max < 4 || max > 2048) return 1;
    float acc[4097], x[4097];
    for (size_t i = 0; i <= 2 * max; ++i) x[i] = 1;
    for (size_t n = 0; n <= 2 * max; ++n) {
        for (size_t i = 0; i <= 2 * max; ++i) acc[i] = 0;
        as_if_rmsnorm_sq_rvv_step(acc, x, n);
        size_t vl;
        asm volatile("csrr %0, vl" : "=r"(vl) :: "memory");
        size_t lower = n <= max ? n : (n + 1) / 2;
        if (vl < lower || vl > n || vl > max) return 2;
        for (size_t i = 0; i <= 2 * max; ++i)
            if (bits(acc[i]) != (i < vl ? 0x3f800000U : 0)) return 3;
        if (n == max + 1) {
            word(max, ' ');
            word(n, ' ');
            word(vl, '\n');
        }
    }
    return 0;
}
