#ifndef AS_IF_DIVIDE_PLAN_H
#define AS_IF_DIVIDE_PLAN_H

#include <stdint.h>

/* Set up the constants once for a strict positive threshold. All numbers
 * except k are encoded magnitude words. See Division.Residual.make. */
struct div_plan {
    uint64_t m, up, down, cut;
    unsigned k;
};

static inline int make_div_plan(uint64_t c, unsigned frac, unsigned bias,
                                struct div_plan *p) {
    uint64_t n = UINT64_C(1) << frac;
    uint64_t field = c >> frac;
    if (field < frac+2 || field > bias+frac+1) return 0;
    unsigned k = bias + frac + 1 - (unsigned)field;
    *p = (struct div_plan){
        .m = n*(bias+frac+1) + (c & (n-1)),
        .up = n*(bias+k), .down = n*(bias-k), .cut = n*(k+1), .k = k,
    };
    return 1;
}

static inline int plan32(uint32_t c, struct div_plan *p) {
    return make_div_plan(c, 23, 127, p);
}

static inline int plan64(uint64_t c, struct div_plan *p) {
    return make_div_plan(c, 52, 1023, p);
}

#endif
