/* The binary32 functions of kernels/x86_64/math_core_cr.h as one object, for the proofs about its
 * machine code.
 *
 * The header is included as it is. boundary.h says which helpers stay out of line. */
#include <math.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#include "boundary.h"

/* The header writes `static inline` and `static const`. Without these words a function has external
 * linkage, and one that boundary.h does not declare is inlined into every caller. The one struct
 * has no tag, so it gets the one that boundary.h uses. */
#define static
#define inline __attribute__((always_inline))
#define struct struct asif_m32_df

#include "../x86_64/math_core_cr.h"

#undef static
#undef inline
#undef struct

/* The functions of boundary.h that return in registers what the header returns through a pointer.
 * `<name>_source` is a second declaration of the function <name> of the header, with the same
 * symbol. By its first name a call would take the overload, which calls `<name>_regs`. */
ASIF_M32_PAIR AsIfDF asif_exp2_df_core_source(float x, int *out_k) ASIF_M32_BODY(asif_exp2_df_core);
ASIF_M32_PAIR int asif_mc_payne_hanek_source(float x, AsIfDF *out_r)
    ASIF_M32_BODY(asif_mc_payne_hanek);
ASIF_M32_PAIR int asif_mc_trig_reduce_source(float x, AsIfDF *out_r)
    ASIF_M32_BODY(asif_mc_trig_reduce);
ASIF_M32_PAIR void asif_mc_sincos_reduced_source(AsIfDF r, AsIfDF *out_s, AsIfDF *out_c)
    ASIF_M32_BODY(asif_mc_sincos_reduced);
ASIF_M32_PAIR AsIfDF asif_exp_df_scaled_source(AsIfDF arg, int *out_k)
    ASIF_M32_BODY(asif_exp_df_scaled);
ASIF_M32_PAIR AsIfDF asif_tgamma_pos_df_source(AsIfDF y, int *sc) ASIF_M32_BODY(asif_tgamma_pos_df);
ASIF_M32_PAIR int asif_bessel_payne_hanek_source(float x, AsIfDF *out_r)
    ASIF_M32_BODY(asif_bessel_payne_hanek);

asif_m32_df_int asif_exp2_df_core_regs(float x) {
    int k;
    AsIfDF v = asif_exp2_df_core_source(x, &k);
    return (asif_m32_df_int){v.hi, v.lo, k};
}
ASIF_M32_CALL AsIfDF asif_exp2_df_core(float x, int *out_k) {
    asif_m32_df_int v = asif_exp2_df_core_regs(x);
    *out_k = v.k;
    return (AsIfDF){v.hi, v.lo};
}

asif_m32_df_int asif_exp_df_scaled_regs(AsIfDF arg) {
    int k;
    AsIfDF v = asif_exp_df_scaled_source(arg, &k);
    return (asif_m32_df_int){v.hi, v.lo, k};
}
ASIF_M32_CALL AsIfDF asif_exp_df_scaled(AsIfDF arg, int *out_k) {
    asif_m32_df_int v = asif_exp_df_scaled_regs(arg);
    *out_k = v.k;
    return (AsIfDF){v.hi, v.lo};
}

asif_m32_df_int asif_tgamma_pos_df_regs(AsIfDF y) {
    int k;
    AsIfDF v = asif_tgamma_pos_df_source(y, &k);
    return (asif_m32_df_int){v.hi, v.lo, k};
}
ASIF_M32_CALL AsIfDF asif_tgamma_pos_df(AsIfDF y, int *out_k) {
    asif_m32_df_int v = asif_tgamma_pos_df_regs(y);
    *out_k = v.k;
    return (AsIfDF){v.hi, v.lo};
}

asif_m32_df_int asif_mc_payne_hanek_regs(float x) {
    AsIfDF r;
    int k = asif_mc_payne_hanek_source(x, &r);
    return (asif_m32_df_int){r.hi, r.lo, k};
}
ASIF_M32_CALL int asif_mc_payne_hanek(float x, AsIfDF *out_r) {
    asif_m32_df_int v = asif_mc_payne_hanek_regs(x);
    *out_r = (AsIfDF){v.hi, v.lo};
    return v.k;
}

asif_m32_df_int asif_mc_trig_reduce_regs(float x) {
    AsIfDF r;
    int k = asif_mc_trig_reduce_source(x, &r);
    return (asif_m32_df_int){r.hi, r.lo, k};
}
ASIF_M32_CALL int asif_mc_trig_reduce(float x, AsIfDF *out_r) {
    asif_m32_df_int v = asif_mc_trig_reduce_regs(x);
    *out_r = (AsIfDF){v.hi, v.lo};
    return v.k;
}

asif_m32_df_int asif_bessel_payne_hanek_regs(float x) {
    AsIfDF r;
    int k = asif_bessel_payne_hanek_source(x, &r);
    return (asif_m32_df_int){r.hi, r.lo, k};
}
ASIF_M32_CALL int asif_bessel_payne_hanek(float x, AsIfDF *out_r) {
    asif_m32_df_int v = asif_bessel_payne_hanek_regs(x);
    *out_r = (AsIfDF){v.hi, v.lo};
    return v.k;
}

asif_m32_df_two asif_mc_sincos_reduced_regs(AsIfDF r) {
    AsIfDF s, c;
    asif_mc_sincos_reduced_source(r, &s, &c);
    return (asif_m32_df_two){s.hi, s.lo, c.hi, c.lo};
}
ASIF_M32_CALL void asif_mc_sincos_reduced(AsIfDF r, AsIfDF *out_s, AsIfDF *out_c) {
    asif_m32_df_two v = asif_mc_sincos_reduced_regs(r);
    *out_s = (AsIfDF){v.s_hi, v.s_lo};
    *out_c = (AsIfDF){v.c_hi, v.c_lo};
}

#if defined(__aarch64__)
/* 16 bytes behind the last instruction, as x86.ld adds them on x86-64. A decoder that looks at this
 * many bytes then stays inside of the text. Nothing comes here. */
__attribute__((naked, used, visibility("hidden"))) void asif_m32_end(void) {
    __asm__("brk #0\n brk #0\n brk #0\n brk #0");
}
#endif
