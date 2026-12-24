/* The functions of the image that stay out of line.
 *
 * Each declaration here comes before the definition of the same function in math_core_cr.h, which
 * library.c includes with `static` and `inline` taken away. So the attributes of this file count:
 *
 * - `noinline` keeps one copy with one entry.
 * - External linkage keeps the calling convention. Clang may change that of a static function.
 * - `weak` tells Clang that the linker could take another definition. So it derives nothing from
 *   the body for the callers: no constant or range of a result, no unused argument, no memory
 *   that stays as it was. A caller relies on the declaration only, as its proof does.
 * - Hidden visibility makes each call direct. There is one definition, and the linker takes it.
 *
 * The public functions have the C calling convention of the target. The internal ones, and only
 * these, have the attribute `swiftcall`. On x86-64 the C convention packs the two floats of an
 * AsIfDF into one register, so that every use of a pair needs shuffles. `swiftcall` passes and
 * returns a struct of up to 4 parts with one register for each part, and the image has no shuffles.
 * On arm64 the difference is only for a struct of floats and integers. For scalars it is the C
 * convention, with the same saved registers. Nothing outside of the image calls an internal
 * function, and each one has a contract of its own in the proofs, so this convention is private.
 *
 * Every other helper is always inlined. A name that this file has and the header does not have
 * stops the build in tools/image64.py. */
#ifndef ASIF_MATH32_IMAGE_BOUNDARY_H
#define ASIF_MATH32_IMAGE_BOUNDARY_H

#ifndef ASIF_M32_PAIR
#define ASIF_M32_PAIR __attribute__((swiftcall))
#endif
#ifndef ASIF_M32_STEP
#define ASIF_M32_STEP ASIF_M32_PAIR __attribute__((noinline, weak, visibility("hidden")))
#endif
#ifndef ASIF_M32_PUBLIC
#define ASIF_M32_PUBLIC __attribute__((noinline, visibility("default")))
#endif

/* The header completes this type. */
typedef struct asif_m32_df AsIfDF;

/* Seven functions of the header give a part of their result through a pointer. The image has the
 * function `<name>_regs` in place of each one. It calls the function of the header, which is
 * inlined there, and returns all of the result in registers. library.c defines it. */
typedef struct asif_m32_df_int {
    float hi, lo;
    int k; /* What `*out_k` or `*sc` gets, or the number that the function returns. */
} asif_m32_df_int;
typedef struct asif_m32_df_two {
    float s_hi, s_lo, c_hi, c_lo; /* What `*out_s` and `*out_c` get. */
} asif_m32_df_two;

#define ASIF_M32_BODY(name) __asm__(#name "_source")

/* A call in the header goes to `<name>_regs`, although the header is not changed: Clang prefers an
 * overload with a true `enable_if` to one without. These overloads are always inlined, and so are
 * the functions of the header. */
#define ASIF_M32_CALL                                                                              \
    static __inline__ ASIF_M32_PAIR __attribute__((always_inline, overloadable, enable_if(1, "")))
ASIF_M32_PAIR AsIfDF asif_exp2_df_core(float x, int *out_k) ASIF_M32_BODY(asif_exp2_df_core);
ASIF_M32_CALL AsIfDF asif_exp2_df_core(float x, int *out_k);
ASIF_M32_PAIR int asif_mc_payne_hanek(float x, AsIfDF *out_r) ASIF_M32_BODY(asif_mc_payne_hanek);
ASIF_M32_CALL int asif_mc_payne_hanek(float x, AsIfDF *out_r);
ASIF_M32_PAIR int asif_mc_trig_reduce(float x, AsIfDF *out_r) ASIF_M32_BODY(asif_mc_trig_reduce);
ASIF_M32_CALL int asif_mc_trig_reduce(float x, AsIfDF *out_r);
ASIF_M32_PAIR void asif_mc_sincos_reduced(AsIfDF r, AsIfDF *out_s, AsIfDF *out_c)
    ASIF_M32_BODY(asif_mc_sincos_reduced);
ASIF_M32_CALL void asif_mc_sincos_reduced(AsIfDF r, AsIfDF *out_s, AsIfDF *out_c);
ASIF_M32_PAIR AsIfDF asif_exp_df_scaled(AsIfDF arg, int *out_k) ASIF_M32_BODY(asif_exp_df_scaled);
ASIF_M32_CALL AsIfDF asif_exp_df_scaled(AsIfDF arg, int *out_k);
ASIF_M32_PAIR AsIfDF asif_tgamma_pos_df(AsIfDF y, int *sc) ASIF_M32_BODY(asif_tgamma_pos_df);
ASIF_M32_CALL AsIfDF asif_tgamma_pos_df(AsIfDF y, int *sc);
ASIF_M32_PAIR int asif_bessel_payne_hanek(float x, AsIfDF *out_r)
    ASIF_M32_BODY(asif_bessel_payne_hanek);
ASIF_M32_CALL int asif_bessel_payne_hanek(float x, AsIfDF *out_r);

/* Always inlined. The attribute here also decides how Clang holds the result. */
ASIF_M32_PAIR AsIfDF asif_df_fast2sum(float a, float b);
ASIF_M32_PAIR AsIfDF asif_df_2sum(float a, float b);
ASIF_M32_PAIR AsIfDF asif_df_2prod(float a, float b);

ASIF_M32_STEP AsIfDF asif_df_add(AsIfDF a, AsIfDF b);
ASIF_M32_STEP AsIfDF asif_df_add_f(AsIfDF a, float b);
ASIF_M32_STEP AsIfDF asif_df_mul(AsIfDF a, AsIfDF b);
ASIF_M32_STEP AsIfDF asif_df_mul_f(AsIfDF a, float b);
ASIF_M32_STEP AsIfDF asif_df_div(AsIfDF a, AsIfDF b);
ASIF_M32_STEP float asif_mc_scale_df_pow2(AsIfDF v, int k);
ASIF_M32_STEP asif_m32_df_int asif_exp2_df_core_regs(float x);
ASIF_M32_STEP asif_m32_df_int asif_mc_payne_hanek_regs(float x);
ASIF_M32_STEP asif_m32_df_int asif_mc_trig_reduce_regs(float x);
ASIF_M32_STEP asif_m32_df_two asif_mc_sincos_reduced_regs(AsIfDF r);
ASIF_M32_STEP float asif_mc_rto_add3(float hi, float lo, float corr);
ASIF_M32_STEP asif_m32_df_int asif_exp_df_scaled_regs(AsIfDF arg);
ASIF_M32_STEP AsIfDF asif_asin_poly_df(AsIfDF t);
ASIF_M32_STEP AsIfDF asif_sqrt_df(float z);
ASIF_M32_STEP AsIfDF asif_log_df(AsIfDF y, int e_extra);
ASIF_M32_STEP AsIfDF asif_sqrt_df2(AsIfDF z);
ASIF_M32_STEP AsIfDF asif_mc_log2_df(AsIfDF y);
ASIF_M32_STEP AsIfDF asif_eval_erf_pos_df(float y);
ASIF_M32_STEP AsIfDF asif_eval_erfcx_pos_df(float y);
ASIF_M32_STEP float asif_erfcinv_guess(float mq, int eq);
ASIF_M32_STEP AsIfDF asif_erfcinv_tail_df(float mq, int eq);
ASIF_M32_STEP AsIfDF asif_erfinv_central_df(AsIfDF fx_df);
ASIF_M32_STEP AsIfDF asif_tgamma_25_df(AsIfDF t);
ASIF_M32_STEP asif_m32_df_int asif_tgamma_pos_df_regs(AsIfDF y);
ASIF_M32_STEP AsIfDF asif_tgamma_sinpi_half_df(float r);
ASIF_M32_STEP AsIfDF asif_lgamma_log_df_pos(AsIfDF x);
ASIF_M32_STEP AsIfDF asif_lgamma_sinpi_half_df(float r);
ASIF_M32_STEP AsIfDF asif_lgamma_2_div_t(AsIfDF t);
ASIF_M32_STEP AsIfDF asif_lgamma_log1p_df(AsIfDF t);
ASIF_M32_STEP AsIfDF asif_lgamma_pos_df(AsIfDF y);
ASIF_M32_STEP AsIfDF asif_bessel_eval_df_poly(const uint32_t *hi, const uint32_t *lo, int n,
    AsIfDF x);
ASIF_M32_STEP asif_m32_df_int asif_bessel_payne_hanek_regs(float x);
ASIF_M32_STEP AsIfDF asif_bessel_inv_sqrt_norm(float xm);
ASIF_M32_STEP AsIfDF asif_ibessel_eval_df(const uint32_t *hi, const uint32_t *lo, int deg,
    AsIfDF u);
ASIF_M32_STEP AsIfDF asif_digamma_ge1_df(AsIfDF x);
ASIF_M32_STEP AsIfDF asif_digamma_pos_df(AsIfDF x);
ASIF_M32_STEP AsIfDF asif_trigamma_ge1_df(AsIfDF x);
ASIF_M32_STEP AsIfDF asif_trigamma_pos_df(AsIfDF x);
ASIF_M32_STEP float asif_mc_trigamma_tail(uint32_t ux, float q);
ASIF_M32_STEP float asif_mc_e1e_tail(uint32_t ux, float q);
ASIF_M32_STEP float asif_mc_dawson_tail(uint32_t ax, float q);
ASIF_M32_STEP AsIfDF asif_e1_le_df(float x);
ASIF_M32_STEP AsIfDF asif_e1e_gt_df(float x);
ASIF_M32_STEP float asif_selu_mul3_rto(float c0, float c1, float c2, float x);
ASIF_M32_STEP AsIfDF asif_rsqrt_df_pos(AsIfDF y);
ASIF_M32_STEP AsIfDF asif_dawsn_eval_df_poly(const uint32_t (*c)[2], int deg, AsIfDF t);
ASIF_M32_STEP AsIfDF asif_atan_pos_df(float fx);

/* The public functions. */
ASIF_M32_PUBLIC float as_if_exp2f_cr(float x);
ASIF_M32_PUBLIC float as_if_log2f_cr(float x);
ASIF_M32_PUBLIC float as_if_sinf_cr(float x);
ASIF_M32_PUBLIC float as_if_cosf_cr(float x);
ASIF_M32_PUBLIC void as_if_sincosf_cr(float x, float *out_s, float *out_c);
ASIF_M32_PUBLIC float as_if_tanhf_cr(float x);
ASIF_M32_PUBLIC float as_if_erff_cr(float x);
ASIF_M32_PUBLIC float as_if_sigmoidf_cr(float x);
ASIF_M32_PUBLIC float as_if_siluf_cr(float x);
ASIF_M32_PUBLIC float as_if_geluf_cr(float x);
ASIF_M32_PUBLIC float as_if_expf_cr(float x);
ASIF_M32_PUBLIC float as_if_logf_cr(float x);
ASIF_M32_PUBLIC float as_if_atanf_cr(float x);
ASIF_M32_PUBLIC float as_if_asinf_cr(float x);
ASIF_M32_PUBLIC float as_if_acosf_cr(float x);
ASIF_M32_PUBLIC float as_if_sinhf_cr(float x);
ASIF_M32_PUBLIC float as_if_coshf_cr(float x);
ASIF_M32_PUBLIC float as_if_asinhf_cr(float x);
ASIF_M32_PUBLIC float as_if_atanhf_cr(float x);
ASIF_M32_PUBLIC float as_if_expm1f_cr(float x);
ASIF_M32_PUBLIC float as_if_log1pf_cr(float x);
ASIF_M32_PUBLIC float as_if_exp10f_cr(float x);
ASIF_M32_PUBLIC float as_if_log10f_cr(float x);
ASIF_M32_PUBLIC float as_if_acoshf_cr(float x);
ASIF_M32_PUBLIC float as_if_tanf_cr(float x);
ASIF_M32_PUBLIC float as_if_erfcf_cr(float x);
ASIF_M32_PUBLIC float as_if_sinpif_cr(float x);
ASIF_M32_PUBLIC float as_if_cospif_cr(float x);
ASIF_M32_PUBLIC float as_if_tanpif_cr(float x);
ASIF_M32_PUBLIC float as_if_cbrtf_cr(float x);
ASIF_M32_PUBLIC float as_if_rsqrtf_cr(float x);
ASIF_M32_PUBLIC float as_if_exp2m1f_cr(float x);
ASIF_M32_PUBLIC float as_if_log2p1f_cr(float x);
ASIF_M32_PUBLIC float as_if_exp10m1f_cr(float x);
ASIF_M32_PUBLIC float as_if_log10p1f_cr(float x);
ASIF_M32_PUBLIC float as_if_asinpif_cr(float x);
ASIF_M32_PUBLIC float as_if_acospif_cr(float x);
ASIF_M32_PUBLIC float as_if_atanpif_cr(float x);
ASIF_M32_PUBLIC float as_if_softplusf_cr(float x);
ASIF_M32_PUBLIC float as_if_logsigmoidf_cr(float x);
ASIF_M32_PUBLIC float as_if_mishf_cr(float x);
ASIF_M32_PUBLIC float as_if_normcdff_cr(float x);
ASIF_M32_PUBLIC float as_if_erfcxf_cr(float x);
ASIF_M32_PUBLIC float as_if_erfinvf_cr(float x);
ASIF_M32_PUBLIC float as_if_normcdfinvf_cr(float p);
ASIF_M32_PUBLIC float as_if_rcbrtf_cr(float x);
ASIF_M32_PUBLIC float as_if_erfcinvf_cr(float x);
ASIF_M32_PUBLIC float as_if_tgammaf_cr(float x);
ASIF_M32_PUBLIC float as_if_lgammaf_cr(float x);
ASIF_M32_PUBLIC float as_if_j0f_cr(float x);
ASIF_M32_PUBLIC float as_if_j1f_cr(float x);
ASIF_M32_PUBLIC float as_if_y0f_cr(float x);
ASIF_M32_PUBLIC float as_if_y1f_cr(float x);
ASIF_M32_PUBLIC float as_if_i0f_cr(float x);
ASIF_M32_PUBLIC float as_if_i1f_cr(float x);
ASIF_M32_PUBLIC float as_if_i0ef_cr(float x);
ASIF_M32_PUBLIC float as_if_i1ef_cr(float x);
ASIF_M32_PUBLIC float as_if_k0f_cr(float x);
ASIF_M32_PUBLIC float as_if_k1f_cr(float x);
ASIF_M32_PUBLIC float as_if_k0ef_cr(float x);
ASIF_M32_PUBLIC float as_if_k1ef_cr(float x);
ASIF_M32_PUBLIC float as_if_sincf_cr(float x);
ASIF_M32_PUBLIC float as_if_logitf_cr(float x);
ASIF_M32_PUBLIC float as_if_log1mexpf_cr(float x);
ASIF_M32_PUBLIC float as_if_digammaf_cr(float x);
ASIF_M32_PUBLIC float as_if_trigammaf_cr(float x);
ASIF_M32_PUBLIC float as_if_logndtrf_cr(float x);
ASIF_M32_PUBLIC float as_if_exprelf_cr(float x);
ASIF_M32_PUBLIC float as_if_logerfcf_cr(float x);
ASIF_M32_PUBLIC float as_if_lambert_w0f_cr(float x);
ASIF_M32_PUBLIC float as_if_cloglogf_cr(float x);
ASIF_M32_PUBLIC float as_if_invcloglogf_cr(float x);
ASIF_M32_PUBLIC float as_if_softsignf_cr(float x);
ASIF_M32_PUBLIC float as_if_e1f_cr(float x);
ASIF_M32_PUBLIC float as_if_e1ef_cr(float x);
ASIF_M32_PUBLIC float as_if_eluf_cr(float x);
ASIF_M32_PUBLIC float as_if_seluf_cr(float x);
ASIF_M32_PUBLIC float as_if_invsoftplusf_cr(float x);
ASIF_M32_PUBLIC float as_if_exp_neg_sqf_cr(float x);
ASIF_M32_PUBLIC float as_if_gelu_tanhf_cr(float x);
ASIF_M32_PUBLIC float as_if_logcoshf_cr(float x);
ASIF_M32_PUBLIC float as_if_dawsnf_cr(float x);
ASIF_M32_PUBLIC float as_if_rsqrt1pf_cr(float x);
ASIF_M32_PUBLIC float as_if_sqrt1pm1f_cr(float x);
ASIF_M32_PUBLIC float as_if_hypot1f_cr(float x);
ASIF_M32_PUBLIC float as_if_log1p_div_xf_cr(float x);
ASIF_M32_PUBLIC float as_if_tanh_over_xf_cr(float x);
ASIF_M32_PUBLIC float as_if_atan_over_xf_cr(float x);
ASIF_M32_PUBLIC float as_if_sinh_over_xf_cr(float x);
ASIF_M32_PUBLIC float as_if_sigmoid_derivf_cr(float x);
ASIF_M32_PUBLIC float as_if_tanh_derivf_cr(float x);
ASIF_M32_PUBLIC float as_if_coshm1f_cr(float x);
ASIF_M32_PUBLIC float as_if_lorentz_gammaf_cr(float x);
ASIF_M32_PUBLIC float as_if_norm_pdf_f_cr(float x);
ASIF_M32_PUBLIC float as_if_log_norm_pdf_f_cr(float x);
ASIF_M32_PUBLIC float as_if_cauchy_cdff_cr(float x);
ASIF_M32_PUBLIC float as_if_cauchy_pdff_cr(float x);
ASIF_M32_PUBLIC float as_if_log_cauchy_pdff_cr(float x);
ASIF_M32_PUBLIC float as_if_laplace_cdff_cr(float x);
ASIF_M32_PUBLIC float as_if_gumbel_cdff_cr(float x);
ASIF_M32_PUBLIC float as_if_sechf_cr(float x);

#endif
