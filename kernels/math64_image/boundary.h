/* The functions of the image that stay out of line.
 *
 * Each declaration here comes before the definition of the same function in kernels/math64, which
 * library.c includes with `static` and `inline` taken away. So the attributes of this file count:
 *
 * - `noinline` keeps one copy with one entry.
 * - External linkage keeps the calling convention. Clang may change that of a static function.
 * - `weak` tells Clang that the linker could take another definition. So it derives nothing from
 *   the body for the callers: no constant or range of a result, no unused argument, no memory
 *   that stays as it was. A caller relies on the declaration only, as its proof does.
 * - Hidden visibility makes each call direct. There is one definition, and the linker takes it.
 *
 * The public functions and the two divisions in library.c have the C calling convention of the
 * target. The internal ones, and only these, have another one, so that every argument and result is
 * in registers. Nothing outside of the image calls them, and each one has a contract of its own in
 * the proofs, so these conventions are private:
 *
 * - `swiftcall` splits a struct of up to 4 parts into registers, as an argument and as a result.
 *   For scalars it is the C convention, with the same saved registers.
 * - It has 6 integer registers for arguments on x86-64. Seven functions with 7 or 8 integers have
 *   `preserve_none` there. The first 8 are r12, r13, r14, r15, rdi, rsi, rdx, rcx. Such a function
 *   may change every register except rsp and rbp.
 * - Two functions with 7 integers in structs have `regcall` there, because `preserve_none` puts the
 *   last struct on the stack. The order is rax, rcx, rdx, rdi, rsi, r8, r9. It also saves
 *   xmm8-xmm15. This convention would put a prefix on the name, so the declaration gives the name.
 *
 * Every other helper is always inlined. A name that this file has and the headers do not have
 * stops the build in tools/image64.py. */
#ifndef ASIF_MATH64_IMAGE_BOUNDARY_H
#define ASIF_MATH64_IMAGE_BOUNDARY_H

#define ASIF_M64_INTERNAL noinline, weak, visibility("hidden")
#ifndef ASIF_M64_STEP
#define ASIF_M64_STEP __attribute__((swiftcall, ASIF_M64_INTERNAL))
#endif
#if defined(__x86_64__)
#define ASIF_M64_MANY __attribute__((preserve_none, ASIF_M64_INTERNAL))
#define ASIF_M64_TIE __attribute__((regcall, ASIF_M64_INTERNAL))
#define ASIF_M64_NAME(name) __asm__(#name)
#else
#define ASIF_M64_MANY ASIF_M64_STEP
#define ASIF_M64_TIE ASIF_M64_STEP
#define ASIF_M64_NAME(name)
#endif
#define ASIF_M64_PUBLIC __attribute__((noinline, visibility("default")))

/* The headers complete these types. */
typedef size_t asif_m64_size;
typedef struct asif_m64_dd asif_m64_dd;
typedef struct asif_m64_scaled_dd asif_m64_scaled_dd;
typedef struct asif_m64_term asif_m64_term;
typedef struct asif_m64_radicand asif_m64_radicand;
typedef struct asif_m64_ln_parts asif_m64_ln_parts;
typedef struct asif_m64_binary asif_m64_binary;
typedef struct asif_m64_fix asif_m64_fix;
typedef struct asif_m64_guess asif_m64_guess;
typedef struct asif_m64_point asif_m64_point;
typedef struct asif_m64_angle asif_m64_angle;
typedef struct asif_m64_turn asif_m64_turn;
typedef struct asif_m64_scaled asif_m64_scaled;

/* acos.h */
ASIF_M64_STEP uint64_t asif_m64_acos_near(uint64_t u, uint32_t left, uint64_t c);
/* acosh.h */
ASIF_M64_STEP asif_m64_dd asif_m64_acosh_core(double x);
/* acospi.h */
ASIF_M64_STEP uint64_t asif_m64_acospi_near(uint64_t u, uint32_t left, uint64_t c);
/* arc_core.h */
ASIF_M64_STEP uint64_t asif_m64_arc_near(uint32_t kind, uint64_t u, uint64_t c);
/* asin.h */
ASIF_M64_STEP uint64_t asif_m64_asin_near(uint64_t u, uint64_t c);
/* asinh.h */
ASIF_M64_STEP asif_m64_dd asif_m64_asinh_core(double x);
/* asinpi.h */
ASIF_M64_STEP uint64_t asif_m64_asinpi_near(uint64_t u, uint64_t c);
/* atan2.h */
ASIF_M64_STEP uint64_t asif_m64_atan2_tiny(uint64_t m, uint64_t d, int k);
ASIF_M64_STEP uint64_t asif_m64_atan2_angle(uint64_t m, uint64_t d, int k, uint32_t left);
/* atan2f.h */
ASIF_M64_STEP double asif_m64_atan2_fast(double b, double a, uint32_t left);
ASIF_M64_STEP uint32_t asif_m64_atan2_slow(double b, double a, uint32_t left, uint32_t c);
/* atan_core.h */
ASIF_M64_STEP asif_m64_dd asif_m64_atan_unit(asif_m64_dd q);
ASIF_M64_STEP asif_m64_dd asif_m64_atan_core(asif_m64_dd y, asif_m64_dd x, uint32_t left);
ASIF_M64_STEP asif_m64_dd asif_m64_atan_word(double v);
ASIF_M64_STEP asif_m64_dd asif_m64_atan_leg(double v);
ASIF_M64_STEP asif_m64_dd asif_m64_atan_half_turns(asif_m64_dd a);
ASIF_M64_STEP asif_m64_guess asif_m64_atanpi_tiny(uint64_t u);
/* atan_near.h */
ASIF_M64_STEP uint64_t asif_m64_atan2_near(uint64_t m, uint64_t d, int k, uint32_t left,
    uint64_t c);
/* atan_side.h */
ASIF_M64_MANY uint32_t asif_m64_atanpi_side(uint64_t b, uint32_t kb, uint64_t a, uint32_t ka,
    uint64_t ym, uint32_t yk, asif_m64_size n);
ASIF_M64_STEP uint32_t asif_m64_atanpi_above(uint64_t b, uint32_t kb, uint64_t a, uint32_t ka,
    uint64_t ym, uint32_t yk);
/* atanh.h */
ASIF_M64_STEP asif_m64_dd asif_m64_atanh_core(double x);
/* atanpi.h */
ASIF_M64_STEP uint64_t asif_m64_atanpi_near(uint64_t u, uint64_t c);
/* base.h */
ASIF_M64_STEP asif_m64_size asif_m64_more(asif_m64_size n);
ASIF_M64_STEP uint64_t *asif_m64_limbs(asif_m64_size n);
ASIF_M64_STEP void asif_m64_free(uint64_t *p);
/* cbrt.h */
ASIF_M64_STEP uint64_t asif_m64_cbrt_guess(uint64_t m, uint64_t r);
ASIF_M64_STEP uint64_t asif_m64_cbrt_search(uint64_t m);
/* cosh.h */
ASIF_M64_STEP asif_m64_dd asif_m64_cosh_dd(double a);
/* dd_round.h */
ASIF_M64_STEP asif_m64_guess asif_m64_dd_code(asif_m64_dd p, int k, uint32_t bits);
ASIF_M64_STEP asif_m64_guess asif_m64_dd_near(asif_m64_dd p, uint32_t bits);
/* exp_core.h */
ASIF_M64_STEP asif_m64_dd asif_m64_exp_core(double rh, double rl, uint32_t j);
/* expm1.h */
ASIF_M64_STEP asif_m64_guess asif_m64_expm1_guess(double x);
/* expm1_core.h */
ASIF_M64_STEP asif_m64_scaled_dd asif_m64_exp_parts(double x);
ASIF_M64_STEP asif_m64_dd asif_m64_exp_dd(double x);
ASIF_M64_STEP asif_m64_dd asif_m64_expm1_ratio(double x);
ASIF_M64_STEP asif_m64_dd asif_m64_expm1_core(double x);
/* fma.h */
ASIF_M64_STEP uint64_t asif_m64_round_even(unsigned __int128 m, uint64_t e);
/* hyper_near.h */
ASIF_M64_STEP uint64_t asif_m64_hyper_near(uint32_t kind, uint64_t u, uint64_t c);
ASIF_M64_STEP asif_m64_guess asif_m64_exp_far(double x, int d);
/* hyper_side.h */
ASIF_M64_STEP void asif_m64_ln_two_sum(uint64_t *p, asif_m64_size n);
ASIF_M64_STEP void asif_m64_ln_two(uint64_t *p, asif_m64_size n);
ASIF_M64_STEP uint32_t asif_m64_ln_split(uint64_t *r, asif_m64_size n);
ASIF_M64_STEP void asif_m64_exp_limbs(uint64_t *w, const uint64_t *r, uint32_t minus,
    asif_m64_size n);
ASIF_M64_STEP uint32_t asif_m64_hyper_side(uint32_t kind, uint64_t m, uint32_t s, uint64_t zm,
    int ze, asif_m64_size n);
ASIF_M64_STEP uint32_t asif_m64_hyper_above(uint32_t kind, uint64_t m, uint32_t s, uint64_t zm,
    int ze);
/* hypot.h */
ASIF_M64_STEP uint64_t asif_m64_hypot_guess(uint64_t m, uint64_t n, uint64_t d, uint64_t g);
ASIF_M64_STEP uint64_t asif_m64_hypot_search(asif_m64_radicand t);
/* limbs.h */
ASIF_M64_STEP void asif_m64_copy(uint64_t *r, const uint64_t *a, asif_m64_size n);
ASIF_M64_STEP uint64_t asif_m64_mul_limb(uint64_t *r, asif_m64_size n, uint64_t c);
ASIF_M64_STEP uint64_t asif_m64_div_limb(uint64_t *r, asif_m64_size n, uint64_t d);
ASIF_M64_STEP uint64_t asif_m64_add(uint64_t *r, const uint64_t *a, asif_m64_size n);
ASIF_M64_STEP uint64_t asif_m64_sub(uint64_t *r, const uint64_t *a, asif_m64_size n);
ASIF_M64_STEP void asif_m64_shr(uint64_t *r, asif_m64_size n, uint32_t s);
ASIF_M64_STEP void asif_m64_mul(uint64_t *r, const uint64_t *a, const uint64_t *b, asif_m64_size n);
/* ln_side.h */
ASIF_M64_STEP void asif_m64_two_atanh(uint64_t *r, uint64_t a, uint64_t b, asif_m64_size terms,
    asif_m64_size n);
ASIF_M64_STEP void asif_m64_ln_ratio(uint64_t *r, uint64_t c, asif_m64_size n);
ASIF_M64_STEP void asif_m64_ln_mantissa(uint64_t *r, uint64_t m, asif_m64_size n);
ASIF_M64_MANY void asif_m64_ln_term(uint64_t *pos, uint64_t *neg, const uint64_t *v, uint64_t c,
    uint64_t d, uint32_t s, uint32_t minus, asif_m64_size n);
ASIF_M64_MANY uint64_t asif_m64_ln_try(uint32_t minus, uint64_t y, uint32_t s, uint64_t mb, int eb,
    uint64_t mz, int ez, asif_m64_size n);
ASIF_M64_MANY uint32_t asif_m64_ln_side(uint32_t minus, uint64_t y, uint32_t s, uint64_t mb, int eb,
    uint64_t mz, int ez);
/* log1p.h */
ASIF_M64_STEP asif_m64_dd asif_m64_log1p_dd(double x);
ASIF_M64_STEP asif_m64_guess asif_m64_log1p_guess(double x);
ASIF_M64_STEP uint64_t asif_m64_log1p_near(uint32_t minus, uint64_t u, uint64_t c);
/* log_core.h */
ASIF_M64_STEP asif_m64_dd asif_m64_ln(asif_m64_scaled n);
/* log_dd.h */
ASIF_M64_STEP asif_m64_dd asif_m64_log_dd(asif_m64_dd s);
/* log_round.h */
ASIF_M64_STEP double asif_m64_log_special(uint64_t u);
ASIF_M64_STEP double asif_m64_log_exact(double hi, double lo, asif_m64_scaled n, uint64_t mb,
    int eb);
/* pow.h */
ASIF_M64_STEP uint32_t asif_m64_parity64(uint64_t u);
/* pow_core.h */
ASIF_M64_STEP asif_m64_dd asif_m64_pow_ln(asif_m64_scaled n);
ASIF_M64_STEP asif_m64_guess asif_m64_pow_exp(asif_m64_dd t);
/* pow_near.h */
ASIF_M64_TIE uint32_t asif_m64_pow_tie(asif_m64_binary x, uint32_t minus, asif_m64_binary y,
    asif_m64_binary z) ASIF_M64_NAME(asif_m64_pow_tie);
ASIF_M64_STEP uint64_t asif_m64_pow_near(uint64_t c, uint64_t ux, uint64_t uy);
/* power_round.h */
ASIF_M64_STEP double asif_m64_power_near(uint64_t c, double y, uint64_t mb, int eb);
ASIF_M64_STEP double asif_m64_power_hard(asif_m64_dd p, int k, double y, uint64_t mb, int eb);
ASIF_M64_STEP double asif_m64_power_round(asif_m64_dd p, int k, double y, uint64_t mb, int eb);
/* powf.h */
ASIF_M64_STEP uint32_t asif_m64_parity32(uint32_t u);
/* powf_near.h */
ASIF_M64_TIE uint32_t asif_m64_powf_tie(asif_m64_binary x, uint32_t minus, asif_m64_binary y,
    asif_m64_binary z) ASIF_M64_NAME(asif_m64_powf_tie);
ASIF_M64_STEP uint32_t asif_m64_powf_near(uint32_t c, uint32_t ux, uint32_t uy);
/* round.h */
ASIF_M64_STEP uint64_t asif_m64_nearest(unsigned __int128 v, int e);
/* rsqrt.h */
ASIF_M64_STEP uint64_t asif_m64_rsqrt_guess(uint64_t m, uint64_t r);
ASIF_M64_STEP uint64_t asif_m64_rsqrt_search(uint64_t m);
/* sinh.h */
ASIF_M64_STEP asif_m64_dd asif_m64_sinh_dd(double a);
/* tan.h */
ASIF_M64_STEP uint64_t asif_m64_tan_near(uint64_t u, uint64_t c);
/* tan_core.h */
ASIF_M64_STEP asif_m64_guess asif_m64_tan_guess(double x, double y, uint32_t j);
/* tan_side.h */
ASIF_M64_STEP uint32_t asif_m64_ratio_side(uint32_t flip, const uint64_t *t, uint64_t ym,
    uint32_t k, asif_m64_size n);
ASIF_M64_STEP uint32_t asif_m64_tan_side(uint64_t m, uint32_t up, uint32_t down, uint64_t ym,
    uint32_t k, asif_m64_size n);
ASIF_M64_STEP uint32_t asif_m64_tanpi_side(uint64_t m, uint32_t s, uint64_t ym, uint32_t k,
    asif_m64_size n);
ASIF_M64_STEP uint32_t asif_m64_tan_above(uint64_t m, uint32_t up, uint32_t down, uint64_t ym,
    uint32_t k);
ASIF_M64_STEP uint32_t asif_m64_tanpi_above(uint64_t m, uint32_t s, uint64_t ym, uint32_t k);
/* tanh.h */
ASIF_M64_STEP asif_m64_dd asif_m64_tanh_dd(double a);
/* tanpi.h */
ASIF_M64_STEP uint64_t asif_m64_tanpi_near(double g, uint64_t c);
ASIF_M64_STEP asif_m64_guess asif_m64_tanpi_guess(double g);
/* trig_core.h */
ASIF_M64_STEP asif_m64_dd asif_m64_sine_core(double x, double y, uint32_t j);
ASIF_M64_STEP asif_m64_guess asif_m64_sine_hard(asif_m64_dd p, int k);
ASIF_M64_STEP asif_m64_guess asif_m64_sine_round(asif_m64_dd p);
/* trig_reduce.h */
ASIF_M64_STEP asif_m64_angle asif_m64_quarter_turns(uint32_t cosine, uint64_t u);
ASIF_M64_STEP uint64_t asif_m64_trig_near(uint32_t cosine, uint64_t u, uint64_t c);
/* trig_side.h */
ASIF_M64_STEP void asif_m64_part(uint64_t *r, const uint64_t *a, asif_m64_size low,
    asif_m64_size n);
ASIF_M64_STEP void asif_m64_whole(uint64_t *r, uint64_t c, asif_m64_size n);
ASIF_M64_STEP uint32_t asif_m64_order(const uint64_t *a, const uint64_t *b, asif_m64_size n);
ASIF_M64_STEP void asif_m64_arctan(uint64_t *s, uint64_t q2, asif_m64_size terms, asif_m64_size n);
ASIF_M64_STEP void asif_m64_pi(uint64_t *p, asif_m64_size n);
ASIF_M64_STEP void asif_m64_tail(uint64_t *w, const uint64_t *q, asif_m64_size e, asif_m64_size n);
ASIF_M64_STEP void asif_m64_cos_rest(uint64_t *r, const uint64_t *t, asif_m64_size n);
ASIF_M64_STEP void asif_m64_sin_rest(uint64_t *r, const uint64_t *t, asif_m64_size n);
ASIF_M64_STEP uint32_t asif_m64_angle_side(uint32_t cosine, const uint64_t *t, uint64_t ym,
    uint32_t yk, asif_m64_size n);
ASIF_M64_STEP uint32_t asif_m64_sinpi_side(uint32_t cosine, uint64_t m, uint32_t k, uint64_t ym,
    uint32_t yk, asif_m64_size n);
ASIF_M64_STEP uint32_t asif_m64_quarter(uint64_t *t, uint64_t m, uint32_t up, uint32_t down,
    asif_m64_size n);
ASIF_M64_MANY uint32_t asif_m64_trig_side(uint32_t cosine, uint64_t m, uint32_t up, uint32_t down,
    uint64_t ym, uint32_t yk, asif_m64_size n);
ASIF_M64_MANY uint32_t asif_m64_atan2_side(uint64_t b, uint32_t kb, uint64_t a, uint32_t ka,
    uint32_t left, uint64_t ym, uint32_t yk, asif_m64_size n);
ASIF_M64_STEP uint32_t asif_m64_sinpi_above(uint32_t cosine, uint64_t m, uint32_t k, uint64_t ym,
    uint32_t yk);
ASIF_M64_STEP uint32_t asif_m64_trig_above(uint32_t cosine, uint64_t m, uint32_t up, uint32_t down,
    uint64_t ym, uint32_t yk);
ASIF_M64_MANY uint32_t asif_m64_atan2_above(uint64_t b, uint32_t kb, uint64_t a, uint32_t ka,
    uint32_t left, uint64_t ym, uint32_t yk);
/* trig_turn.h */
ASIF_M64_STEP uint64_t asif_m64_sinpi_near(uint32_t cosine, double g, uint64_t c);
ASIF_M64_STEP asif_m64_guess asif_m64_sinpi_tiny(double g);
ASIF_M64_STEP asif_m64_guess asif_m64_sinpi_guess(uint32_t cosine, double g);
/* wide.h */
ASIF_M64_STEP asif_m64_scaled asif_m64_normalize(uint64_t u);

/* The public functions. */
ASIF_M64_PUBLIC double as_if_acos_cr(double x);
ASIF_M64_PUBLIC double as_if_acosh_cr(double x);
ASIF_M64_PUBLIC double as_if_acospi_cr(double x);
ASIF_M64_PUBLIC double as_if_asin_cr(double x);
ASIF_M64_PUBLIC double as_if_asinh_cr(double x);
ASIF_M64_PUBLIC double as_if_asinpi_cr(double x);
ASIF_M64_PUBLIC double as_if_atan_cr(double x);
ASIF_M64_PUBLIC double as_if_atan2_cr(double y, double x);
ASIF_M64_PUBLIC float as_if_atan2f_cr(float y, float x);
ASIF_M64_PUBLIC double as_if_atanh_cr(double x);
ASIF_M64_PUBLIC double as_if_atanpi_cr(double x);
ASIF_M64_PUBLIC double as_if_cbrt_cr(double x);
ASIF_M64_PUBLIC double as_if_cos_cr(double x);
ASIF_M64_PUBLIC double as_if_cosh_cr(double x);
ASIF_M64_PUBLIC double as_if_cospi_cr(double x);
ASIF_M64_PUBLIC double as_if_exp_cr(double x);
ASIF_M64_PUBLIC double as_if_exp10_cr(double x);
ASIF_M64_PUBLIC double as_if_exp2_cr(double x);
ASIF_M64_PUBLIC double as_if_expm1_cr(double x);
ASIF_M64_PUBLIC double as_if_fma_cr(double x, double y, double z);
ASIF_M64_PUBLIC float as_if_fmaf_cr(float x, float y, float z);
ASIF_M64_PUBLIC double as_if_fmod_cr(double x, double y);
ASIF_M64_PUBLIC float as_if_fmodf_cr(float x, float y);
ASIF_M64_PUBLIC double as_if_hypot_cr(double x, double y);
ASIF_M64_PUBLIC float as_if_hypotf_cr(float x, float y);
ASIF_M64_PUBLIC double as_if_log_cr(double x);
ASIF_M64_PUBLIC double as_if_log10_cr(double x);
ASIF_M64_PUBLIC double as_if_log1p_cr(double x);
ASIF_M64_PUBLIC double as_if_log2_cr(double x);
ASIF_M64_PUBLIC double as_if_pow_cr(double x, double y);
ASIF_M64_PUBLIC float as_if_powf_cr(float x, float y);
ASIF_M64_PUBLIC double as_if_rsqrt_cr(double x);
ASIF_M64_PUBLIC double as_if_sin_cr(double x);
ASIF_M64_PUBLIC double as_if_sinh_cr(double x);
ASIF_M64_PUBLIC double as_if_sinpi_cr(double x);
ASIF_M64_PUBLIC double as_if_tan_cr(double x);
ASIF_M64_PUBLIC double as_if_tanh_cr(double x);
ASIF_M64_PUBLIC double as_if_tanpi_cr(double x);

#endif
