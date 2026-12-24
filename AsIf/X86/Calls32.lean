import AsIf.Machine.Config
import AsIf.X86.Image32

/-! Written by `tools/image64.py calls` from the library and from what Clang does with the
declarations in `kernels/math32_image/boundary.h`. Do not edit: the tags are in
`tools/image64_calls.py`, and a proof can use `{ f with args := .. }`.

The registers and the stack of each function of the image for x86-64 Linux. An argument of
type double or float has the tag `word` or `half` if its bits count, and else `d` or `s`. The
frame has all callees in it.

The tags are for a `Cfg` whose `float` holds for the registers 16 to 79. Without it a
function that stores the low half of such a register has to know that it is no NaN. -/

namespace AsIf.X86.Calls32

open AsIf.Machine AsIf.Machine.Sym

/-- `asif_df_add(a.hi, a.lo, b.hi, b.lo)`. -/
abbrev asif_df_add : Call :=
  X64.call Image32.asif_df_add.offset [(16, .s), (20, .s), (24, .s), (28, .s)] [(16, .s, 32),
    (20, .s, 32)] 0

/-- `asif_df_add_f(a.hi, a.lo, b)`. -/
abbrev asif_df_add_f : Call :=
  X64.call Image32.asif_df_add_f.offset [(16, .s), (20, .s), (24, .s)] [(16, .s, 32), (20, .s, 32)]
    0

/-- `asif_df_mul(a.hi, a.lo, b.hi, b.lo)`. -/
abbrev asif_df_mul : Call :=
  X64.call Image32.asif_df_mul.offset [(16, .s), (20, .s), (24, .s), (28, .s)] [(16, .s, 32),
    (20, .s, 32)] 0

/-- `asif_df_mul_f(a.hi, a.lo, b)`. -/
abbrev asif_df_mul_f : Call :=
  X64.call Image32.asif_df_mul_f.offset [(16, .s), (20, .s), (24, .s)] [(16, .s, 32), (20, .s, 32)]
    0

/-- `asif_df_div(a.hi, a.lo, b.hi, b.lo)`. -/
abbrev asif_df_div : Call :=
  X64.call Image32.asif_df_div.offset [(16, .s), (20, .s), (24, .s), (28, .s)] [(16, .s, 32),
    (20, .s, 32)] 32

/-- `asif_mc_scale_df_pow2(v.hi, v.lo, k)`. -/
abbrev asif_mc_scale_df_pow2 : Call :=
  X64.call Image32.asif_mc_scale_df_pow2.offset [(16, .half), (20, .half), (7, .half)]
    [(16, .s, 32)] 0

/-- `asif_exp2_df_core_regs(x)`. -/
abbrev asif_exp2_df_core_regs : Call :=
  X64.call Image32.asif_exp2_df_core_regs.offset [(16, .s)] [(16, .s, 32), (20, .s, 32),
    (0, .half, 32)] 32

/-- `asif_mc_payne_hanek_regs(x)`. -/
abbrev asif_mc_payne_hanek_regs : Call :=
  X64.call Image32.asif_mc_payne_hanek_regs.offset [(16, .half)] [(16, .s, 32), (20, .s, 32),
    (0, .half, 32)] 144

/-- `asif_mc_trig_reduce_regs(x)`. -/
abbrev asif_mc_trig_reduce_regs : Call :=
  X64.call Image32.asif_mc_trig_reduce_regs.offset [(16, .half)] [(16, .s, 32), (20, .s, 32),
    (0, .half, 32)] 176

/-- `asif_mc_sincos_reduced_regs(r.hi, r.lo)`. -/
abbrev asif_mc_sincos_reduced_regs : Call :=
  X64.call Image32.asif_mc_sincos_reduced_regs.offset [(16, .s), (20, .s)] [(16, .s, 32),
    (20, .s, 32), (24, .s, 32), (28, .s, 32)] 96

/-- `asif_mc_rto_add3(hi, lo, corr)`. -/
abbrev asif_mc_rto_add3 : Call :=
  X64.call Image32.asif_mc_rto_add3.offset [(16, .s), (20, .s), (24, .s)] [(16, .s, 32)] 0

/-- `asif_exp_df_scaled_regs(arg.hi, arg.lo)`. -/
abbrev asif_exp_df_scaled_regs : Call :=
  X64.call Image32.asif_exp_df_scaled_regs.offset [(16, .s), (20, .s)] [(16, .s, 32), (20, .s, 32),
    (0, .half, 32)] 32

/-- `asif_asin_poly_df(t.hi, t.lo)`. -/
abbrev asif_asin_poly_df : Call :=
  X64.call Image32.asif_asin_poly_df.offset [(16, .s), (20, .s)] [(16, .s, 32), (20, .s, 32)] 16

/-- `asif_sqrt_df(z)`. -/
abbrev asif_sqrt_df : Call :=
  X64.call Image32.asif_sqrt_df.offset [(16, .s)] [(16, .s, 32), (20, .s, 32)] 0

/-- `asif_log_df(y.hi, y.lo, e_extra)`. -/
abbrev asif_log_df : Call :=
  X64.call Image32.asif_log_df.offset [(16, .half), (20, .s), (7, .half)] [(16, .s, 32),
    (20, .s, 32)] 48

/-- `asif_sqrt_df2(z.hi, z.lo)`. -/
abbrev asif_sqrt_df2 : Call :=
  X64.call Image32.asif_sqrt_df2.offset [(16, .s), (20, .s)] [(16, .s, 32), (20, .s, 32)] 0

/-- `asif_mc_log2_df(y.hi, y.lo)`. -/
abbrev asif_mc_log2_df : Call :=
  X64.call Image32.asif_mc_log2_df.offset [(16, .half), (20, .s)] [(16, .s, 32), (20, .s, 32)] 32

/-- `asif_eval_erf_pos_df(y)`. OPEN: a loop, so only a part of the paths is tested. -/
abbrev asif_eval_erf_pos_df : Call :=
  X64.call Image32.asif_eval_erf_pos_df.offset [(16, .s)] [(16, .s, 32), (20, .s, 32)] 64

/-- `asif_eval_erfcx_pos_df(y)`. OPEN: a loop, so only a part of the paths is tested. -/
abbrev asif_eval_erfcx_pos_df : Call :=
  X64.call Image32.asif_eval_erfcx_pos_df.offset [(16, .s)] [(16, .s, 32), (20, .s, 32)] 96

/-- `asif_erfcinv_guess(mq, eq)`. -/
abbrev asif_erfcinv_guess : Call :=
  X64.call Image32.asif_erfcinv_guess.offset [(16, .half), (7, .half)] [(16, .s, 32)] 64

/-- `asif_erfcinv_tail_df(mq, eq)`. -/
abbrev asif_erfcinv_tail_df : Call :=
  X64.call Image32.asif_erfcinv_tail_df.offset [(16, .half), (7, .half)] [(16, .s, 32),
    (20, .s, 32)] 144

/-- `asif_erfinv_central_df(fx_df.hi, fx_df.lo)`. -/
abbrev asif_erfinv_central_df : Call :=
  X64.call Image32.asif_erfinv_central_df.offset [(16, .s), (20, .s)] [(16, .s, 32), (20, .s, 32)]
    96

/-- `asif_tgamma_25_df(t.hi, t.lo)`. OPEN: a loop, so only a part of the paths is tested. -/
abbrev asif_tgamma_25_df : Call :=
  X64.call Image32.asif_tgamma_25_df.offset [(16, .s), (20, .s)] [(16, .s, 32), (20, .s, 32)] 48

/-- `asif_tgamma_pos_df_regs(y.hi, y.lo)`. OPEN: a loop, so only a part of the paths is tested. -/
abbrev asif_tgamma_pos_df_regs : Call :=
  X64.call Image32.asif_tgamma_pos_df_regs.offset [(16, .s), (20, .s)] [(16, .s, 32), (20, .s, 32),
    (0, .half, 32)] 112

/-- `asif_tgamma_sinpi_half_df(r)`. -/
abbrev asif_tgamma_sinpi_half_df : Call :=
  X64.call Image32.asif_tgamma_sinpi_half_df.offset [(16, .s)] [(16, .s, 32), (20, .s, 32)] 48

/-- `asif_lgamma_log_df_pos(x.hi, x.lo)`. -/
abbrev asif_lgamma_log_df_pos : Call :=
  X64.call Image32.asif_lgamma_log_df_pos.offset [(16, .half), (20, .s)] [(16, .s, 32),
    (20, .s, 32)] 48

/-- `asif_lgamma_sinpi_half_df(r)`. -/
abbrev asif_lgamma_sinpi_half_df : Call :=
  X64.call Image32.asif_lgamma_sinpi_half_df.offset [(16, .s)] [(16, .s, 32), (20, .s, 32)] 112

/-- `asif_lgamma_2_div_t(t.hi, t.lo)`. OPEN: a loop, so only a part of the paths is tested. -/
abbrev asif_lgamma_2_div_t : Call :=
  X64.call Image32.asif_lgamma_2_div_t.offset [(16, .s), (20, .s)] [(16, .s, 32), (20, .s, 32)] 48

/-- `asif_lgamma_log1p_df(t.hi, t.lo)`. -/
abbrev asif_lgamma_log1p_df : Call :=
  X64.call Image32.asif_lgamma_log1p_df.offset [(16, .s), (20, .s)] [(16, .s, 32), (20, .s, 32)] 96

/-- `asif_lgamma_pos_df(y.hi, y.lo)`. OPEN: a loop, so only a part of the paths is tested. -/
abbrev asif_lgamma_pos_df : Call :=
  X64.call Image32.asif_lgamma_pos_df.offset [(16, .half), (20, .s)] [(16, .s, 32), (20, .s, 32)]
    208

/-- `asif_bessel_eval_df_poly(hi, lo, n, x.hi, x.lo)`. It reads `n` words of 32 bits from `hi` on
and from `lo` on. OPEN: a loop, so only a part of the paths is tested. -/
abbrev asif_bessel_eval_df_poly : Call :=
  X64.call Image32.asif_bessel_eval_df_poly.offset [(7, .word), (6, .word), (2, .half), (16, .s),
    (20, .s)] [(16, .s, 32), (20, .s, 32)] 48

/-- `asif_bessel_payne_hanek_regs(x)`. -/
abbrev asif_bessel_payne_hanek_regs : Call :=
  X64.call Image32.asif_bessel_payne_hanek_regs.offset [(16, .half)] [(16, .s, 32), (20, .s, 32),
    (0, .half, 32)] 128

/-- `asif_bessel_inv_sqrt_norm(xm)`. -/
abbrev asif_bessel_inv_sqrt_norm : Call :=
  X64.call Image32.asif_bessel_inv_sqrt_norm.offset [(16, .s)] [(16, .s, 32), (20, .s, 32)] 16

/-- `asif_ibessel_eval_df(hi, lo, deg, u.hi, u.lo)`. It reads `deg + 1` words of 32 bits from `hi`
on and from `lo` on. OPEN: a loop, so only a part of the paths is tested. -/
abbrev asif_ibessel_eval_df : Call :=
  X64.call Image32.asif_ibessel_eval_df.offset [(7, .word), (6, .word), (2, .half), (16, .s),
    (20, .s)] [(16, .s, 32), (20, .s, 32)] 48

/-- `asif_digamma_ge1_df(x.hi, x.lo)`. -/
abbrev asif_digamma_ge1_df : Call :=
  X64.call Image32.asif_digamma_ge1_df.offset [(16, .half), (20, .s)] [(16, .s, 32), (20, .s, 32)]
    80

/-- `asif_digamma_pos_df(x.hi, x.lo)`. -/
abbrev asif_digamma_pos_df : Call :=
  X64.call Image32.asif_digamma_pos_df.offset [(16, .half), (20, .s)] [(16, .s, 32), (20, .s, 32)]
    112

/-- `asif_trigamma_ge1_df(x.hi, x.lo)`. OPEN: a loop, so only a part of the paths is tested. -/
abbrev asif_trigamma_ge1_df : Call :=
  X64.call Image32.asif_trigamma_ge1_df.offset [(16, .s), (20, .s)] [(16, .s, 32), (20, .s, 32)] 80

/-- `asif_trigamma_pos_df(x.hi, x.lo)`. -/
abbrev asif_trigamma_pos_df : Call :=
  X64.call Image32.asif_trigamma_pos_df.offset [(16, .s), (20, .s)] [(16, .s, 32), (20, .s, 32)]
    112

/-- `asif_mc_trigamma_tail(ux, q)`. -/
abbrev asif_mc_trigamma_tail : Call :=
  X64.call Image32.asif_mc_trigamma_tail.offset [(7, .half), (16, .half)] [(16, .s, 32)] 0

/-- `asif_mc_e1e_tail(ux, q)`. -/
abbrev asif_mc_e1e_tail : Call :=
  X64.call Image32.asif_mc_e1e_tail.offset [(7, .half), (16, .half)] [(16, .s, 32)] 0

/-- `asif_mc_dawson_tail(ax, q)`. -/
abbrev asif_mc_dawson_tail : Call :=
  X64.call Image32.asif_mc_dawson_tail.offset [(7, .half), (16, .half)] [(16, .s, 32)] 0

/-- `asif_e1_le_df(x)`. -/
abbrev asif_e1_le_df : Call :=
  X64.call Image32.asif_e1_le_df.offset [(16, .half)] [(16, .s, 32), (20, .s, 32)] 128

/-- `asif_e1e_gt_df(x)`. OPEN: a loop, so only a part of the paths is tested. -/
abbrev asif_e1e_gt_df : Call :=
  X64.call Image32.asif_e1e_gt_df.offset [(16, .s)] [(16, .s, 32), (20, .s, 32)] 64

/-- `asif_selu_mul3_rto(c0, c1, c2, x)`. -/
abbrev asif_selu_mul3_rto : Call :=
  X64.call Image32.asif_selu_mul3_rto.offset [(16, .s), (20, .s), (24, .s), (28, .s)]
    [(16, .s, 32)] 16

/-- `asif_rsqrt_df_pos(y.hi, y.lo)`. -/
abbrev asif_rsqrt_df_pos : Call :=
  X64.call Image32.asif_rsqrt_df_pos.offset [(16, .s), (20, .s)] [(16, .s, 32), (20, .s, 32)] 32

/-- `asif_dawsn_eval_df_poly(c, deg, t.hi, t.lo)`. It reads `deg + 1` pairs of words of 32 bits
from `c` on. OPEN: a loop, so only a part of the paths is tested. -/
abbrev asif_dawsn_eval_df_poly : Call :=
  X64.call Image32.asif_dawsn_eval_df_poly.offset [(7, .word), (6, .half), (16, .s), (20, .s)]
    [(16, .s, 32), (20, .s, 32)] 32

/-- `asif_atan_pos_df(fx)`. -/
abbrev asif_atan_pos_df : Call :=
  X64.call Image32.asif_atan_pos_df.offset [(16, .s)] [(16, .s, 32), (20, .s, 32)] 112

/-- `as_if_exp2f_cr(x)`. -/
abbrev as_if_exp2f_cr : Call :=
  X64.call Image32.as_if_exp2f_cr.offset [(16, .half)] [(16, .s, 32)] 48

/-- `as_if_log2f_cr(x)`. -/
abbrev as_if_log2f_cr : Call :=
  X64.call Image32.as_if_log2f_cr.offset [(16, .half)] [(16, .s, 32)] 32

/-- `as_if_sinf_cr(x)`. -/
abbrev as_if_sinf_cr : Call :=
  X64.call Image32.as_if_sinf_cr.offset [(16, .half)] [(16, .s, 32)] 208

/-- `as_if_cosf_cr(x)`. -/
abbrev as_if_cosf_cr : Call :=
  X64.call Image32.as_if_cosf_cr.offset [(16, .half)] [(16, .s, 32)] 192

/-- `as_if_sincosf_cr(x, out_s, out_c)`. OPEN: it writes 4 bytes at `out_s` and 4 bytes at `out_c`,
which are results that no `Call` can give, so `Exit.returns` is false. -/
abbrev as_if_sincosf_cr : Call :=
  X64.call Image32.as_if_sincosf_cr.offset [(16, .half), (7, .word), (6, .word)] [] 240

/-- `as_if_tanhf_cr(x)`. -/
abbrev as_if_tanhf_cr : Call :=
  X64.call Image32.as_if_tanhf_cr.offset [(16, .half)] [(16, .s, 32)] 112

/-- `as_if_erff_cr(x)`. OPEN: a loop, so only a part of the paths is tested. -/
abbrev as_if_erff_cr : Call :=
  X64.call Image32.as_if_erff_cr.offset [(16, .half)] [(16, .s, 32)] 96

/-- `as_if_sigmoidf_cr(x)`. -/
abbrev as_if_sigmoidf_cr : Call :=
  X64.call Image32.as_if_sigmoidf_cr.offset [(16, .half)] [(16, .s, 32)] 96

/-- `as_if_siluf_cr(x)`. -/
abbrev as_if_siluf_cr : Call :=
  X64.call Image32.as_if_siluf_cr.offset [(16, .half)] [(16, .s, 32)] 96

/-- `as_if_geluf_cr(x)`. OPEN: a loop, so only a part of the paths is tested. -/
abbrev as_if_geluf_cr : Call :=
  X64.call Image32.as_if_geluf_cr.offset [(16, .half)] [(16, .s, 32)] 144

/-- `as_if_expf_cr(x)`. -/
abbrev as_if_expf_cr : Call :=
  X64.call Image32.as_if_expf_cr.offset [(16, .half)] [(16, .s, 32)] 48

/-- `as_if_logf_cr(x)`. -/
abbrev as_if_logf_cr : Call :=
  X64.call Image32.as_if_logf_cr.offset [(16, .half)] [(16, .s, 32)] 48

/-- `as_if_atanf_cr(x)`. -/
abbrev as_if_atanf_cr : Call :=
  X64.call Image32.as_if_atanf_cr.offset [(16, .half)] [(16, .s, 32)] 128

/-- `as_if_asinf_cr(x)`. -/
abbrev as_if_asinf_cr : Call :=
  X64.call Image32.as_if_asinf_cr.offset [(16, .half)] [(16, .s, 32)] 80

/-- `as_if_acosf_cr(x)`. -/
abbrev as_if_acosf_cr : Call :=
  X64.call Image32.as_if_acosf_cr.offset [(16, .half)] [(16, .s, 32)] 80

/-- `as_if_sinhf_cr(x)`. -/
abbrev as_if_sinhf_cr : Call :=
  X64.call Image32.as_if_sinhf_cr.offset [(16, .half)] [(16, .s, 32)] 112

/-- `as_if_coshf_cr(x)`. -/
abbrev as_if_coshf_cr : Call :=
  X64.call Image32.as_if_coshf_cr.offset [(16, .half)] [(16, .s, 32)] 96

/-- `as_if_asinhf_cr(x)`. -/
abbrev as_if_asinhf_cr : Call :=
  X64.call Image32.as_if_asinhf_cr.offset [(16, .half)] [(16, .s, 32)] 128

/-- `as_if_atanhf_cr(x)`. -/
abbrev as_if_atanhf_cr : Call :=
  X64.call Image32.as_if_atanhf_cr.offset [(16, .half)] [(16, .s, 32)] 112

/-- `as_if_expm1f_cr(x)`. -/
abbrev as_if_expm1f_cr : Call :=
  X64.call Image32.as_if_expm1f_cr.offset [(16, .half)] [(16, .s, 32)] 64

/-- `as_if_log1pf_cr(x)`. -/
abbrev as_if_log1pf_cr : Call :=
  X64.call Image32.as_if_log1pf_cr.offset [(16, .half)] [(16, .s, 32)] 80

/-- `as_if_exp10f_cr(x)`. -/
abbrev as_if_exp10f_cr : Call :=
  X64.call Image32.as_if_exp10f_cr.offset [(16, .half)] [(16, .s, 32)] 48

/-- `as_if_log10f_cr(x)`. -/
abbrev as_if_log10f_cr : Call :=
  X64.call Image32.as_if_log10f_cr.offset [(16, .half)] [(16, .s, 32)] 32

/-- `as_if_acoshf_cr(x)`. -/
abbrev as_if_acoshf_cr : Call :=
  X64.call Image32.as_if_acoshf_cr.offset [(16, .half)] [(16, .s, 32)] 80

/-- `as_if_tanf_cr(x)`. -/
abbrev as_if_tanf_cr : Call :=
  X64.call Image32.as_if_tanf_cr.offset [(16, .half)] [(16, .s, 32)] 208

/-- `as_if_erfcf_cr(x)`. OPEN: a loop, so only a part of the paths is tested. -/
abbrev as_if_erfcf_cr : Call :=
  X64.call Image32.as_if_erfcf_cr.offset [(16, .half)] [(16, .s, 32)] 144

/-- `as_if_sinpif_cr(x)`. -/
abbrev as_if_sinpif_cr : Call :=
  X64.call Image32.as_if_sinpif_cr.offset [(16, .half)] [(16, .s, 32)] 128

/-- `as_if_cospif_cr(x)`. -/
abbrev as_if_cospif_cr : Call :=
  X64.call Image32.as_if_cospif_cr.offset [(16, .half)] [(16, .s, 32)] 112

/-- `as_if_tanpif_cr(x)`. -/
abbrev as_if_tanpif_cr : Call :=
  X64.call Image32.as_if_tanpif_cr.offset [(16, .half)] [(16, .s, 32)] 128

/-- `as_if_cbrtf_cr(x)`. -/
abbrev as_if_cbrtf_cr : Call :=
  X64.call Image32.as_if_cbrtf_cr.offset [(16, .half)] [(16, .s, 32)] 0

/-- `as_if_rsqrtf_cr(x)`. -/
abbrev as_if_rsqrtf_cr : Call :=
  X64.call Image32.as_if_rsqrtf_cr.offset [(16, .half)] [(16, .s, 32)] 0

/-- `as_if_exp2m1f_cr(x)`. -/
abbrev as_if_exp2m1f_cr : Call :=
  X64.call Image32.as_if_exp2m1f_cr.offset [(16, .half)] [(16, .s, 32)] 48

/-- `as_if_log2p1f_cr(x)`. -/
abbrev as_if_log2p1f_cr : Call :=
  X64.call Image32.as_if_log2p1f_cr.offset [(16, .half)] [(16, .s, 32)] 80

/-- `as_if_exp10m1f_cr(x)`. -/
abbrev as_if_exp10m1f_cr : Call :=
  X64.call Image32.as_if_exp10m1f_cr.offset [(16, .half)] [(16, .s, 32)] 48

/-- `as_if_log10p1f_cr(x)`. -/
abbrev as_if_log10p1f_cr : Call :=
  X64.call Image32.as_if_log10p1f_cr.offset [(16, .half)] [(16, .s, 32)] 80

/-- `as_if_asinpif_cr(x)`. -/
abbrev as_if_asinpif_cr : Call :=
  X64.call Image32.as_if_asinpif_cr.offset [(16, .half)] [(16, .s, 32)] 96

/-- `as_if_acospif_cr(x)`. -/
abbrev as_if_acospif_cr : Call :=
  X64.call Image32.as_if_acospif_cr.offset [(16, .half)] [(16, .s, 32)] 80

/-- `as_if_atanpif_cr(x)`. -/
abbrev as_if_atanpif_cr : Call :=
  X64.call Image32.as_if_atanpif_cr.offset [(16, .half)] [(16, .s, 32)] 128

/-- `as_if_softplusf_cr(x)`. -/
abbrev as_if_softplusf_cr : Call :=
  X64.call Image32.as_if_softplusf_cr.offset [(16, .half)] [(16, .s, 32)] 96

/-- `as_if_logsigmoidf_cr(x)`. -/
abbrev as_if_logsigmoidf_cr : Call :=
  X64.call Image32.as_if_logsigmoidf_cr.offset [(16, .half)] [(16, .s, 32)] 112

/-- `as_if_mishf_cr(x)`. -/
abbrev as_if_mishf_cr : Call :=
  X64.call Image32.as_if_mishf_cr.offset [(16, .half)] [(16, .s, 32)] 112

/-- `as_if_normcdff_cr(x)`. OPEN: a loop, so only a part of the paths is tested. -/
abbrev as_if_normcdff_cr : Call :=
  X64.call Image32.as_if_normcdff_cr.offset [(16, .half)] [(16, .s, 32)] 128

/-- `as_if_erfcxf_cr(x)`. OPEN: a loop, so only a part of the paths is tested. -/
abbrev as_if_erfcxf_cr : Call :=
  X64.call Image32.as_if_erfcxf_cr.offset [(16, .half)] [(16, .s, 32)] 192

/-- `as_if_erfinvf_cr(x)`. -/
abbrev as_if_erfinvf_cr : Call :=
  X64.call Image32.as_if_erfinvf_cr.offset [(16, .half)] [(16, .s, 32)] 208

/-- `as_if_normcdfinvf_cr(p)`. -/
abbrev as_if_normcdfinvf_cr : Call :=
  X64.call Image32.as_if_normcdfinvf_cr.offset [(16, .half)] [(16, .s, 32)] 176

/-- `as_if_rcbrtf_cr(x)`. -/
abbrev as_if_rcbrtf_cr : Call :=
  X64.call Image32.as_if_rcbrtf_cr.offset [(16, .half)] [(16, .s, 32)] 48

/-- `as_if_erfcinvf_cr(x)`. -/
abbrev as_if_erfcinvf_cr : Call :=
  X64.call Image32.as_if_erfcinvf_cr.offset [(16, .half)] [(16, .s, 32)] 176

/-- `as_if_tgammaf_cr(x)`. -/
abbrev as_if_tgammaf_cr : Call :=
  X64.call Image32.as_if_tgammaf_cr.offset [(16, .half)] [(16, .s, 32)] 208

/-- `as_if_lgammaf_cr(x)`. -/
abbrev as_if_lgammaf_cr : Call :=
  X64.call Image32.as_if_lgammaf_cr.offset [(16, .half)] [(16, .s, 32)] 320

/-- `as_if_j0f_cr(x)`. -/
abbrev as_if_j0f_cr : Call :=
  X64.call Image32.as_if_j0f_cr.offset [(16, .half)] [(16, .s, 32)] 272

/-- `as_if_j1f_cr(x)`. -/
abbrev as_if_j1f_cr : Call :=
  X64.call Image32.as_if_j1f_cr.offset [(16, .half)] [(16, .s, 32)] 288

/-- `as_if_y0f_cr(x)`. -/
abbrev as_if_y0f_cr : Call :=
  X64.call Image32.as_if_y0f_cr.offset [(16, .half)] [(16, .s, 32)] 256

/-- `as_if_y1f_cr(x)`. -/
abbrev as_if_y1f_cr : Call :=
  X64.call Image32.as_if_y1f_cr.offset [(16, .half)] [(16, .s, 32)] 304

/-- `as_if_i0f_cr(x)`. -/
abbrev as_if_i0f_cr : Call :=
  X64.call Image32.as_if_i0f_cr.offset [(16, .half)] [(16, .s, 32)] 112

/-- `as_if_i1f_cr(x)`. -/
abbrev as_if_i1f_cr : Call :=
  X64.call Image32.as_if_i1f_cr.offset [(16, .half)] [(16, .s, 32)] 112

/-- `as_if_i0ef_cr(x)`. -/
abbrev as_if_i0ef_cr : Call :=
  X64.call Image32.as_if_i0ef_cr.offset [(16, .half)] [(16, .s, 32)] 112

/-- `as_if_i1ef_cr(x)`. -/
abbrev as_if_i1ef_cr : Call :=
  X64.call Image32.as_if_i1ef_cr.offset [(16, .half)] [(16, .s, 32)] 128

/-- `as_if_k0f_cr(x)`. -/
abbrev as_if_k0f_cr : Call :=
  X64.call Image32.as_if_k0f_cr.offset [(16, .half)] [(16, .s, 32)] 144

/-- `as_if_k1f_cr(x)`. -/
abbrev as_if_k1f_cr : Call :=
  X64.call Image32.as_if_k1f_cr.offset [(16, .half)] [(16, .s, 32)] 160

/-- `as_if_k0ef_cr(x)`. -/
abbrev as_if_k0ef_cr : Call :=
  X64.call Image32.as_if_k0ef_cr.offset [(16, .half)] [(16, .s, 32)] 144

/-- `as_if_k1ef_cr(x)`. -/
abbrev as_if_k1ef_cr : Call :=
  X64.call Image32.as_if_k1ef_cr.offset [(16, .half)] [(16, .s, 32)] 112

/-- `as_if_sincf_cr(x)`. -/
abbrev as_if_sincf_cr : Call :=
  X64.call Image32.as_if_sincf_cr.offset [(16, .half)] [(16, .s, 32)] 192

/-- `as_if_logitf_cr(x)`. -/
abbrev as_if_logitf_cr : Call :=
  X64.call Image32.as_if_logitf_cr.offset [(16, .half)] [(16, .s, 32)] 176

/-- `as_if_log1mexpf_cr(x)`. -/
abbrev as_if_log1mexpf_cr : Call :=
  X64.call Image32.as_if_log1mexpf_cr.offset [(16, .half)] [(16, .s, 32)] 160

/-- `as_if_digammaf_cr(x)`. -/
abbrev as_if_digammaf_cr : Call :=
  X64.call Image32.as_if_digammaf_cr.offset [(16, .half)] [(16, .s, 32)] 208

/-- `as_if_trigammaf_cr(x)`. -/
abbrev as_if_trigammaf_cr : Call :=
  X64.call Image32.as_if_trigammaf_cr.offset [(16, .half)] [(16, .s, 32)] 176

/-- `as_if_logndtrf_cr(x)`. -/
abbrev as_if_logndtrf_cr : Call :=
  X64.call Image32.as_if_logndtrf_cr.offset [(16, .half)] [(16, .s, 32)] 160

/-- `as_if_exprelf_cr(x)`. -/
abbrev as_if_exprelf_cr : Call :=
  X64.call Image32.as_if_exprelf_cr.offset [(16, .half)] [(16, .s, 32)] 64

/-- `as_if_logerfcf_cr(x)`. -/
abbrev as_if_logerfcf_cr : Call :=
  X64.call Image32.as_if_logerfcf_cr.offset [(16, .half)] [(16, .s, 32)] 176

/-- `as_if_lambert_w0f_cr(x)`. OPEN: a loop, so only a part of the paths is tested. -/
abbrev as_if_lambert_w0f_cr : Call :=
  X64.call Image32.as_if_lambert_w0f_cr.offset [(16, .half)] [(16, .s, 32)] 112

/-- `as_if_cloglogf_cr(x)`. -/
abbrev as_if_cloglogf_cr : Call :=
  X64.call Image32.as_if_cloglogf_cr.offset [(16, .half)] [(16, .s, 32)] 128

/-- `as_if_invcloglogf_cr(x)`. -/
abbrev as_if_invcloglogf_cr : Call :=
  X64.call Image32.as_if_invcloglogf_cr.offset [(16, .half)] [(16, .s, 32)] 96

/-- `as_if_softsignf_cr(x)`. -/
abbrev as_if_softsignf_cr : Call :=
  X64.call Image32.as_if_softsignf_cr.offset [(16, .half)] [(16, .s, 32)] 48

/-- `as_if_e1f_cr(x)`. -/
abbrev as_if_e1f_cr : Call :=
  X64.call Image32.as_if_e1f_cr.offset [(16, .half)] [(16, .s, 32)] 176

/-- `as_if_e1ef_cr(x)`. -/
abbrev as_if_e1ef_cr : Call :=
  X64.call Image32.as_if_e1ef_cr.offset [(16, .half)] [(16, .s, 32)] 160

/-- `as_if_eluf_cr(x)`. -/
abbrev as_if_eluf_cr : Call :=
  X64.call Image32.as_if_eluf_cr.offset [(16, .half)] [(16, .s, 32)] 80

/-- `as_if_seluf_cr(x)`. -/
abbrev as_if_seluf_cr : Call :=
  X64.call Image32.as_if_seluf_cr.offset [(16, .half)] [(16, .s, 32)] 64

/-- `as_if_invsoftplusf_cr(x)`. -/
abbrev as_if_invsoftplusf_cr : Call :=
  X64.call Image32.as_if_invsoftplusf_cr.offset [(16, .half)] [(16, .s, 32)] 128

/-- `as_if_exp_neg_sqf_cr(x)`. -/
abbrev as_if_exp_neg_sqf_cr : Call :=
  X64.call Image32.as_if_exp_neg_sqf_cr.offset [(16, .half)] [(16, .s, 32)] 48

/-- `as_if_gelu_tanhf_cr(x)`. -/
abbrev as_if_gelu_tanhf_cr : Call :=
  X64.call Image32.as_if_gelu_tanhf_cr.offset [(16, .half)] [(16, .s, 32)] 64

/-- `as_if_logcoshf_cr(x)`. -/
abbrev as_if_logcoshf_cr : Call :=
  X64.call Image32.as_if_logcoshf_cr.offset [(16, .half)] [(16, .s, 32)] 160

/-- `as_if_dawsnf_cr(x)`. -/
abbrev as_if_dawsnf_cr : Call :=
  X64.call Image32.as_if_dawsnf_cr.offset [(16, .half)] [(16, .s, 32)] 112

/-- `as_if_rsqrt1pf_cr(x)`. -/
abbrev as_if_rsqrt1pf_cr : Call :=
  X64.call Image32.as_if_rsqrt1pf_cr.offset [(16, .half)] [(16, .s, 32)] 48

/-- `as_if_sqrt1pm1f_cr(x)`. -/
abbrev as_if_sqrt1pm1f_cr : Call :=
  X64.call Image32.as_if_sqrt1pm1f_cr.offset [(16, .half)] [(16, .s, 32)] 64

/-- `as_if_hypot1f_cr(x)`. -/
abbrev as_if_hypot1f_cr : Call :=
  X64.call Image32.as_if_hypot1f_cr.offset [(16, .half)] [(16, .s, 32)] 16

/-- `as_if_log1p_div_xf_cr(x)`. -/
abbrev as_if_log1p_div_xf_cr : Call :=
  X64.call Image32.as_if_log1p_div_xf_cr.offset [(16, .half)] [(16, .s, 32)] 96

/-- `as_if_tanh_over_xf_cr(x)`. -/
abbrev as_if_tanh_over_xf_cr : Call :=
  X64.call Image32.as_if_tanh_over_xf_cr.offset [(16, .half)] [(16, .s, 32)] 128

/-- `as_if_atan_over_xf_cr(x)`. -/
abbrev as_if_atan_over_xf_cr : Call :=
  X64.call Image32.as_if_atan_over_xf_cr.offset [(16, .half)] [(16, .s, 32)] 160

/-- `as_if_sinh_over_xf_cr(x)`. -/
abbrev as_if_sinh_over_xf_cr : Call :=
  X64.call Image32.as_if_sinh_over_xf_cr.offset [(16, .half)] [(16, .s, 32)] 96

/-- `as_if_sigmoid_derivf_cr(x)`. -/
abbrev as_if_sigmoid_derivf_cr : Call :=
  X64.call Image32.as_if_sigmoid_derivf_cr.offset [(16, .half)] [(16, .s, 32)] 80

/-- `as_if_tanh_derivf_cr(x)`. -/
abbrev as_if_tanh_derivf_cr : Call :=
  X64.call Image32.as_if_tanh_derivf_cr.offset [(16, .half)] [(16, .s, 32)] 80

/-- `as_if_coshm1f_cr(x)`. -/
abbrev as_if_coshm1f_cr : Call :=
  X64.call Image32.as_if_coshm1f_cr.offset [(16, .half)] [(16, .s, 32)] 80

/-- `as_if_lorentz_gammaf_cr(x)`. -/
abbrev as_if_lorentz_gammaf_cr : Call :=
  X64.call Image32.as_if_lorentz_gammaf_cr.offset [(16, .half)] [(16, .s, 32)] 48

/-- `as_if_norm_pdf_f_cr(x)`. -/
abbrev as_if_norm_pdf_f_cr : Call :=
  X64.call Image32.as_if_norm_pdf_f_cr.offset [(16, .half)] [(16, .s, 32)] 48

/-- `as_if_log_norm_pdf_f_cr(x)`. -/
abbrev as_if_log_norm_pdf_f_cr : Call :=
  X64.call Image32.as_if_log_norm_pdf_f_cr.offset [(16, .half)] [(16, .s, 32)] 16

/-- `as_if_cauchy_cdff_cr(x)`. -/
abbrev as_if_cauchy_cdff_cr : Call :=
  X64.call Image32.as_if_cauchy_cdff_cr.offset [(16, .half)] [(16, .s, 32)] 160

/-- `as_if_cauchy_pdff_cr(x)`. -/
abbrev as_if_cauchy_pdff_cr : Call :=
  X64.call Image32.as_if_cauchy_pdff_cr.offset [(16, .half)] [(16, .s, 32)] 16

/-- `as_if_log_cauchy_pdff_cr(x)`. -/
abbrev as_if_log_cauchy_pdff_cr : Call :=
  X64.call Image32.as_if_log_cauchy_pdff_cr.offset [(16, .half)] [(16, .s, 32)] 64

/-- `as_if_laplace_cdff_cr(x)`. -/
abbrev as_if_laplace_cdff_cr : Call :=
  X64.call Image32.as_if_laplace_cdff_cr.offset [(16, .half)] [(16, .s, 32)] 48

/-- `as_if_gumbel_cdff_cr(x)`. -/
abbrev as_if_gumbel_cdff_cr : Call :=
  X64.call Image32.as_if_gumbel_cdff_cr.offset [(16, .half)] [(16, .s, 32)] 48

/-- `as_if_sechf_cr(x)`. -/
abbrev as_if_sechf_cr : Call :=
  X64.call Image32.as_if_sechf_cr.offset [(16, .half)] [(16, .s, 32)] 80

end AsIf.X86.Calls32
