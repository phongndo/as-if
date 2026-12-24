import AsIf.Machine.Link32
import AsIf.X86.Calls32
import AsIf.AArch64.Calls32
import AsIf.MathCore.Source
import AsIf.Machine.Math32.Span

/-!
The contracts of the functions of the binary32 library. A result and an argument are words of 32
bits, and a pair of floats is two of them. `C.f c` says that the call `c` returns what `f` of
AsIf/MathCore/Source.lean gives.
-/

namespace AsIf.Machine.Math32

open AsIf.MathCore Sym

/-- `asif_mc_scale_df_pow2` for floats that are perhaps a NaN: any NaN gives the same result. -/
abbrev scaleCallX64 : Call :=
  { X86.Calls32.asif_mc_scale_df_pow2 with args := [(16, .s), (20, .s), (7, .half)] }

@[inherit_doc scaleCallX64]
abbrev scaleCallA64 : Call :=
  { AArch64.Calls32.asif_mc_scale_df_pow2 with args := [(32, .s), (34, .s), (0, .half)] }

/-- `asif_lgamma_log_df_pos` for a first float that is perhaps a NaN. -/
abbrev logCallX64 : Call :=
  { X86.Calls32.asif_lgamma_log_df_pos with args := [(16, .s), (20, .s)] }

@[inherit_doc logCallX64]
abbrev logCallA64 : Call :=
  { AArch64.Calls32.asif_lgamma_log_df_pos with args := [(32, .s), (34, .s)] }

namespace C

def as_if_exp2f_cr := unary MathCore.as_if_exp2f_cr
def as_if_log2f_cr := unary MathCore.as_if_log2f_cr
def as_if_sinf_cr := unary MathCore.as_if_sinf_cr
def as_if_cosf_cr := unary MathCore.as_if_cosf_cr
def as_if_tanhf_cr := unary MathCore.as_if_tanhf_cr
def as_if_erff_cr := unary MathCore.as_if_erff_cr
def as_if_sigmoidf_cr := unary MathCore.as_if_sigmoidf_cr
def as_if_siluf_cr := unary MathCore.as_if_siluf_cr
def as_if_geluf_cr := unary MathCore.as_if_geluf_cr
def as_if_expf_cr := unary MathCore.as_if_expf_cr
def as_if_logf_cr := unary MathCore.as_if_logf_cr
def as_if_atanf_cr := unary MathCore.as_if_atanf_cr
def as_if_asinf_cr := unary MathCore.as_if_asinf_cr
def as_if_acosf_cr := unary MathCore.as_if_acosf_cr
def as_if_sinhf_cr := unary MathCore.as_if_sinhf_cr
def as_if_coshf_cr := unary MathCore.as_if_coshf_cr
def as_if_asinhf_cr := unary MathCore.as_if_asinhf_cr
def as_if_atanhf_cr := unary MathCore.as_if_atanhf_cr
def as_if_expm1f_cr := unary MathCore.as_if_expm1f_cr
def as_if_log1pf_cr := unary MathCore.as_if_log1pf_cr
def as_if_exp10f_cr := unary MathCore.as_if_exp10f_cr
def as_if_log10f_cr := unary MathCore.as_if_log10f_cr
def as_if_acoshf_cr := unary MathCore.as_if_acoshf_cr
def as_if_tanf_cr := unary MathCore.as_if_tanf_cr
def as_if_erfcf_cr := unary MathCore.as_if_erfcf_cr
def as_if_sinpif_cr := unary MathCore.as_if_sinpif_cr
def as_if_cospif_cr := unary MathCore.as_if_cospif_cr
def as_if_tanpif_cr := unary MathCore.as_if_tanpif_cr
def as_if_cbrtf_cr := unary MathCore.as_if_cbrtf_cr
def as_if_rsqrtf_cr := unary MathCore.as_if_rsqrtf_cr
def as_if_exp2m1f_cr := unary MathCore.as_if_exp2m1f_cr
def as_if_log2p1f_cr := unary MathCore.as_if_log2p1f_cr
def as_if_exp10m1f_cr := unary MathCore.as_if_exp10m1f_cr
def as_if_log10p1f_cr := unary MathCore.as_if_log10p1f_cr
def as_if_asinpif_cr := unary MathCore.as_if_asinpif_cr
def as_if_acospif_cr := unary MathCore.as_if_acospif_cr
def as_if_atanpif_cr := unary MathCore.as_if_atanpif_cr
def as_if_softplusf_cr := unary MathCore.as_if_softplusf_cr
def as_if_logsigmoidf_cr := unary MathCore.as_if_logsigmoidf_cr
def as_if_mishf_cr := unary MathCore.as_if_mishf_cr
def as_if_normcdff_cr := unary MathCore.as_if_normcdff_cr
def as_if_erfcxf_cr := unary MathCore.as_if_erfcxf_cr
def as_if_erfinvf_cr := unary MathCore.as_if_erfinvf_cr
def as_if_normcdfinvf_cr := unary MathCore.as_if_normcdfinvf_cr
def as_if_rcbrtf_cr := unary MathCore.as_if_rcbrtf_cr
def as_if_erfcinvf_cr := unary MathCore.as_if_erfcinvf_cr
def as_if_tgammaf_cr := unary MathCore.as_if_tgammaf_cr
def as_if_lgammaf_cr := unary MathCore.as_if_lgammaf_cr
def as_if_j0f_cr := unary MathCore.as_if_j0f_cr
def as_if_j1f_cr := unary MathCore.as_if_j1f_cr
def as_if_y0f_cr := unary MathCore.as_if_y0f_cr
def as_if_y1f_cr := unary MathCore.as_if_y1f_cr
def as_if_i0f_cr := unary MathCore.as_if_i0f_cr
def as_if_i1f_cr := unary MathCore.as_if_i1f_cr
def as_if_i0ef_cr := unary MathCore.as_if_i0ef_cr
def as_if_i1ef_cr := unary MathCore.as_if_i1ef_cr
def as_if_k0f_cr := unary MathCore.as_if_k0f_cr
def as_if_k1f_cr := unary MathCore.as_if_k1f_cr
def as_if_k0ef_cr := unary MathCore.as_if_k0ef_cr
def as_if_k1ef_cr := unary MathCore.as_if_k1ef_cr
def as_if_sincf_cr := unary MathCore.as_if_sincf_cr
def as_if_logitf_cr := unary MathCore.as_if_logitf_cr
def as_if_log1mexpf_cr := unary MathCore.as_if_log1mexpf_cr
def as_if_digammaf_cr := unary MathCore.as_if_digammaf_cr
def as_if_trigammaf_cr := unary MathCore.as_if_trigammaf_cr
def as_if_logndtrf_cr := unary MathCore.as_if_logndtrf_cr
def as_if_exprelf_cr := unary MathCore.as_if_exprelf_cr
def as_if_logerfcf_cr := unary MathCore.as_if_logerfcf_cr
def as_if_lambert_w0f_cr := unary MathCore.as_if_lambert_w0f_cr
def as_if_cloglogf_cr := unary MathCore.as_if_cloglogf_cr
def as_if_invcloglogf_cr := unary MathCore.as_if_invcloglogf_cr
def as_if_softsignf_cr := unary MathCore.as_if_softsignf_cr
def as_if_e1f_cr := unary MathCore.as_if_e1f_cr
def as_if_e1ef_cr := unary MathCore.as_if_e1ef_cr
def as_if_eluf_cr := unary MathCore.as_if_eluf_cr
def as_if_seluf_cr := unary MathCore.as_if_seluf_cr
def as_if_invsoftplusf_cr := unary MathCore.as_if_invsoftplusf_cr
def as_if_exp_neg_sqf_cr := unary MathCore.as_if_exp_neg_sqf_cr
def as_if_gelu_tanhf_cr := unary MathCore.as_if_gelu_tanhf_cr
def as_if_logcoshf_cr := unary MathCore.as_if_logcoshf_cr
def as_if_dawsnf_cr := unary MathCore.as_if_dawsnf_cr
def as_if_rsqrt1pf_cr := unary MathCore.as_if_rsqrt1pf_cr
def as_if_sqrt1pm1f_cr := unary MathCore.as_if_sqrt1pm1f_cr
def as_if_hypot1f_cr := unary MathCore.as_if_hypot1f_cr
def as_if_log1p_div_xf_cr := unary MathCore.as_if_log1p_div_xf_cr
def as_if_tanh_over_xf_cr := unary MathCore.as_if_tanh_over_xf_cr
def as_if_atan_over_xf_cr := unary MathCore.as_if_atan_over_xf_cr
def as_if_sinh_over_xf_cr := unary MathCore.as_if_sinh_over_xf_cr
def as_if_sigmoid_derivf_cr := unary MathCore.as_if_sigmoid_derivf_cr
def as_if_tanh_derivf_cr := unary MathCore.as_if_tanh_derivf_cr
def as_if_coshm1f_cr := unary MathCore.as_if_coshm1f_cr
def as_if_lorentz_gammaf_cr := unary MathCore.as_if_lorentz_gammaf_cr
def as_if_norm_pdf_f_cr := unary MathCore.as_if_norm_pdf_f_cr
def as_if_log_norm_pdf_f_cr := unary MathCore.as_if_log_norm_pdf_f_cr
def as_if_cauchy_cdff_cr := unary MathCore.as_if_cauchy_cdff_cr
def as_if_cauchy_pdff_cr := unary MathCore.as_if_cauchy_pdff_cr
def as_if_log_cauchy_pdff_cr := unary MathCore.as_if_log_cauchy_pdff_cr
def as_if_laplace_cdff_cr := unary MathCore.as_if_laplace_cdff_cr
def as_if_gumbel_cdff_cr := unary MathCore.as_if_gumbel_cdff_cr
def as_if_sechf_cr := unary MathCore.as_if_sechf_cr

def asif_df_add (c : Call) : Callee where
  call := c
  f
    | 0, [a_hi, a_lo, b_hi, b_lo] =>
      up (MathCore.asif_df_add ⟨lo a_hi, lo a_lo⟩ ⟨lo b_hi, lo b_lo⟩).hi
    | 1, [a_hi, a_lo, b_hi, b_lo] =>
      up (MathCore.asif_df_add ⟨lo a_hi, lo a_lo⟩ ⟨lo b_hi, lo b_lo⟩).lo
    | _, _ => 0#64

def asif_df_add_f (c : Call) : Callee where
  call := c
  f
    | 0, [a_hi, a_lo, b] => up (MathCore.asif_df_add_f ⟨lo a_hi, lo a_lo⟩ (lo b)).hi
    | 1, [a_hi, a_lo, b] => up (MathCore.asif_df_add_f ⟨lo a_hi, lo a_lo⟩ (lo b)).lo
    | _, _ => 0#64

def asif_df_mul (c : Call) : Callee where
  call := c
  f
    | 0, [a_hi, a_lo, b_hi, b_lo] =>
      up (MathCore.asif_df_mul ⟨lo a_hi, lo a_lo⟩ ⟨lo b_hi, lo b_lo⟩).hi
    | 1, [a_hi, a_lo, b_hi, b_lo] =>
      up (MathCore.asif_df_mul ⟨lo a_hi, lo a_lo⟩ ⟨lo b_hi, lo b_lo⟩).lo
    | _, _ => 0#64

def asif_df_mul_f (c : Call) : Callee where
  call := c
  f
    | 0, [a_hi, a_lo, b] => up (MathCore.asif_df_mul_f ⟨lo a_hi, lo a_lo⟩ (lo b)).hi
    | 1, [a_hi, a_lo, b] => up (MathCore.asif_df_mul_f ⟨lo a_hi, lo a_lo⟩ (lo b)).lo
    | _, _ => 0#64

def asif_df_div (c : Call) : Callee where
  call := c
  f
    | 0, [a_hi, a_lo, b_hi, b_lo] =>
      up (MathCore.asif_df_div ⟨lo a_hi, lo a_lo⟩ ⟨lo b_hi, lo b_lo⟩).hi
    | 1, [a_hi, a_lo, b_hi, b_lo] =>
      up (MathCore.asif_df_div ⟨lo a_hi, lo a_lo⟩ ⟨lo b_hi, lo b_lo⟩).lo
    | _, _ => 0#64

def asif_mc_scale_df_pow2 (c : Call) : Callee where
  call := c
  f
    | 0, [v_hi, v_lo, k] => up (MathCore.asif_mc_scale_df_pow2 ⟨lo v_hi, lo v_lo⟩ (lo k))
    | _, _ => 0#64

def asif_exp2_df_core_regs (c : Call) : Callee where
  call := c
  pre
    | [x] => Span.Is (lo x) [(0, 0x4b800000), (0x80000000, 0xcb800000)]
    | _ => False
  f
    | 0, [x] => up (MathCore.asif_exp2_df_core (lo x)).1.hi
    | 1, [x] => up (MathCore.asif_exp2_df_core (lo x)).1.lo
    | 2, [x] => up (MathCore.asif_exp2_df_core (lo x)).2
    | _, _ => 0#64

def asif_mc_payne_hanek_regs (c : Call) : Callee where
  call := c
  pre
    | [x] => Span.Is (lo x) [(0x3c000000, 0x7fffffff), (0xbc000000, 0xffffffff)]
    | _ => False
  f
    | 0, [x] => up (MathCore.asif_mc_payne_hanek (lo x)).2.hi
    | 1, [x] => up (MathCore.asif_mc_payne_hanek (lo x)).2.lo
    | 2, [x] => up (MathCore.asif_mc_payne_hanek (lo x)).1
    | _, _ => 0#64

def asif_mc_trig_reduce_regs (c : Call) : Callee where
  call := c
  f
    | 0, [x] => up (MathCore.asif_mc_trig_reduce (lo x)).2.hi
    | 1, [x] => up (MathCore.asif_mc_trig_reduce (lo x)).2.lo
    | 2, [x] => up (MathCore.asif_mc_trig_reduce (lo x)).1
    | _, _ => 0#64

def asif_mc_sincos_reduced_regs (c : Call) : Callee where
  call := c
  pre
    | [r_hi, _] => Span.Is (lo r_hi) [(0, 0x4c800000), (0x80000000, 0xcc800000)]
    | _ => False
  f
    | 0, [r_hi, r_lo] => up (MathCore.asif_mc_sincos_reduced ⟨lo r_hi, lo r_lo⟩).1.hi
    | 1, [r_hi, r_lo] => up (MathCore.asif_mc_sincos_reduced ⟨lo r_hi, lo r_lo⟩).1.lo
    | 2, [r_hi, r_lo] => up (MathCore.asif_mc_sincos_reduced ⟨lo r_hi, lo r_lo⟩).2.hi
    | 3, [r_hi, r_lo] => up (MathCore.asif_mc_sincos_reduced ⟨lo r_hi, lo r_lo⟩).2.lo
    | _, _ => 0#64

def asif_mc_rto_add3 (c : Call) : Callee where
  call := c
  f
    | 0, [high, low, corr] => up (MathCore.asif_mc_rto_add3 (lo high) (lo low) (lo corr))
    | _, _ => 0#64

def asif_exp_df_scaled_regs (c : Call) : Callee where
  call := c
  pre
    | [arg_hi, arg_lo] =>
      Span.Is (lo arg_hi) [(0, 0x4a800000), (0x80000000, 0xca800000)] ∧
      Span.Is (lo arg_lo) [(0, 0x4a800000), (0x80000000, 0xca800000)]
    | _ => False
  f
    | 0, [arg_hi, arg_lo] => up (MathCore.asif_exp_df_scaled ⟨lo arg_hi, lo arg_lo⟩).1.hi
    | 1, [arg_hi, arg_lo] => up (MathCore.asif_exp_df_scaled ⟨lo arg_hi, lo arg_lo⟩).1.lo
    | 2, [arg_hi, arg_lo] => up (MathCore.asif_exp_df_scaled ⟨lo arg_hi, lo arg_lo⟩).2
    | _, _ => 0#64

def asif_asin_poly_df (c : Call) : Callee where
  call := c
  f
    | 0, [t_hi, t_lo] => up (MathCore.asif_asin_poly_df ⟨lo t_hi, lo t_lo⟩).hi
    | 1, [t_hi, t_lo] => up (MathCore.asif_asin_poly_df ⟨lo t_hi, lo t_lo⟩).lo
    | _, _ => 0#64

def asif_sqrt_df (c : Call) : Callee where
  call := c
  f
    | 0, [z] => up (MathCore.asif_sqrt_df (lo z)).hi
    | 1, [z] => up (MathCore.asif_sqrt_df (lo z)).lo
    | _, _ => 0#64

def asif_log_df (c : Call) : Callee where
  call := c
  f
    | 0, [y_hi, y_lo, e_extra] => up (MathCore.asif_log_df ⟨lo y_hi, lo y_lo⟩ (lo e_extra)).hi
    | 1, [y_hi, y_lo, e_extra] => up (MathCore.asif_log_df ⟨lo y_hi, lo y_lo⟩ (lo e_extra)).lo
    | _, _ => 0#64

def asif_sqrt_df2 (c : Call) : Callee where
  call := c
  f
    | 0, [z_hi, z_lo] => up (MathCore.asif_sqrt_df2 ⟨lo z_hi, lo z_lo⟩).hi
    | 1, [z_hi, z_lo] => up (MathCore.asif_sqrt_df2 ⟨lo z_hi, lo z_lo⟩).lo
    | _, _ => 0#64

def asif_mc_log2_df (c : Call) : Callee where
  call := c
  f
    | 0, [y_hi, y_lo] => up (MathCore.asif_mc_log2_df ⟨lo y_hi, lo y_lo⟩).hi
    | 1, [y_hi, y_lo] => up (MathCore.asif_mc_log2_df ⟨lo y_hi, lo y_lo⟩).lo
    | _, _ => 0#64

def asif_eval_erf_pos_df (c : Call) : Callee where
  call := c
  pre
    | [y] => Span.Is (lo y) [(0, 0x4e7fffff), (0x80000000, 0xff800000)]
    | _ => False
  f
    | 0, [y] => up (MathCore.asif_eval_erf_pos_df (lo y)).hi
    | 1, [y] => up (MathCore.asif_eval_erf_pos_df (lo y)).lo
    | _, _ => 0#64

def asif_eval_erfcx_pos_df (c : Call) : Callee where
  call := c
  f
    | 0, [y] => up (MathCore.asif_eval_erfcx_pos_df (lo y)).hi
    | 1, [y] => up (MathCore.asif_eval_erfcx_pos_df (lo y)).lo
    | _, _ => 0#64

def asif_erfcinv_guess (c : Call) : Callee where
  call := c
  f
    | 0, [mq, eq] => up (MathCore.asif_erfcinv_guess (lo mq) (lo eq))
    | _, _ => 0#64

def asif_erfcinv_tail_df (c : Call) : Callee where
  call := c
  pre
    | [mq, eq] =>
      Span.Is (lo mq) [(0x3f800000, 0x3fffffff)] ∧
      Span.Is (lo eq) [(0xffffff60, 0xfffffffd)]
    | _ => False
  f
    | 0, [mq, eq] => up (MathCore.asif_erfcinv_tail_df (lo mq) (lo eq)).hi
    | 1, [mq, eq] => up (MathCore.asif_erfcinv_tail_df (lo mq) (lo eq)).lo
    | _, _ => 0#64

def asif_erfinv_central_df (c : Call) : Callee where
  call := c
  pre
    | [fx_df_hi, _] => Span.Is (lo fx_df_hi) [(0, 0x3f800000), (0x80000000, 0xbf800000)]
    | _ => False
  f
    | 0, [fx_df_hi, fx_df_lo] =>
      up (MathCore.asif_erfinv_central_df ⟨lo fx_df_hi, lo fx_df_lo⟩).hi
    | 1, [fx_df_hi, fx_df_lo] =>
      up (MathCore.asif_erfinv_central_df ⟨lo fx_df_hi, lo fx_df_lo⟩).lo
    | _, _ => 0#64

def asif_tgamma_25_df (c : Call) : Callee where
  call := c
  f
    | 0, [t_hi, t_lo] => up (MathCore.asif_tgamma_25_df ⟨lo t_hi, lo t_lo⟩).hi
    | 1, [t_hi, t_lo] => up (MathCore.asif_tgamma_25_df ⟨lo t_hi, lo t_lo⟩).lo
    | _, _ => 0#64

def asif_tgamma_pos_df_regs (c : Call) : Callee where
  call := c
  pre
    | [y_hi, _] => Span.Is (lo y_hi) [(0, 0x42800000)]
    | _ => False
  f
    | 0, [y_hi, y_lo] => up (MathCore.asif_tgamma_pos_df ⟨lo y_hi, lo y_lo⟩).1.hi
    | 1, [y_hi, y_lo] => up (MathCore.asif_tgamma_pos_df ⟨lo y_hi, lo y_lo⟩).1.lo
    | 2, [y_hi, y_lo] => up (MathCore.asif_tgamma_pos_df ⟨lo y_hi, lo y_lo⟩).2
    | _, _ => 0#64

def asif_tgamma_sinpi_half_df (c : Call) : Callee where
  call := c
  f
    | 0, [r] => up (MathCore.asif_tgamma_sinpi_half_df (lo r)).hi
    | 1, [r] => up (MathCore.asif_tgamma_sinpi_half_df (lo r)).lo
    | _, _ => 0#64

def asif_lgamma_log_df_pos (c : Call) : Callee where
  call := c
  pre
    | [x_hi, _] => Span.Is (lo x_hi) [(1, 0xffffffff)]
    | _ => False
  f
    | 0, [x_hi, x_lo] => up (MathCore.asif_lgamma_log_df_pos ⟨lo x_hi, lo x_lo⟩).hi
    | 1, [x_hi, x_lo] => up (MathCore.asif_lgamma_log_df_pos ⟨lo x_hi, lo x_lo⟩).lo
    | _, _ => 0#64

def asif_lgamma_sinpi_half_df (c : Call) : Callee where
  call := c
  pre
    | [r] => Span.Is (lo r) [(0, 0x4b900000), (0x80000000, 0xcb900000)]
    | _ => False
  f
    | 0, [r] => up (MathCore.asif_lgamma_sinpi_half_df (lo r)).hi
    | 1, [r] => up (MathCore.asif_lgamma_sinpi_half_df (lo r)).lo
    | _, _ => 0#64

def asif_lgamma_2_div_t (c : Call) : Callee where
  call := c
  f
    | 0, [t_hi, t_lo] => up (MathCore.asif_lgamma_2_div_t ⟨lo t_hi, lo t_lo⟩).hi
    | 1, [t_hi, t_lo] => up (MathCore.asif_lgamma_2_div_t ⟨lo t_hi, lo t_lo⟩).lo
    | _, _ => 0#64

def asif_lgamma_log1p_df (c : Call) : Callee where
  call := c
  pre
    | [t_hi, t_lo] =>
      Span.Is (MathCore.asif_df_add_f ⟨lo t_hi, lo t_lo⟩ 0x3f800000#32).hi [(1, 0xffffffff)]
    | _ => False
  f
    | 0, [t_hi, t_lo] => up (MathCore.asif_lgamma_log1p_df ⟨lo t_hi, lo t_lo⟩).hi
    | 1, [t_hi, t_lo] => up (MathCore.asif_lgamma_log1p_df ⟨lo t_hi, lo t_lo⟩).lo
    | _, _ => 0#64

def asif_lgamma_pos_df (c : Call) : Callee where
  call := c
  pre
    | [y_hi, y_lo] =>
      Span.Is (lo y_hi) [(1, 0x7f800000)] ∧
      Span.Is (cond (MathCore.fle 0x41200000#32 (lo y_hi)) 0#32 (lo y_lo))
        [(0, 0x37800000), (0x80000000, 0xb7800000)]
    | _ => False
  f
    | 0, [y_hi, y_lo] => up (MathCore.asif_lgamma_pos_df ⟨lo y_hi, lo y_lo⟩).hi
    | 1, [y_hi, y_lo] => up (MathCore.asif_lgamma_pos_df ⟨lo y_hi, lo y_lo⟩).lo
    | _, _ => 0#64

def asif_bessel_payne_hanek_regs (c : Call) : Callee where
  call := c
  pre
    | [x] => Span.Is (lo x) [(0x3c000000, 0x7fffffff), (0xbc000000, 0xffffffff)]
    | _ => False
  f
    | 0, [x] => up (MathCore.asif_bessel_payne_hanek (lo x)).2.hi
    | 1, [x] => up (MathCore.asif_bessel_payne_hanek (lo x)).2.lo
    | 2, [x] => up (MathCore.asif_bessel_payne_hanek (lo x)).1
    | _, _ => 0#64

def asif_bessel_inv_sqrt_norm (c : Call) : Callee where
  call := c
  f
    | 0, [xm] => up (MathCore.asif_bessel_inv_sqrt_norm (lo xm)).hi
    | 1, [xm] => up (MathCore.asif_bessel_inv_sqrt_norm (lo xm)).lo
    | _, _ => 0#64

def asif_digamma_ge1_df (c : Call) : Callee where
  call := c
  f
    | 0, [x_hi, x_lo] => up (MathCore.asif_digamma_ge1_df ⟨lo x_hi, lo x_lo⟩).hi
    | 1, [x_hi, x_lo] => up (MathCore.asif_digamma_ge1_df ⟨lo x_hi, lo x_lo⟩).lo
    | _, _ => 0#64

def asif_digamma_pos_df (c : Call) : Callee where
  call := c
  pre
    | [x_hi, x_lo] =>
      Span.Is (lo x_hi) [(0, 0x7f800000)] ∧
      Span.Is (cond (MathCore.flt (lo x_hi) 0x41200000#32) (lo x_lo) 0#32)
        [(0, 0x35800000), (0x80000000, 0xb5800000)]
    | _ => False
  f
    | 0, [x_hi, x_lo] => up (MathCore.asif_digamma_pos_df ⟨lo x_hi, lo x_lo⟩).hi
    | 1, [x_hi, x_lo] => up (MathCore.asif_digamma_pos_df ⟨lo x_hi, lo x_lo⟩).lo
    | _, _ => 0#64

def asif_trigamma_ge1_df (c : Call) : Callee where
  call := c
  pre
    | [x_hi, x_lo] =>
      Span.Is (lo x_hi) [(0x3f000000, 0x7f800000)] ∧
      Span.Is (cond (MathCore.flt (lo x_hi) 0x41200000#32) (lo x_lo) 0#32)
        [(0, 0x35800000), (0x80000000, 0xb5800000)]
    | _ => False
  f
    | 0, [x_hi, x_lo] => up (MathCore.asif_trigamma_ge1_df ⟨lo x_hi, lo x_lo⟩).hi
    | 1, [x_hi, x_lo] => up (MathCore.asif_trigamma_ge1_df ⟨lo x_hi, lo x_lo⟩).lo
    | _, _ => 0#64

def asif_trigamma_pos_df (c : Call) : Callee where
  call := c
  pre
    | [x_hi, x_lo] =>
      Span.Is (lo x_hi) [(0, 0x7f800000)] ∧
      Span.Is (cond (MathCore.flt (lo x_hi) 0x41200000#32) (lo x_lo) 0#32)
        [(0, 0x35800000), (0x80000000, 0xb5800000)]
    | _ => False
  f
    | 0, [x_hi, x_lo] => up (MathCore.asif_trigamma_pos_df ⟨lo x_hi, lo x_lo⟩).hi
    | 1, [x_hi, x_lo] => up (MathCore.asif_trigamma_pos_df ⟨lo x_hi, lo x_lo⟩).lo
    | _, _ => 0#64

def asif_mc_trigamma_tail (c : Call) : Callee where
  call := c
  pre
    | [ux, _] => Span.Is (lo ux) [(0x50000000, 0x7f7fffff)]
    | _ => False
  f
    | 0, [ux, q] => up (MathCore.asif_mc_trigamma_tail (lo ux) (lo q))
    | _, _ => 0#64

def asif_mc_e1e_tail (c : Call) : Callee where
  call := c
  pre
    | [ux, _] => Span.Is (lo ux) [(0x4c000000, 0x7e7fffff)]
    | _ => False
  f
    | 0, [ux, q] => up (MathCore.asif_mc_e1e_tail (lo ux) (lo q))
    | _, _ => 0#64

def asif_mc_dawson_tail (c : Call) : Callee where
  call := c
  pre
    | [ax, _] => Span.Is (lo ax) [(0x46800000, 0x7dffffff)]
    | _ => False
  f
    | 0, [ax, q] => up (MathCore.asif_mc_dawson_tail (lo ax) (lo q))
    | _, _ => 0#64

def asif_e1_le_df (c : Call) : Callee where
  call := c
  pre
    | [x] => Span.Is (lo x) [(1, 0xffffffff)]
    | _ => False
  f
    | 0, [x] => up (MathCore.asif_e1_le_df (lo x)).hi
    | 1, [x] => up (MathCore.asif_e1_le_df (lo x)).lo
    | _, _ => 0#64

def asif_e1e_gt_df (c : Call) : Callee where
  call := c
  f
    | 0, [x] => up (MathCore.asif_e1e_gt_df (lo x)).hi
    | 1, [x] => up (MathCore.asif_e1e_gt_df (lo x)).lo
    | _, _ => 0#64

def asif_selu_mul3_rto (c : Call) : Callee where
  call := c
  f
    | 0, [c0, c1, c2, x] => up (MathCore.asif_selu_mul3_rto (lo c0) (lo c1) (lo c2) (lo x))
    | _, _ => 0#64

def asif_rsqrt_df_pos (c : Call) : Callee where
  call := c
  f
    | 0, [y_hi, y_lo] => up (MathCore.asif_rsqrt_df_pos ⟨lo y_hi, lo y_lo⟩).hi
    | 1, [y_hi, y_lo] => up (MathCore.asif_rsqrt_df_pos ⟨lo y_hi, lo y_lo⟩).lo
    | _, _ => 0#64

def asif_atan_pos_df (c : Call) : Callee where
  call := c
  pre
    | [fx] => Span.Is (lo fx) [(0, 0x4cffffff)]
    | _ => False
  f
    | 0, [fx] => up (MathCore.asif_atan_pos_df (lo fx)).hi
    | 1, [fx] => up (MathCore.asif_atan_pos_df (lo fx)).lo
    | _, _ => 0#64

end C

end AsIf.Machine.Math32
