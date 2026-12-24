import AsIf.TPU.HLO.Text32.Core1
import AsIf.TPU.HLO.Text32.Core2
import AsIf.TPU.HLO.Text32.Parts01
import AsIf.TPU.HLO.Text32.Parts02
import AsIf.TPU.HLO.Text32.Parts03
import AsIf.TPU.HLO.Text32.Parts04
import AsIf.TPU.HLO.Text32.Parts05
import AsIf.TPU.HLO.Text32.Parts06
import AsIf.TPU.HLO.Text32.Parts07
import AsIf.TPU.HLO.Text32.Parts08
import AsIf.TPU.HLO.Text32.Parts09
import AsIf.TPU.HLO.Text32.Parts10
import AsIf.TPU.HLO.Text32.Parts11
import AsIf.TPU.HLO.Text32.Parts12
import AsIf.TPU.HLO.Text32.Parts13
import AsIf.TPU.HLO.Text32.Soft32

/-!
The module of `kernels/tpu/hlo/math32.mlir`, and what its public functions compute in each lane.
Written by `tools/hlo_lean.py`. Do not edit.

`run E M g a` is what the text says about the function `g` of the module `M` for the arguments
`a` (Sem.lean), for every choice `E` of what StableHLO leaves open. An `Option` is a flag and a
word, and the word counts if the flag is set.
-/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_library Text32 r#"!b = tensor<1048576xi1>
!w = tensor<1048576xui32>
!d = tensor<1048576xui64>
!s = tensor<1048576xi32>
!l = tensor<1048576xi64>
!w1 = tensor<1048576x1xui32>
!d1 = tensor<1048576x1xui64>
#row = #stablehlo.gather<collapsed_slice_dims = [0], start_index_map = [0], index_vector_dim = 1>
"# [
  soft32_nan,
  soft32_part,
  soft32_odd,
  soft32_store,
  soft32_add,
  soft32_ordered,
  soft32_key,
  soft32_le,
  ASIF_BLOOM1_EXP2,
  ASIF_BLOOM2_EXP2,
  soft32_high,
  soft32_place,
  soft32_mul,
  soft32_rint,
  soft32_to_i32,
  soft32_odd64,
  soft32_fma,
  soft32_sub,
  asif_df_2sum,
  asif_df_fast2sum,
  asif_df_add_f,
  asif_df_2prod,
  asif_df_mul_f,
  asif_df_add,
  asif_df_mul,
  asif_exp2_df_core,
  asif_mc_up64,
  asif_mc_scale_df_pow2,
  as_if_exp2f_cr,
  soft32_of_u32,
  soft32_of_i32,
  as_if_log2f_cr,
  asif_mc_payne_hanek,
  asif_mc_trig_reduce,
  asif_mc_sincos_reduced,
  as_if_sinf_cr,
  as_if_cosf_cr,
  ASIF_BLOOM1_TANH,
  ASIF_BLOOM2_TANH,
  soft32_div,
  asif_df_div,
  as_if_tanhf_cr,
  ASIF_BLOOM1_ERF,
  ASIF_BLOOM2_ERF,
  as_if_erff_cr,
  soft32_eq,
  soft32_lt,
  asif_mc_rto_add3,
  ASIF_BLOOM1_SIGMOID,
  ASIF_BLOOM2_SIGMOID,
  as_if_sigmoidf_cr,
  ASIF_BLOOM1_SILU,
  ASIF_BLOOM2_SILU,
  as_if_siluf_cr,
  ASIF_BLOOM1_GELU,
  ASIF_BLOOM2_GELU,
  asif_exp_df_scaled,
  as_if_geluf_cr,
  as_if_expf_cr,
  as_if_logf_cr,
  ASIF_BLOOM1_ATAN,
  ASIF_BLOOM2_ATAN,
  as_if_atanf_cr,
  ASIF_BLOOM1_ASIN,
  ASIF_BLOOM2_ASIN,
  asif_asin_poly_df,
  soft32_sqrt,
  asif_sqrt_df,
  as_if_asinf_cr,
  ASIF_BLOOM1_ACOS,
  ASIF_BLOOM2_ACOS,
  as_if_acosf_cr,
  ASIF_BLOOM1_SINH,
  ASIF_BLOOM2_SINH,
  as_if_sinhf_cr,
  ASIF_BLOOM1_COSH,
  ASIF_BLOOM2_COSH,
  as_if_coshf_cr,
  ASIF_BLOOM1_ASINH,
  ASIF_BLOOM2_ASINH,
  asif_sqrt_df2,
  asif_log_df,
  as_if_asinhf_cr,
  ASIF_BLOOM1_ATANH,
  ASIF_BLOOM2_ATANH,
  as_if_atanhf_cr,
  ASIF_BLOOM1_EXPM1,
  ASIF_BLOOM2_EXPM1,
  as_if_expm1f_cr,
  ASIF_BLOOM1_LOG1P,
  ASIF_BLOOM2_LOG1P,
  as_if_log1pf_cr,
  ASIF_BLOOM1_EXP10,
  ASIF_BLOOM2_EXP10,
  as_if_exp10f_cr,
  as_if_log10f_cr,
  ASIF_BLOOM1_ACOSH,
  ASIF_BLOOM2_ACOSH,
  as_if_acoshf_cr,
  ASIF_BLOOM1_TAN,
  ASIF_BLOOM2_TAN,
  as_if_tanf_cr,
  ASIF_BLOOM1_ERFC,
  ASIF_BLOOM2_ERFC,
  as_if_erfcf_cr,
  ASIF_BLOOM1_SINPI,
  ASIF_BLOOM2_SINPI,
  as_if_sinpif_cr,
  ASIF_BLOOM1_COSPI,
  ASIF_BLOOM2_COSPI,
  as_if_cospif_cr,
  ASIF_BLOOM1_TANPI,
  ASIF_BLOOM2_TANPI,
  as_if_tanpif_cr,
  as_if_cbrtf_cr,
  as_if_rsqrtf_cr,
  ASIF_BLOOM1_EXP2M1,
  ASIF_BLOOM2_EXP2M1,
  as_if_exp2m1f_cr,
  ASIF_BLOOM1_LOG2P1,
  ASIF_BLOOM2_LOG2P1,
  asif_mc_log2_df,
  as_if_log2p1f_cr,
  ASIF_BLOOM1_EXP10M1,
  ASIF_BLOOM2_EXP10M1,
  as_if_exp10m1f_cr,
  ASIF_BLOOM1_LOG10P1,
  ASIF_BLOOM2_LOG10P1,
  as_if_log10p1f_cr,
  ASIF_BLOOM1_ASINPI,
  ASIF_BLOOM2_ASINPI,
  as_if_asinpif_cr,
  as_if_acospif_cr,
  ASIF_BLOOM1_ATANPI,
  ASIF_BLOOM2_ATANPI,
  as_if_atanpif_cr,
  ASIF_BLOOM1_SOFTPLUS,
  ASIF_BLOOM2_SOFTPLUS,
  as_if_softplusf_cr,
  as_if_logsigmoidf_cr,
  ASIF_BLOOM1_MISH,
  ASIF_BLOOM2_MISH,
  as_if_mishf_cr,
  ASIF_BLOOM1_NORMCDF,
  ASIF_BLOOM2_NORMCDF,
  as_if_normcdff_cr,
  ASIF_BLOOM1_ERFCX,
  ASIF_BLOOM2_ERFCX,
  as_if_erfcxf_cr,
  ASIF_BLOOM1_ERFINV,
  ASIF_BLOOM2_ERFINV,
  asif_eval_erf_pos_df,
  asif_erfinv_central_df,
  asif_erfcinv_guess,
  asif_eval_erfcx_pos_df,
  asif_erfcinv_tail_df,
  as_if_erfinvf_cr,
  ASIF_BLOOM1_NDTRI,
  ASIF_BLOOM2_NDTRI,
  as_if_normcdfinvf_cr,
  as_if_rcbrtf_cr,
  ASIF_BLOOM1_ERFCINV,
  ASIF_BLOOM2_ERFCINV,
  as_if_erfcinvf_cr,
  ASIF_BLOOM1_TGAMMA,
  ASIF_BLOOM2_TGAMMA,
  asif_tgamma_25_df,
  soft32_floor,
  asif_tgamma_pos_df,
  asif_tgamma_sinpi_half_df,
  as_if_tgammaf_cr,
  asif_lgamma_log_df_pos,
  asif_lgamma_2_div_t,
  asif_lgamma_log1p_df,
  asif_lgamma_pos_df,
  asif_lgamma_sinpi_half_df,
  as_if_lgammaf_cr,
  asif_bessel_eval_df_poly_ASIF_J0_S0_HI_ASIF_J0_S0_LO_12,
  asif_bessel_eval_df_poly_ASIF_J0_S1_HI_ASIF_J0_S1_LO_16,
  asif_bessel_eval_df_poly_ASIF_J0_S2_HI_ASIF_J0_S2_LO_20,
  asif_bessel_payne_hanek,
  asif_bessel_eval_df_poly_ASIF_J0_P_HI_ASIF_J0_P_LO_12,
  asif_bessel_eval_df_poly_ASIF_J0_Q_HI_ASIF_J0_Q_LO_12,
  asif_bessel_inv_sqrt_norm,
  as_if_j0f_cr,
  asif_bessel_eval_df_poly_ASIF_J1_S0_HI_ASIF_J1_S0_LO_12,
  asif_bessel_eval_df_poly_ASIF_J1_S1_HI_ASIF_J1_S1_LO_18,
  asif_bessel_eval_df_poly_ASIF_J1_S2_HI_ASIF_J1_S2_LO_17,
  asif_bessel_eval_df_poly_ASIF_J1_P_HI_ASIF_J1_P_LO_12,
  asif_bessel_eval_df_poly_ASIF_J1_Q_HI_ASIF_J1_Q_LO_12,
  as_if_j1f_cr,
  asif_bessel_eval_df_poly_ASIF_Y0_S0_HI_ASIF_Y0_S0_LO_10,
  asif_bessel_eval_df_poly_ASIF_Y0_S1_HI_ASIF_Y0_S1_LO_21,
  asif_bessel_eval_df_poly_ASIF_Y0_S2_HI_ASIF_Y0_S2_LO_22,
  asif_bessel_eval_df_poly_ASIF_Y0_S3_HI_ASIF_Y0_S3_LO_19,
  asif_bessel_eval_df_poly_ASIF_Y0_S4_HI_ASIF_Y0_S4_LO_16,
  as_if_y0f_cr,
  asif_bessel_eval_df_poly_ASIF_Y1_S0_HI_ASIF_Y1_S0_LO_12,
  asif_bessel_eval_df_poly_ASIF_Y1_S1_HI_ASIF_Y1_S1_LO_22,
  asif_bessel_eval_df_poly_ASIF_Y1_S2_HI_ASIF_Y1_S2_LO_15,
  asif_bessel_eval_df_poly_ASIF_Y1_S3_HI_ASIF_Y1_S3_LO_19,
  as_if_y1f_cr,
  ASIF_BLOOM1_I0,
  ASIF_BLOOM2_I0,
  asif_ibessel_eval_df_ASIF_I0_0_4_HI_ASIF_I0_0_4_LO_12,
  asif_ibessel_eval_df_ASIF_I0_4_6_HI_ASIF_I0_4_6_LO_14,
  asif_ibessel_eval_df_ASIF_I0_6_8_HI_ASIF_I0_6_8_LO_14,
  asif_ibessel_eval_df_ASIF_P0_0_16_HI_ASIF_P0_0_16_LO_11,
  asif_ibessel_eval_df_ASIF_P0_16_8_HI_ASIF_P0_16_8_LO_12,
  as_if_i0f_cr,
  ASIF_BLOOM1_I1,
  ASIF_BLOOM2_I1,
  asif_ibessel_eval_df_ASIF_I1X_0_4_HI_ASIF_I1X_0_4_LO_12,
  asif_ibessel_eval_df_ASIF_I1_4_6_HI_ASIF_I1_4_6_LO_14,
  asif_ibessel_eval_df_ASIF_I1_6_8_HI_ASIF_I1_6_8_LO_14,
  asif_ibessel_eval_df_ASIF_P1_0_16_HI_ASIF_P1_0_16_LO_11,
  asif_ibessel_eval_df_ASIF_P1_16_8_HI_ASIF_P1_16_8_LO_12,
  as_if_i1f_cr,
  ASIF_BLOOM1_I0E,
  ASIF_BLOOM2_I0E,
  as_if_i0ef_cr,
  ASIF_BLOOM1_I1E,
  ASIF_BLOOM2_I1E,
  as_if_i1ef_cr,
  ASIF_BLOOM1_K0,
  ASIF_BLOOM2_K0,
  asif_ibessel_eval_df_ASIF_K0_R0_HI_ASIF_K0_R0_LO_12,
  asif_ibessel_eval_df_ASIF_Q0_0_8_HI_ASIF_Q0_0_8_LO_11,
  asif_ibessel_eval_df_ASIF_Q0_8_4_HI_ASIF_Q0_8_4_LO_11,
  asif_ibessel_eval_df_ASIF_Q0_4_2_HI_ASIF_Q0_4_2_LO_11,
  as_if_k0f_cr,
  ASIF_BLOOM1_K1,
  ASIF_BLOOM2_K1,
  asif_ibessel_eval_df_ASIF_K1_R1_HI_ASIF_K1_R1_LO_12,
  asif_ibessel_eval_df_ASIF_Q1_0_8_HI_ASIF_Q1_0_8_LO_11,
  asif_ibessel_eval_df_ASIF_Q1_8_4_HI_ASIF_Q1_8_4_LO_11,
  asif_ibessel_eval_df_ASIF_Q1_4_2_HI_ASIF_Q1_4_2_LO_11,
  as_if_k1f_cr,
  ASIF_BLOOM1_K0E,
  ASIF_BLOOM2_K0E,
  as_if_k0ef_cr,
  ASIF_BLOOM1_K1E,
  ASIF_BLOOM2_K1E,
  as_if_k1ef_cr,
  ASIF_BLOOM1_SINC,
  ASIF_BLOOM2_SINC,
  as_if_sincf_cr,
  ASIF_BLOOM1_LOGIT,
  ASIF_BLOOM2_LOGIT,
  as_if_logitf_cr,
  ASIF_BLOOM1_LOG1MEXP,
  ASIF_BLOOM2_LOG1MEXP,
  as_if_log1mexpf_cr,
  asif_ibessel_eval_df_ASIF_DIG_1_2_HI_ASIF_DIG_1_2_LO_20,
  asif_ibessel_eval_df_ASIF_DIG_2_4_HI_ASIF_DIG_2_4_LO_18,
  asif_ibessel_eval_df_ASIF_DIG_4_6_HI_ASIF_DIG_4_6_LO_14,
  asif_ibessel_eval_df_ASIF_DIG_6_10_HI_ASIF_DIG_6_10_LO_14,
  asif_digamma_ge1_df,
  asif_digamma_pos_df,
  as_if_digammaf_cr,
  asif_mc_sig,
  asif_mc_recip_gap,
  asif_mc_trigamma_tail,
  asif_trigamma_ge1_df,
  asif_trigamma_pos_df,
  as_if_trigammaf_cr,
  as_if_logndtrf_cr,
  as_if_exprelf_cr,
  as_if_logerfcf_cr,
  as_if_lambert_w0f_cr,
  as_if_cloglogf_cr,
  as_if_invcloglogf_cr,
  as_if_softsignf_cr,
  asif_e1_le_df,
  asif_e1e_gt_df,
  as_if_e1f_cr,
  asif_mc_e1e_tail,
  as_if_e1ef_cr,
  as_if_eluf_cr,
  asif_selu_mul3_rto,
  as_if_seluf_cr,
  as_if_invsoftplusf_cr,
  as_if_exp_neg_sqf_cr,
  as_if_gelu_tanhf_cr,
  as_if_logcoshf_cr,
  asif_mc_dawson_tail,
  asif_dawsn_eval_df_poly_ASIF_DAWSN_M0_20,
  asif_dawsn_eval_df_poly_ASIF_DAWSN_P1_18,
  asif_dawsn_eval_df_poly_ASIF_DAWSN_P2_18,
  asif_dawsn_eval_df_poly_ASIF_DAWSN_P3_18,
  asif_dawsn_eval_df_poly_ASIF_DAWSN_P4_18,
  as_if_dawsnf_cr,
  asif_rsqrt_df_pos,
  as_if_rsqrt1pf_cr,
  as_if_sqrt1pm1f_cr,
  as_if_hypot1f_cr,
  as_if_log1p_div_xf_cr,
  as_if_tanh_over_xf_cr,
  asif_atan_pos_df,
  as_if_atan_over_xf_cr,
  as_if_sinh_over_xf_cr,
  as_if_sigmoid_derivf_cr,
  as_if_tanh_derivf_cr,
  as_if_coshm1f_cr,
  as_if_lorentz_gammaf_cr,
  as_if_norm_pdf_f_cr,
  as_if_log_norm_pdf_f_cr,
  as_if_cauchy_cdff_cr,
  as_if_cauchy_pdff_cr,
  as_if_log_cauchy_pdff_cr,
  as_if_laplace_cdff_cr,
  as_if_gumbel_cdff_cr,
  as_if_sechf_cr]

theorem as_if_exp2f_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_exp2f_cr") [.w x] =
      some [.w (MathCore.as_if_exp2f_cr x)] := by
  rw [Text32.as_if_exp2f_cr.eq]
  exact Text32.as_if_exp2f_cr.computes E x

theorem as_if_log2f_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_log2f_cr") [.w x] =
      some [.w (MathCore.as_if_log2f_cr x)] := by
  rw [Text32.as_if_log2f_cr.eq]
  exact Text32.as_if_log2f_cr.computes E x

theorem as_if_sinf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_sinf_cr") [.w x] =
      some [.w (MathCore.as_if_sinf_cr x)] := by
  rw [Text32.as_if_sinf_cr.eq]
  exact Text32.as_if_sinf_cr.computes E x

theorem as_if_cosf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_cosf_cr") [.w x] =
      some [.w (MathCore.as_if_cosf_cr x)] := by
  rw [Text32.as_if_cosf_cr.eq]
  exact Text32.as_if_cosf_cr.computes E x

theorem as_if_tanhf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_tanhf_cr") [.w x] =
      some [.w (MathCore.as_if_tanhf_cr x)] := by
  rw [Text32.as_if_tanhf_cr.eq]
  exact Text32.as_if_tanhf_cr.computes E x

theorem as_if_erff_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_erff_cr") [.w x] =
      some [.w (MathCore.as_if_erff_cr x)] := by
  rw [Text32.as_if_erff_cr.eq]
  exact Text32.as_if_erff_cr.computes E x

theorem as_if_sigmoidf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_sigmoidf_cr") [.w x] =
      some [.w (MathCore.as_if_sigmoidf_cr x)] := by
  rw [Text32.as_if_sigmoidf_cr.eq]
  exact Text32.as_if_sigmoidf_cr.computes E x

theorem as_if_siluf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_siluf_cr") [.w x] =
      some [.w (MathCore.as_if_siluf_cr x)] := by
  rw [Text32.as_if_siluf_cr.eq]
  exact Text32.as_if_siluf_cr.computes E x

theorem as_if_geluf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_geluf_cr") [.w x] =
      some [.w (MathCore.as_if_geluf_cr x)] := by
  rw [Text32.as_if_geluf_cr.eq]
  exact Text32.as_if_geluf_cr.computes E x

theorem as_if_expf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_expf_cr") [.w x] =
      some [.w (MathCore.as_if_expf_cr x)] := by
  rw [Text32.as_if_expf_cr.eq]
  exact Text32.as_if_expf_cr.computes E x

theorem as_if_logf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_logf_cr") [.w x] =
      some [.w (MathCore.as_if_logf_cr x)] := by
  rw [Text32.as_if_logf_cr.eq]
  exact Text32.as_if_logf_cr.computes E x

theorem as_if_atanf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_atanf_cr") [.w x] =
      some [.w (MathCore.as_if_atanf_cr x)] := by
  rw [Text32.as_if_atanf_cr.eq]
  exact Text32.as_if_atanf_cr.computes E x

theorem as_if_asinf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_asinf_cr") [.w x] =
      some [.w (MathCore.as_if_asinf_cr x)] := by
  rw [Text32.as_if_asinf_cr.eq]
  exact Text32.as_if_asinf_cr.computes E x

theorem as_if_acosf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_acosf_cr") [.w x] =
      some [.w (MathCore.as_if_acosf_cr x)] := by
  rw [Text32.as_if_acosf_cr.eq]
  exact Text32.as_if_acosf_cr.computes E x

theorem as_if_sinhf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_sinhf_cr") [.w x] =
      some [.w (MathCore.as_if_sinhf_cr x)] := by
  rw [Text32.as_if_sinhf_cr.eq]
  exact Text32.as_if_sinhf_cr.computes E x

theorem as_if_coshf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_coshf_cr") [.w x] =
      some [.w (MathCore.as_if_coshf_cr x)] := by
  rw [Text32.as_if_coshf_cr.eq]
  exact Text32.as_if_coshf_cr.computes E x

theorem as_if_asinhf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_asinhf_cr") [.w x] =
      some [.w (MathCore.as_if_asinhf_cr x)] := by
  rw [Text32.as_if_asinhf_cr.eq]
  exact Text32.as_if_asinhf_cr.computes E x

theorem as_if_atanhf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_atanhf_cr") [.w x] =
      some [.w (MathCore.as_if_atanhf_cr x)] := by
  rw [Text32.as_if_atanhf_cr.eq]
  exact Text32.as_if_atanhf_cr.computes E x

theorem as_if_expm1f_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_expm1f_cr") [.w x] =
      some [.w (MathCore.as_if_expm1f_cr x)] := by
  rw [Text32.as_if_expm1f_cr.eq]
  exact Text32.as_if_expm1f_cr.computes E x

theorem as_if_log1pf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_log1pf_cr") [.w x] =
      some [.w (MathCore.as_if_log1pf_cr x)] := by
  rw [Text32.as_if_log1pf_cr.eq]
  exact Text32.as_if_log1pf_cr.computes E x

theorem as_if_exp10f_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_exp10f_cr") [.w x] =
      some [.w (MathCore.as_if_exp10f_cr x)] := by
  rw [Text32.as_if_exp10f_cr.eq]
  exact Text32.as_if_exp10f_cr.computes E x

theorem as_if_log10f_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_log10f_cr") [.w x] =
      some [.w (MathCore.as_if_log10f_cr x)] := by
  rw [Text32.as_if_log10f_cr.eq]
  exact Text32.as_if_log10f_cr.computes E x

theorem as_if_acoshf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_acoshf_cr") [.w x] =
      some [.w (MathCore.as_if_acoshf_cr x)] := by
  rw [Text32.as_if_acoshf_cr.eq]
  exact Text32.as_if_acoshf_cr.computes E x

theorem as_if_tanf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_tanf_cr") [.w x] =
      some [.w (MathCore.as_if_tanf_cr x)] := by
  rw [Text32.as_if_tanf_cr.eq]
  exact Text32.as_if_tanf_cr.computes E x

theorem as_if_erfcf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_erfcf_cr") [.w x] =
      some [.w (MathCore.as_if_erfcf_cr x)] := by
  rw [Text32.as_if_erfcf_cr.eq]
  exact Text32.as_if_erfcf_cr.computes E x

theorem as_if_sinpif_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_sinpif_cr") [.w x] =
      some [.w (MathCore.as_if_sinpif_cr x)] := by
  rw [Text32.as_if_sinpif_cr.eq]
  exact Text32.as_if_sinpif_cr.computes E x

theorem as_if_cospif_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_cospif_cr") [.w x] =
      some [.w (MathCore.as_if_cospif_cr x)] := by
  rw [Text32.as_if_cospif_cr.eq]
  exact Text32.as_if_cospif_cr.computes E x

theorem as_if_tanpif_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_tanpif_cr") [.w x] =
      some [.w (MathCore.as_if_tanpif_cr x)] := by
  rw [Text32.as_if_tanpif_cr.eq]
  exact Text32.as_if_tanpif_cr.computes E x

theorem as_if_cbrtf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_cbrtf_cr") [.w x] =
      some [.w (MathCore.as_if_cbrtf_cr x)] := by
  rw [Text32.as_if_cbrtf_cr.eq]
  exact Text32.as_if_cbrtf_cr.computes E x

theorem as_if_rsqrtf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_rsqrtf_cr") [.w x] =
      some [.w (MathCore.as_if_rsqrtf_cr x)] := by
  rw [Text32.as_if_rsqrtf_cr.eq]
  exact Text32.as_if_rsqrtf_cr.computes E x

theorem as_if_exp2m1f_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_exp2m1f_cr") [.w x] =
      some [.w (MathCore.as_if_exp2m1f_cr x)] := by
  rw [Text32.as_if_exp2m1f_cr.eq]
  exact Text32.as_if_exp2m1f_cr.computes E x

theorem as_if_log2p1f_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_log2p1f_cr") [.w x] =
      some [.w (MathCore.as_if_log2p1f_cr x)] := by
  rw [Text32.as_if_log2p1f_cr.eq]
  exact Text32.as_if_log2p1f_cr.computes E x

theorem as_if_exp10m1f_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_exp10m1f_cr") [.w x] =
      some [.w (MathCore.as_if_exp10m1f_cr x)] := by
  rw [Text32.as_if_exp10m1f_cr.eq]
  exact Text32.as_if_exp10m1f_cr.computes E x

theorem as_if_log10p1f_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_log10p1f_cr") [.w x] =
      some [.w (MathCore.as_if_log10p1f_cr x)] := by
  rw [Text32.as_if_log10p1f_cr.eq]
  exact Text32.as_if_log10p1f_cr.computes E x

theorem as_if_asinpif_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_asinpif_cr") [.w x] =
      some [.w (MathCore.as_if_asinpif_cr x)] := by
  rw [Text32.as_if_asinpif_cr.eq]
  exact Text32.as_if_asinpif_cr.computes E x

theorem as_if_acospif_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_acospif_cr") [.w x] =
      some [.w (MathCore.as_if_acospif_cr x)] := by
  rw [Text32.as_if_acospif_cr.eq]
  exact Text32.as_if_acospif_cr.computes E x

theorem as_if_atanpif_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_atanpif_cr") [.w x] =
      some [.w (MathCore.as_if_atanpif_cr x)] := by
  rw [Text32.as_if_atanpif_cr.eq]
  exact Text32.as_if_atanpif_cr.computes E x

theorem as_if_softplusf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_softplusf_cr") [.w x] =
      some [.w (MathCore.as_if_softplusf_cr x)] := by
  rw [Text32.as_if_softplusf_cr.eq]
  exact Text32.as_if_softplusf_cr.computes E x

theorem as_if_logsigmoidf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_logsigmoidf_cr") [.w x] =
      some [.w (MathCore.as_if_logsigmoidf_cr x)] := by
  rw [Text32.as_if_logsigmoidf_cr.eq]
  exact Text32.as_if_logsigmoidf_cr.computes E x

theorem as_if_mishf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_mishf_cr") [.w x] =
      some [.w (MathCore.as_if_mishf_cr x)] := by
  rw [Text32.as_if_mishf_cr.eq]
  exact Text32.as_if_mishf_cr.computes E x

theorem as_if_normcdff_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_normcdff_cr") [.w x] =
      some [.w (MathCore.as_if_normcdff_cr x)] := by
  rw [Text32.as_if_normcdff_cr.eq]
  exact Text32.as_if_normcdff_cr.computes E x

theorem as_if_erfcxf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_erfcxf_cr") [.w x] =
      some [.w (MathCore.as_if_erfcxf_cr x)] := by
  rw [Text32.as_if_erfcxf_cr.eq]
  exact Text32.as_if_erfcxf_cr.computes E x

theorem as_if_erfinvf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_erfinvf_cr") [.w x] =
      some [.w (MathCore.as_if_erfinvf_cr x)] := by
  rw [Text32.as_if_erfinvf_cr.eq]
  exact Text32.as_if_erfinvf_cr.computes E x

theorem as_if_normcdfinvf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_normcdfinvf_cr") [.w x] =
      some [.w (MathCore.as_if_normcdfinvf_cr x)] := by
  rw [Text32.as_if_normcdfinvf_cr.eq]
  exact Text32.as_if_normcdfinvf_cr.computes E x

theorem as_if_rcbrtf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_rcbrtf_cr") [.w x] =
      some [.w (MathCore.as_if_rcbrtf_cr x)] := by
  rw [Text32.as_if_rcbrtf_cr.eq]
  exact Text32.as_if_rcbrtf_cr.computes E x

theorem as_if_erfcinvf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_erfcinvf_cr") [.w x] =
      some [.w (MathCore.as_if_erfcinvf_cr x)] := by
  rw [Text32.as_if_erfcinvf_cr.eq]
  exact Text32.as_if_erfcinvf_cr.computes E x

theorem as_if_tgammaf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_tgammaf_cr") [.w x] =
      some [.w (MathCore.as_if_tgammaf_cr x)] := by
  rw [Text32.as_if_tgammaf_cr.eq]
  exact Text32.as_if_tgammaf_cr.computes E x

theorem as_if_lgammaf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_lgammaf_cr") [.w x] =
      some [.w (MathCore.as_if_lgammaf_cr x)] := by
  rw [Text32.as_if_lgammaf_cr.eq]
  exact Text32.as_if_lgammaf_cr.computes E x

theorem as_if_j0f_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_j0f_cr") [.w x] =
      some [.w (MathCore.as_if_j0f_cr x)] := by
  rw [Text32.as_if_j0f_cr.eq]
  exact Text32.as_if_j0f_cr.computes E x

theorem as_if_j1f_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_j1f_cr") [.w x] =
      some [.w (MathCore.as_if_j1f_cr x)] := by
  rw [Text32.as_if_j1f_cr.eq]
  exact Text32.as_if_j1f_cr.computes E x

theorem as_if_y0f_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_y0f_cr") [.w x] =
      some [.w (MathCore.as_if_y0f_cr x)] := by
  rw [Text32.as_if_y0f_cr.eq]
  exact Text32.as_if_y0f_cr.computes E x

theorem as_if_y1f_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_y1f_cr") [.w x] =
      some [.w (MathCore.as_if_y1f_cr x)] := by
  rw [Text32.as_if_y1f_cr.eq]
  exact Text32.as_if_y1f_cr.computes E x

theorem as_if_i0f_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_i0f_cr") [.w x] =
      some [.w (MathCore.as_if_i0f_cr x)] := by
  rw [Text32.as_if_i0f_cr.eq]
  exact Text32.as_if_i0f_cr.computes E x

theorem as_if_i1f_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_i1f_cr") [.w x] =
      some [.w (MathCore.as_if_i1f_cr x)] := by
  rw [Text32.as_if_i1f_cr.eq]
  exact Text32.as_if_i1f_cr.computes E x

theorem as_if_i0ef_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_i0ef_cr") [.w x] =
      some [.w (MathCore.as_if_i0ef_cr x)] := by
  rw [Text32.as_if_i0ef_cr.eq]
  exact Text32.as_if_i0ef_cr.computes E x

theorem as_if_i1ef_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_i1ef_cr") [.w x] =
      some [.w (MathCore.as_if_i1ef_cr x)] := by
  rw [Text32.as_if_i1ef_cr.eq]
  exact Text32.as_if_i1ef_cr.computes E x

theorem as_if_k0f_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_k0f_cr") [.w x] =
      some [.w (MathCore.as_if_k0f_cr x)] := by
  rw [Text32.as_if_k0f_cr.eq]
  exact Text32.as_if_k0f_cr.computes E x

theorem as_if_k1f_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_k1f_cr") [.w x] =
      some [.w (MathCore.as_if_k1f_cr x)] := by
  rw [Text32.as_if_k1f_cr.eq]
  exact Text32.as_if_k1f_cr.computes E x

theorem as_if_k0ef_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_k0ef_cr") [.w x] =
      some [.w (MathCore.as_if_k0ef_cr x)] := by
  rw [Text32.as_if_k0ef_cr.eq]
  exact Text32.as_if_k0ef_cr.computes E x

theorem as_if_k1ef_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_k1ef_cr") [.w x] =
      some [.w (MathCore.as_if_k1ef_cr x)] := by
  rw [Text32.as_if_k1ef_cr.eq]
  exact Text32.as_if_k1ef_cr.computes E x

theorem as_if_sincf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_sincf_cr") [.w x] =
      some [.w (MathCore.as_if_sincf_cr x)] := by
  rw [Text32.as_if_sincf_cr.eq]
  exact Text32.as_if_sincf_cr.computes E x

theorem as_if_logitf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_logitf_cr") [.w x] =
      some [.w (MathCore.as_if_logitf_cr x)] := by
  rw [Text32.as_if_logitf_cr.eq]
  exact Text32.as_if_logitf_cr.computes E x

theorem as_if_log1mexpf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_log1mexpf_cr") [.w x] =
      some [.w (MathCore.as_if_log1mexpf_cr x)] := by
  rw [Text32.as_if_log1mexpf_cr.eq]
  exact Text32.as_if_log1mexpf_cr.computes E x

theorem as_if_digammaf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_digammaf_cr") [.w x] =
      some [.w (MathCore.as_if_digammaf_cr x)] := by
  rw [Text32.as_if_digammaf_cr.eq]
  exact Text32.as_if_digammaf_cr.computes E x

theorem as_if_trigammaf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_trigammaf_cr") [.w x] =
      some [.w (MathCore.as_if_trigammaf_cr x)] := by
  rw [Text32.as_if_trigammaf_cr.eq]
  exact Text32.as_if_trigammaf_cr.computes E x

theorem as_if_logndtrf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_logndtrf_cr") [.w x] =
      some [.w (MathCore.as_if_logndtrf_cr x)] := by
  rw [Text32.as_if_logndtrf_cr.eq]
  exact Text32.as_if_logndtrf_cr.computes E x

theorem as_if_exprelf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_exprelf_cr") [.w x] =
      some [.w (MathCore.as_if_exprelf_cr x)] := by
  rw [Text32.as_if_exprelf_cr.eq]
  exact Text32.as_if_exprelf_cr.computes E x

theorem as_if_logerfcf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_logerfcf_cr") [.w x] =
      some [.w (MathCore.as_if_logerfcf_cr x)] := by
  rw [Text32.as_if_logerfcf_cr.eq]
  exact Text32.as_if_logerfcf_cr.computes E x

theorem as_if_lambert_w0f_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_lambert_w0f_cr") [.w x] =
      some [.w (MathCore.as_if_lambert_w0f_cr x)] := by
  rw [Text32.as_if_lambert_w0f_cr.eq]
  exact Text32.as_if_lambert_w0f_cr.computes E x

theorem as_if_cloglogf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_cloglogf_cr") [.w x] =
      some [.w (MathCore.as_if_cloglogf_cr x)] := by
  rw [Text32.as_if_cloglogf_cr.eq]
  exact Text32.as_if_cloglogf_cr.computes E x

theorem as_if_invcloglogf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_invcloglogf_cr") [.w x] =
      some [.w (MathCore.as_if_invcloglogf_cr x)] := by
  rw [Text32.as_if_invcloglogf_cr.eq]
  exact Text32.as_if_invcloglogf_cr.computes E x

theorem as_if_softsignf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_softsignf_cr") [.w x] =
      some [.w (MathCore.as_if_softsignf_cr x)] := by
  rw [Text32.as_if_softsignf_cr.eq]
  exact Text32.as_if_softsignf_cr.computes E x

theorem as_if_e1f_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_e1f_cr") [.w x] =
      some [.w (MathCore.as_if_e1f_cr x)] := by
  rw [Text32.as_if_e1f_cr.eq]
  exact Text32.as_if_e1f_cr.computes E x

theorem as_if_e1ef_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_e1ef_cr") [.w x] =
      some [.w (MathCore.as_if_e1ef_cr x)] := by
  rw [Text32.as_if_e1ef_cr.eq]
  exact Text32.as_if_e1ef_cr.computes E x

theorem as_if_eluf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_eluf_cr") [.w x] =
      some [.w (MathCore.as_if_eluf_cr x)] := by
  rw [Text32.as_if_eluf_cr.eq]
  exact Text32.as_if_eluf_cr.computes E x

theorem as_if_seluf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_seluf_cr") [.w x] =
      some [.w (MathCore.as_if_seluf_cr x)] := by
  rw [Text32.as_if_seluf_cr.eq]
  exact Text32.as_if_seluf_cr.computes E x

theorem as_if_invsoftplusf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_invsoftplusf_cr") [.w x] =
      some [.w (MathCore.as_if_invsoftplusf_cr x)] := by
  rw [Text32.as_if_invsoftplusf_cr.eq]
  exact Text32.as_if_invsoftplusf_cr.computes E x

theorem as_if_exp_neg_sqf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_exp_neg_sqf_cr") [.w x] =
      some [.w (MathCore.as_if_exp_neg_sqf_cr x)] := by
  rw [Text32.as_if_exp_neg_sqf_cr.eq]
  exact Text32.as_if_exp_neg_sqf_cr.computes E x

theorem as_if_gelu_tanhf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_gelu_tanhf_cr") [.w x] =
      some [.w (MathCore.as_if_gelu_tanhf_cr x)] := by
  rw [Text32.as_if_gelu_tanhf_cr.eq]
  exact Text32.as_if_gelu_tanhf_cr.computes E x

theorem as_if_logcoshf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_logcoshf_cr") [.w x] =
      some [.w (MathCore.as_if_logcoshf_cr x)] := by
  rw [Text32.as_if_logcoshf_cr.eq]
  exact Text32.as_if_logcoshf_cr.computes E x

theorem as_if_dawsnf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_dawsnf_cr") [.w x] =
      some [.w (MathCore.as_if_dawsnf_cr x)] := by
  rw [Text32.as_if_dawsnf_cr.eq]
  exact Text32.as_if_dawsnf_cr.computes E x

theorem as_if_rsqrt1pf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_rsqrt1pf_cr") [.w x] =
      some [.w (MathCore.as_if_rsqrt1pf_cr x)] := by
  rw [Text32.as_if_rsqrt1pf_cr.eq]
  exact Text32.as_if_rsqrt1pf_cr.computes E x

theorem as_if_sqrt1pm1f_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_sqrt1pm1f_cr") [.w x] =
      some [.w (MathCore.as_if_sqrt1pm1f_cr x)] := by
  rw [Text32.as_if_sqrt1pm1f_cr.eq]
  exact Text32.as_if_sqrt1pm1f_cr.computes E x

theorem as_if_hypot1f_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_hypot1f_cr") [.w x] =
      some [.w (MathCore.as_if_hypot1f_cr x)] := by
  rw [Text32.as_if_hypot1f_cr.eq]
  exact Text32.as_if_hypot1f_cr.computes E x

theorem as_if_log1p_div_xf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_log1p_div_xf_cr") [.w x] =
      some [.w (MathCore.as_if_log1p_div_xf_cr x)] := by
  rw [Text32.as_if_log1p_div_xf_cr.eq]
  exact Text32.as_if_log1p_div_xf_cr.computes E x

theorem as_if_tanh_over_xf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_tanh_over_xf_cr") [.w x] =
      some [.w (MathCore.as_if_tanh_over_xf_cr x)] := by
  rw [Text32.as_if_tanh_over_xf_cr.eq]
  exact Text32.as_if_tanh_over_xf_cr.computes E x

theorem as_if_atan_over_xf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_atan_over_xf_cr") [.w x] =
      some [.w (MathCore.as_if_atan_over_xf_cr x)] := by
  rw [Text32.as_if_atan_over_xf_cr.eq]
  exact Text32.as_if_atan_over_xf_cr.computes E x

theorem as_if_sinh_over_xf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_sinh_over_xf_cr") [.w x] =
      some [.w (MathCore.as_if_sinh_over_xf_cr x)] := by
  rw [Text32.as_if_sinh_over_xf_cr.eq]
  exact Text32.as_if_sinh_over_xf_cr.computes E x

theorem as_if_sigmoid_derivf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_sigmoid_derivf_cr") [.w x] =
      some [.w (MathCore.as_if_sigmoid_derivf_cr x)] := by
  rw [Text32.as_if_sigmoid_derivf_cr.eq]
  exact Text32.as_if_sigmoid_derivf_cr.computes E x

theorem as_if_tanh_derivf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_tanh_derivf_cr") [.w x] =
      some [.w (MathCore.as_if_tanh_derivf_cr x)] := by
  rw [Text32.as_if_tanh_derivf_cr.eq]
  exact Text32.as_if_tanh_derivf_cr.computes E x

theorem as_if_coshm1f_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_coshm1f_cr") [.w x] =
      some [.w (MathCore.as_if_coshm1f_cr x)] := by
  rw [Text32.as_if_coshm1f_cr.eq]
  exact Text32.as_if_coshm1f_cr.computes E x

theorem as_if_lorentz_gammaf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_lorentz_gammaf_cr") [.w x] =
      some [.w (MathCore.as_if_lorentz_gammaf_cr x)] := by
  rw [Text32.as_if_lorentz_gammaf_cr.eq]
  exact Text32.as_if_lorentz_gammaf_cr.computes E x

theorem as_if_norm_pdf_f_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_norm_pdf_f_cr") [.w x] =
      some [.w (MathCore.as_if_norm_pdf_f_cr x)] := by
  rw [Text32.as_if_norm_pdf_f_cr.eq]
  exact Text32.as_if_norm_pdf_f_cr.computes E x

theorem as_if_log_norm_pdf_f_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_log_norm_pdf_f_cr") [.w x] =
      some [.w (MathCore.as_if_log_norm_pdf_f_cr x)] := by
  rw [Text32.as_if_log_norm_pdf_f_cr.eq]
  exact Text32.as_if_log_norm_pdf_f_cr.computes E x

theorem as_if_cauchy_cdff_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_cauchy_cdff_cr") [.w x] =
      some [.w (MathCore.as_if_cauchy_cdff_cr x)] := by
  rw [Text32.as_if_cauchy_cdff_cr.eq]
  exact Text32.as_if_cauchy_cdff_cr.computes E x

theorem as_if_cauchy_pdff_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_cauchy_pdff_cr") [.w x] =
      some [.w (MathCore.as_if_cauchy_pdff_cr x)] := by
  rw [Text32.as_if_cauchy_pdff_cr.eq]
  exact Text32.as_if_cauchy_pdff_cr.computes E x

theorem as_if_log_cauchy_pdff_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_log_cauchy_pdff_cr") [.w x] =
      some [.w (MathCore.as_if_log_cauchy_pdff_cr x)] := by
  rw [Text32.as_if_log_cauchy_pdff_cr.eq]
  exact Text32.as_if_log_cauchy_pdff_cr.computes E x

theorem as_if_laplace_cdff_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_laplace_cdff_cr") [.w x] =
      some [.w (MathCore.as_if_laplace_cdff_cr x)] := by
  rw [Text32.as_if_laplace_cdff_cr.eq]
  exact Text32.as_if_laplace_cdff_cr.computes E x

theorem as_if_gumbel_cdff_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_gumbel_cdff_cr") [.w x] =
      some [.w (MathCore.as_if_gumbel_cdff_cr x)] := by
  rw [Text32.as_if_gumbel_cdff_cr.eq]
  exact Text32.as_if_gumbel_cdff_cr.computes E x

theorem as_if_sechf_cr_text (E : Free) (x : BitVec 32) :
    run E Text32.module (txt% "@as_if_sechf_cr") [.w x] =
      some [.w (MathCore.as_if_sechf_cr x)] := by
  rw [Text32.as_if_sechf_cr.eq]
  exact Text32.as_if_sechf_cr.computes E x

end AsIf.TPU.HLO
