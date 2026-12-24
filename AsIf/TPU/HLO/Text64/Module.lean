import AsIf.TPU.HLO.Text64.Acos
import AsIf.TPU.HLO.Text64.Acosh
import AsIf.TPU.HLO.Text64.Acospi
import AsIf.TPU.HLO.Text64.ArcCore
import AsIf.TPU.HLO.Text64.Asin
import AsIf.TPU.HLO.Text64.Asinh
import AsIf.TPU.HLO.Text64.Asinpi
import AsIf.TPU.HLO.Text64.Atan
import AsIf.TPU.HLO.Text64.Atan2
import AsIf.TPU.HLO.Text64.Atan2f
import AsIf.TPU.HLO.Text64.AtanCore
import AsIf.TPU.HLO.Text64.Atanh
import AsIf.TPU.HLO.Text64.Atanpi
import AsIf.TPU.HLO.Text64.Base
import AsIf.TPU.HLO.Text64.Cbrt
import AsIf.TPU.HLO.Text64.Cos
import AsIf.TPU.HLO.Text64.Cosh
import AsIf.TPU.HLO.Text64.Cospi
import AsIf.TPU.HLO.Text64.Dd
import AsIf.TPU.HLO.Text64.DdRound
import AsIf.TPU.HLO.Text64.Exp
import AsIf.TPU.HLO.Text64.Exp10
import AsIf.TPU.HLO.Text64.Exp2
import AsIf.TPU.HLO.Text64.ExpCore
import AsIf.TPU.HLO.Text64.Expm1
import AsIf.TPU.HLO.Text64.Expm1Core
import AsIf.TPU.HLO.Text64.Fma
import AsIf.TPU.HLO.Text64.FmaCore
import AsIf.TPU.HLO.Text64.Fmaf
import AsIf.TPU.HLO.Text64.Fmod
import AsIf.TPU.HLO.Text64.Fmodf
import AsIf.TPU.HLO.Text64.HyperNear
import AsIf.TPU.HLO.Text64.Hypot
import AsIf.TPU.HLO.Text64.Hypotf
import AsIf.TPU.HLO.Text64.Limbs
import AsIf.TPU.HLO.Text64.LnSide
import AsIf.TPU.HLO.Text64.Log
import AsIf.TPU.HLO.Text64.Log10
import AsIf.TPU.HLO.Text64.Log1p
import AsIf.TPU.HLO.Text64.Log2
import AsIf.TPU.HLO.Text64.LogCore
import AsIf.TPU.HLO.Text64.LogDd
import AsIf.TPU.HLO.Text64.LogRound
import AsIf.TPU.HLO.Text64.Pow
import AsIf.TPU.HLO.Text64.PowCore
import AsIf.TPU.HLO.Text64.PowNear
import AsIf.TPU.HLO.Text64.PowerRound
import AsIf.TPU.HLO.Text64.Powf
import AsIf.TPU.HLO.Text64.PowfNear
import AsIf.TPU.HLO.Text64.Round
import AsIf.TPU.HLO.Text64.Rsqrt
import AsIf.TPU.HLO.Text64.Sin
import AsIf.TPU.HLO.Text64.Sinh
import AsIf.TPU.HLO.Text64.Sinpi
import AsIf.TPU.HLO.Text64.Soft32
import AsIf.TPU.HLO.Text64.Soft64
import AsIf.TPU.HLO.Text64.Tan
import AsIf.TPU.HLO.Text64.TanCore
import AsIf.TPU.HLO.Text64.Tanh
import AsIf.TPU.HLO.Text64.Tanpi
import AsIf.TPU.HLO.Text64.TrigCore
import AsIf.TPU.HLO.Text64.TrigReduce
import AsIf.TPU.HLO.Text64.TrigTurn
import AsIf.TPU.HLO.Text64.Wide
import AsIf.TPU.HLO.Text64.Words

/-!
The module of `kernels/tpu/hlo/math64.mlir`, and what its public functions compute in each lane.
Written by `tools/hlo_lean.py`. Do not edit.

`run E M g a` is what the text says about the function `g` of the module `M` for the arguments
`a` (Sem.lean), for every choice `E` of what StableHLO leaves open. An `Option` is a flag and a
word, and the word counts if the flag is set.
-/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_library Text64 r#"!b = tensor<1048576xi1>
!w = tensor<1048576xui32>
!d = tensor<1048576xui64>
!s = tensor<1048576xi32>
!l = tensor<1048576xi64>
!w1 = tensor<1048576x1xui32>
!d1 = tensor<1048576x1xui64>
#row = #stablehlo.gather<collapsed_slice_dims = [0], start_index_map = [0], index_vector_dim = 1>
"# [
  soft_nan,
  asif_m64_normalize,
  soft_term,
  u128_shr,
  u128_shl,
  asif_m64_shift_odd,
  u128_add,
  u128_lt,
  u128_sub,
  asif_m64_add_odd,
  soft_sum,
  asif_m64_zeros,
  asif_m64_round_even,
  soft_store,
  soft_add,
  u64_mul_wide,
  soft_product,
  soft_mul,
  soft_fma,
  asif_m64_cbrt_guess,
  asif_m64_mul_high,
  asif_m64_cbrt_above,
  asif_m64_cbrt_search,
  as_if_cbrt_cr,
  soft_sqrt,
  soft_div,
  asif_m64_rsqrt_guess,
  asif_m64_rsqrt_above,
  asif_m64_rsqrt_search,
  as_if_rsqrt_cr,
  as_if_fma_cr,
  u128_divide,
  asif_m64_wide_mod,
  asif_m64_exact_code,
  as_if_fmod_cr,
  asif_m64_hypot_sum,
  soft_integer,
  soft_of_u64,
  soft_sub,
  soft_ordered,
  soft_key,
  soft_lt,
  asif_m64_hypot_guess,
  asif_m64_hypot_above,
  asif_m64_hypot_search,
  as_if_hypot_cr,
  soft_widen,
  asif_m64_two_sum,
  soft_narrow,
  as_if_fmaf_cr,
  soft32_nan,
  soft32_part,
  soft32_high,
  soft32_odd,
  soft32_store,
  soft32_place,
  soft32_mul,
  soft32_div,
  asif_m64_shift_mod,
  as_if_fmodf_cr,
  soft32_add,
  as_if_hypotf_cr,
  soft_le,
  soft_rint,
  soft_to_i64,
  soft_to_i32,
  asif_m64_fast_two_sum,
  asif_m64_two_prod,
  asif_m64_exp_core,
  soft_eq,
  asif_m64_to_fix,
  asif_m64_halves,
  asif_m64_nearest,
  asif_m64_mid,
  asif_m64_power_hard_0,
  asif_m64_power_round_0,
  as_if_exp_cr_0,
  as_if_exp2_cr_0,
  as_if_exp10_cr_0,
  asif_m64_exp_parts,
  asif_m64_dd_code,
  asif_m64_exp_far,
  asif_m64_expm1_ratio,
  asif_m64_dd_mul_d,
  asif_m64_dd_norm,
  asif_m64_expm1_core,
  asif_m64_dd_near,
  asif_m64_expm1_guess,
  as_if_expm1_cr_0,
  asif_m64_log_special,
  soft_of_i64,
  asif_m64_ln_reduce,
  asif_m64_ln_tail,
  asif_m64_ln,
  asif_m64_log_exact_0,
  as_if_log_cr_0,
  as_if_log2_cr_0,
  as_if_log10_cr_0,
  asif_m64_log1p_ratio,
  asif_m64_log_dd,
  asif_m64_log1p_dd,
  asif_m64_log1p_guess,
  as_if_log1p_cr_0,
  asif_m64_turn_bits,
  asif_m64_quarter_turns,
  asif_m64_sine_core,
  asif_m64_sine_hard,
  asif_m64_sine_round,
  as_if_sin_cr_0,
  as_if_cos_cr_0,
  asif_m64_dd_div,
  asif_m64_tan_guess,
  as_if_tan_cr_0,
  asif_m64_half_turns,
  asif_m64_sinpi_tiny,
  asif_m64_sinpi_guess,
  as_if_sinpi_cr_0,
  as_if_cospi_cr_0,
  asif_m64_tanpi_guess,
  as_if_tanpi_cr_0,
  asif_m64_dd_sqrt,
  asif_m64_atan_leg,
  asif_m64_atan_unit,
  asif_m64_atan_turn,
  asif_m64_atan_core,
  as_if_asin_cr_0,
  as_if_acos_cr_0,
  asif_m64_atan_word,
  as_if_atan_cr_0,
  asif_m64_atanpi_tiny,
  asif_m64_dd_mul,
  asif_m64_atan_half_turns,
  as_if_asinpi_cr_0,
  as_if_acospi_cr_0,
  as_if_atanpi_cr_0,
  asif_m64_dd_add,
  asif_m64_sinh_dd,
  as_if_sinh_cr_0,
  asif_m64_exp_dd,
  asif_m64_cosh_dd,
  as_if_cosh_cr_0,
  asif_m64_tanh_dd,
  as_if_tanh_cr_0,
  asif_m64_asinh_core,
  asif_m64_ln_twice,
  as_if_asinh_cr_0,
  asif_m64_acosh_special,
  asif_m64_acosh_core,
  as_if_acosh_cr_0,
  asif_m64_atanh_core,
  as_if_atanh_cr_0,
  asif_m64_atan2_limit,
  asif_m64_atan2_tiny,
  asif_m64_atan2_angle_0,
  as_if_atan2_cr_0,
  asif_m64_parity64,
  asif_m64_pow_tail,
  asif_m64_pow_ln,
  asif_m64_pow_exp,
  asif_m64_split64,
  asif_m64_mul_limb_32,
  asif_m64_pow_tie,
  asif_m64_pow_near_0,
  as_if_pow_cr_0,
  asif_m64_parity32,
  soft32_sub,
  asif_m64_widen32,
  asif_m64_exp_near,
  asif_m64_split32,
  asif_m64_mul_limb_8,
  asif_m64_powf_tie,
  asif_m64_powf_near_0,
  as_if_powf_cr_0,
  asif_m64_atan2_edge,
  soft_of_u32,
  asif_m64_atan_series,
  asif_m64_atan2_fast,
  asif_m64_atan2_slow_0,
  as_if_atan2f_cr_0,
  asif_m64_ln_ratio_7,
  asif_m64_div_limb_7,
  asif_m64_mul_limb_7,
  asif_m64_copy_7,
  asif_m64_add_7,
  asif_m64_mul_5,
  asif_m64_two_atanh_27_7,
  asif_m64_ln_mantissa_7,
  asif_m64_shr_7,
  asif_m64_ln_term_7,
  asif_m64_ln_abs,
  asif_m64_sub_7,
  asif_m64_ln_try_7,
  asif_m64_ln_side_1,
  asif_m64_power_near_1,
  asif_m64_power_hard_1,
  asif_m64_power_round_1,
  as_if_exp_cr_1,
  as_if_exp2_cr_1,
  as_if_exp10_cr_1,
  asif_m64_log_exact_1,
  as_if_log_cr_1,
  as_if_log2_cr_1,
  as_if_log10_cr_1]

theorem as_if_cbrt_cr_text (E : Free) (x : BitVec 64) :
    run E Text64.module (txt% "@as_if_cbrt_cr") [.d x] =
      some [.d (Math64.as_if_cbrt_cr x)] := by
  rw [Text64.as_if_cbrt_cr.eq]
  exact Text64.as_if_cbrt_cr.computes E x

theorem as_if_rsqrt_cr_text (E : Free) (x : BitVec 64) :
    run E Text64.module (txt% "@as_if_rsqrt_cr") [.d x] =
      some [.d (Math64.as_if_rsqrt_cr x)] := by
  rw [Text64.as_if_rsqrt_cr.eq]
  exact Text64.as_if_rsqrt_cr.computes E x

theorem as_if_fma_cr_text (E : Free) (x y z : BitVec 64) :
    run E Text64.module (txt% "@as_if_fma_cr") [.d x, .d y, .d z] =
      some [.d (Math64.as_if_fma_cr x y z)] := by
  rw [Text64.as_if_fma_cr.eq]
  exact Text64.as_if_fma_cr.computes E x y z

theorem as_if_fmod_cr_text (E : Free) (x y : BitVec 64) :
    run E Text64.module (txt% "@as_if_fmod_cr") [.d x, .d y] =
      some [.d (Math64.as_if_fmod_cr x y)] := by
  rw [Text64.as_if_fmod_cr.eq]
  exact Text64.as_if_fmod_cr.computes E x y

theorem as_if_hypot_cr_text (E : Free) (x y : BitVec 64) :
    run E Text64.module (txt% "@as_if_hypot_cr") [.d x, .d y] =
      some [.d (Math64.as_if_hypot_cr x y)] := by
  rw [Text64.as_if_hypot_cr.eq]
  exact Text64.as_if_hypot_cr.computes E x y

theorem as_if_fmaf_cr_text (E : Free) (x y z : BitVec 32) :
    run E Text64.module (txt% "@as_if_fmaf_cr") [.w x, .w y, .w z] =
      some [.w (Math64.as_if_fmaf_cr x y z)] := by
  rw [Text64.as_if_fmaf_cr.eq]
  exact Text64.as_if_fmaf_cr.computes E x y z

theorem as_if_fmodf_cr_text (E : Free) (x y : BitVec 32) :
    run E Text64.module (txt% "@as_if_fmodf_cr") [.w x, .w y] =
      some [.w (Math64.as_if_fmodf_cr x y)] := by
  rw [Text64.as_if_fmodf_cr.eq]
  exact Text64.as_if_fmodf_cr.computes E x y

theorem as_if_hypotf_cr_text (E : Free) (x y : BitVec 32) :
    run E Text64.module (txt% "@as_if_hypotf_cr") [.w x, .w y] =
      some [.w (Math64.as_if_hypotf_cr x y)] := by
  rw [Text64.as_if_hypotf_cr.eq]
  exact Text64.as_if_hypotf_cr.computes E x y

theorem as_if_exp_cr_0_text (E : Free) (x : BitVec 64) : ∃ b v,
    run E Text64.module (txt% "@as_if_exp_cr_0") [.d x] = some [.b b, .d v] ∧
      Math64.as_if_exp_cr 0 x = opt b v :=
  ⟨_, _, Text64.as_if_exp_cr_0.computes E x, Text64.as_if_exp_cr_0.eq x⟩

theorem as_if_exp2_cr_0_text (E : Free) (x : BitVec 64) : ∃ b v,
    run E Text64.module (txt% "@as_if_exp2_cr_0") [.d x] = some [.b b, .d v] ∧
      Math64.as_if_exp2_cr 0 x = opt b v :=
  ⟨_, _, Text64.as_if_exp2_cr_0.computes E x, Text64.as_if_exp2_cr_0.eq x⟩

theorem as_if_exp10_cr_0_text (E : Free) (x : BitVec 64) : ∃ b v,
    run E Text64.module (txt% "@as_if_exp10_cr_0") [.d x] = some [.b b, .d v] ∧
      Math64.as_if_exp10_cr 0 x = opt b v :=
  ⟨_, _, Text64.as_if_exp10_cr_0.computes E x, Text64.as_if_exp10_cr_0.eq x⟩

theorem as_if_expm1_cr_0_text (E : Free) (x : BitVec 64) : ∃ b v,
    run E Text64.module (txt% "@as_if_expm1_cr_0") [.d x] = some [.b b, .d v] ∧
      Math64.as_if_expm1_cr 0 x = opt b v :=
  ⟨_, _, Text64.as_if_expm1_cr_0.computes E x, Text64.as_if_expm1_cr_0.eq x⟩

theorem as_if_log_cr_0_text (E : Free) (x : BitVec 64) : ∃ b v,
    run E Text64.module (txt% "@as_if_log_cr_0") [.d x] = some [.b b, .d v] ∧
      Math64.as_if_log_cr 0 x = opt b v :=
  ⟨_, _, Text64.as_if_log_cr_0.computes E x, Text64.as_if_log_cr_0.eq x⟩

theorem as_if_log2_cr_0_text (E : Free) (x : BitVec 64) : ∃ b v,
    run E Text64.module (txt% "@as_if_log2_cr_0") [.d x] = some [.b b, .d v] ∧
      Math64.as_if_log2_cr 0 x = opt b v :=
  ⟨_, _, Text64.as_if_log2_cr_0.computes E x, Text64.as_if_log2_cr_0.eq x⟩

theorem as_if_log10_cr_0_text (E : Free) (x : BitVec 64) : ∃ b v,
    run E Text64.module (txt% "@as_if_log10_cr_0") [.d x] = some [.b b, .d v] ∧
      Math64.as_if_log10_cr 0 x = opt b v :=
  ⟨_, _, Text64.as_if_log10_cr_0.computes E x, Text64.as_if_log10_cr_0.eq x⟩

theorem as_if_log1p_cr_0_text (E : Free) (x : BitVec 64) : ∃ b v,
    run E Text64.module (txt% "@as_if_log1p_cr_0") [.d x] = some [.b b, .d v] ∧
      Math64.as_if_log1p_cr 0 x = opt b v :=
  ⟨_, _, Text64.as_if_log1p_cr_0.computes E x, Text64.as_if_log1p_cr_0.eq x⟩

theorem as_if_sin_cr_0_text (E : Free) (x : BitVec 64) : ∃ b v,
    run E Text64.module (txt% "@as_if_sin_cr_0") [.d x] = some [.b b, .d v] ∧
      Math64.as_if_sin_cr 0 x = opt b v :=
  ⟨_, _, Text64.as_if_sin_cr_0.computes E x, Text64.as_if_sin_cr_0.eq x⟩

theorem as_if_cos_cr_0_text (E : Free) (x : BitVec 64) : ∃ b v,
    run E Text64.module (txt% "@as_if_cos_cr_0") [.d x] = some [.b b, .d v] ∧
      Math64.as_if_cos_cr 0 x = opt b v :=
  ⟨_, _, Text64.as_if_cos_cr_0.computes E x, Text64.as_if_cos_cr_0.eq x⟩

theorem as_if_tan_cr_0_text (E : Free) (x : BitVec 64) : ∃ b v,
    run E Text64.module (txt% "@as_if_tan_cr_0") [.d x] = some [.b b, .d v] ∧
      Math64.as_if_tan_cr 0 x = opt b v :=
  ⟨_, _, Text64.as_if_tan_cr_0.computes E x, Text64.as_if_tan_cr_0.eq x⟩

theorem as_if_sinpi_cr_0_text (E : Free) (x : BitVec 64) : ∃ b v,
    run E Text64.module (txt% "@as_if_sinpi_cr_0") [.d x] = some [.b b, .d v] ∧
      Math64.as_if_sinpi_cr 0 x = opt b v :=
  ⟨_, _, Text64.as_if_sinpi_cr_0.computes E x, Text64.as_if_sinpi_cr_0.eq x⟩

theorem as_if_cospi_cr_0_text (E : Free) (x : BitVec 64) : ∃ b v,
    run E Text64.module (txt% "@as_if_cospi_cr_0") [.d x] = some [.b b, .d v] ∧
      Math64.as_if_cospi_cr 0 x = opt b v :=
  ⟨_, _, Text64.as_if_cospi_cr_0.computes E x, Text64.as_if_cospi_cr_0.eq x⟩

theorem as_if_tanpi_cr_0_text (E : Free) (x : BitVec 64) : ∃ b v,
    run E Text64.module (txt% "@as_if_tanpi_cr_0") [.d x] = some [.b b, .d v] ∧
      Math64.as_if_tanpi_cr 0 x = opt b v :=
  ⟨_, _, Text64.as_if_tanpi_cr_0.computes E x, Text64.as_if_tanpi_cr_0.eq x⟩

theorem as_if_asin_cr_0_text (E : Free) (x : BitVec 64) : ∃ b v,
    run E Text64.module (txt% "@as_if_asin_cr_0") [.d x] = some [.b b, .d v] ∧
      Math64.as_if_asin_cr 0 x = opt b v :=
  ⟨_, _, Text64.as_if_asin_cr_0.computes E x, Text64.as_if_asin_cr_0.eq x⟩

theorem as_if_acos_cr_0_text (E : Free) (x : BitVec 64) : ∃ b v,
    run E Text64.module (txt% "@as_if_acos_cr_0") [.d x] = some [.b b, .d v] ∧
      Math64.as_if_acos_cr 0 x = opt b v :=
  ⟨_, _, Text64.as_if_acos_cr_0.computes E x, Text64.as_if_acos_cr_0.eq x⟩

theorem as_if_atan_cr_0_text (E : Free) (x : BitVec 64) : ∃ b v,
    run E Text64.module (txt% "@as_if_atan_cr_0") [.d x] = some [.b b, .d v] ∧
      Math64.as_if_atan_cr 0 x = opt b v :=
  ⟨_, _, Text64.as_if_atan_cr_0.computes E x, Text64.as_if_atan_cr_0.eq x⟩

theorem as_if_asinpi_cr_0_text (E : Free) (x : BitVec 64) : ∃ b v,
    run E Text64.module (txt% "@as_if_asinpi_cr_0") [.d x] = some [.b b, .d v] ∧
      Math64.as_if_asinpi_cr 0 x = opt b v :=
  ⟨_, _, Text64.as_if_asinpi_cr_0.computes E x, Text64.as_if_asinpi_cr_0.eq x⟩

theorem as_if_acospi_cr_0_text (E : Free) (x : BitVec 64) : ∃ b v,
    run E Text64.module (txt% "@as_if_acospi_cr_0") [.d x] = some [.b b, .d v] ∧
      Math64.as_if_acospi_cr 0 x = opt b v :=
  ⟨_, _, Text64.as_if_acospi_cr_0.computes E x, Text64.as_if_acospi_cr_0.eq x⟩

theorem as_if_atanpi_cr_0_text (E : Free) (x : BitVec 64) : ∃ b v,
    run E Text64.module (txt% "@as_if_atanpi_cr_0") [.d x] = some [.b b, .d v] ∧
      Math64.as_if_atanpi_cr 0 x = opt b v :=
  ⟨_, _, Text64.as_if_atanpi_cr_0.computes E x, Text64.as_if_atanpi_cr_0.eq x⟩

theorem as_if_sinh_cr_0_text (E : Free) (x : BitVec 64) : ∃ b v,
    run E Text64.module (txt% "@as_if_sinh_cr_0") [.d x] = some [.b b, .d v] ∧
      Math64.as_if_sinh_cr 0 x = opt b v :=
  ⟨_, _, Text64.as_if_sinh_cr_0.computes E x, Text64.as_if_sinh_cr_0.eq x⟩

theorem as_if_cosh_cr_0_text (E : Free) (x : BitVec 64) : ∃ b v,
    run E Text64.module (txt% "@as_if_cosh_cr_0") [.d x] = some [.b b, .d v] ∧
      Math64.as_if_cosh_cr 0 x = opt b v :=
  ⟨_, _, Text64.as_if_cosh_cr_0.computes E x, Text64.as_if_cosh_cr_0.eq x⟩

theorem as_if_tanh_cr_0_text (E : Free) (x : BitVec 64) : ∃ b v,
    run E Text64.module (txt% "@as_if_tanh_cr_0") [.d x] = some [.b b, .d v] ∧
      Math64.as_if_tanh_cr 0 x = opt b v :=
  ⟨_, _, Text64.as_if_tanh_cr_0.computes E x, Text64.as_if_tanh_cr_0.eq x⟩

theorem as_if_asinh_cr_0_text (E : Free) (x : BitVec 64) : ∃ b v,
    run E Text64.module (txt% "@as_if_asinh_cr_0") [.d x] = some [.b b, .d v] ∧
      Math64.as_if_asinh_cr 0 x = opt b v :=
  ⟨_, _, Text64.as_if_asinh_cr_0.computes E x, Text64.as_if_asinh_cr_0.eq x⟩

theorem as_if_acosh_cr_0_text (E : Free) (x : BitVec 64) : ∃ b v,
    run E Text64.module (txt% "@as_if_acosh_cr_0") [.d x] = some [.b b, .d v] ∧
      Math64.as_if_acosh_cr 0 x = opt b v :=
  ⟨_, _, Text64.as_if_acosh_cr_0.computes E x, Text64.as_if_acosh_cr_0.eq x⟩

theorem as_if_atanh_cr_0_text (E : Free) (x : BitVec 64) : ∃ b v,
    run E Text64.module (txt% "@as_if_atanh_cr_0") [.d x] = some [.b b, .d v] ∧
      Math64.as_if_atanh_cr 0 x = opt b v :=
  ⟨_, _, Text64.as_if_atanh_cr_0.computes E x, Text64.as_if_atanh_cr_0.eq x⟩

theorem as_if_atan2_cr_0_text (E : Free) (x y : BitVec 64) : ∃ b v,
    run E Text64.module (txt% "@as_if_atan2_cr_0") [.d x, .d y] = some [.b b, .d v] ∧
      Math64.as_if_atan2_cr 0 x y = opt b v :=
  ⟨_, _, Text64.as_if_atan2_cr_0.computes E x y, Text64.as_if_atan2_cr_0.eq x y⟩

theorem as_if_pow_cr_0_text (E : Free) (x y : BitVec 64) : ∃ b v,
    run E Text64.module (txt% "@as_if_pow_cr_0") [.d x, .d y] = some [.b b, .d v] ∧
      Math64.as_if_pow_cr 0 x y = opt b v :=
  ⟨_, _, Text64.as_if_pow_cr_0.computes E x y, Text64.as_if_pow_cr_0.eq x y⟩

theorem as_if_powf_cr_0_text (E : Free) (x y : BitVec 32) : ∃ b v,
    run E Text64.module (txt% "@as_if_powf_cr_0") [.w x, .w y] = some [.b b, .w v] ∧
      Math64.as_if_powf_cr 0 x y = opt b v :=
  ⟨_, _, Text64.as_if_powf_cr_0.computes E x y, Text64.as_if_powf_cr_0.eq x y⟩

theorem as_if_atan2f_cr_0_text (E : Free) (x y : BitVec 32) : ∃ b v,
    run E Text64.module (txt% "@as_if_atan2f_cr_0") [.w x, .w y] = some [.b b, .w v] ∧
      Math64.as_if_atan2f_cr 0 x y = opt b v :=
  ⟨_, _, Text64.as_if_atan2f_cr_0.computes E x y, Text64.as_if_atan2f_cr_0.eq x y⟩

theorem as_if_exp_cr_1_text (E : Free) (x : BitVec 64) : ∃ b v,
    run E Text64.module (txt% "@as_if_exp_cr_1") [.d x] = some [.b b, .d v] ∧
      Math64.as_if_exp_cr 1 x = opt b v :=
  ⟨_, _, Text64.as_if_exp_cr_1.computes E x, Text64.as_if_exp_cr_1.eq x⟩

theorem as_if_exp2_cr_1_text (E : Free) (x : BitVec 64) : ∃ b v,
    run E Text64.module (txt% "@as_if_exp2_cr_1") [.d x] = some [.b b, .d v] ∧
      Math64.as_if_exp2_cr 1 x = opt b v :=
  ⟨_, _, Text64.as_if_exp2_cr_1.computes E x, Text64.as_if_exp2_cr_1.eq x⟩

theorem as_if_exp10_cr_1_text (E : Free) (x : BitVec 64) : ∃ b v,
    run E Text64.module (txt% "@as_if_exp10_cr_1") [.d x] = some [.b b, .d v] ∧
      Math64.as_if_exp10_cr 1 x = opt b v :=
  ⟨_, _, Text64.as_if_exp10_cr_1.computes E x, Text64.as_if_exp10_cr_1.eq x⟩

theorem as_if_log_cr_1_text (E : Free) (x : BitVec 64) : ∃ b v,
    run E Text64.module (txt% "@as_if_log_cr_1") [.d x] = some [.b b, .d v] ∧
      Math64.as_if_log_cr 1 x = opt b v :=
  ⟨_, _, Text64.as_if_log_cr_1.computes E x, Text64.as_if_log_cr_1.eq x⟩

theorem as_if_log2_cr_1_text (E : Free) (x : BitVec 64) : ∃ b v,
    run E Text64.module (txt% "@as_if_log2_cr_1") [.d x] = some [.b b, .d v] ∧
      Math64.as_if_log2_cr 1 x = opt b v :=
  ⟨_, _, Text64.as_if_log2_cr_1.computes E x, Text64.as_if_log2_cr_1.eq x⟩

theorem as_if_log10_cr_1_text (E : Free) (x : BitVec 64) : ∃ b v,
    run E Text64.module (txt% "@as_if_log10_cr_1") [.d x] = some [.b b, .d v] ∧
      Math64.as_if_log10_cr 1 x = opt b v :=
  ⟨_, _, Text64.as_if_log10_cr_1.computes E x, Text64.as_if_log10_cr_1.eq x⟩

end AsIf.TPU.HLO
