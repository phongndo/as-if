import AsIf.GPU.PTX64.Start
import AsIf.Machine.Math64.Arc
import AsIf.Machine.Math64.Asin
import AsIf.Machine.Math64.Atan
import AsIf.Machine.Math64.Cbrt
import AsIf.Machine.Math64.Exact
import AsIf.Machine.Math64.Exp
import AsIf.Machine.Math64.Fmodf
import AsIf.Machine.Math64.Hyper
import AsIf.Machine.Math64.Hypot
import AsIf.Machine.Math64.Log
import AsIf.Machine.Math64.Log1p
import AsIf.Machine.Math64.Pow
import AsIf.Machine.Math64.Public
import AsIf.Machine.Math64.Rsqrt
import AsIf.Machine.Math64.Shared
import AsIf.Machine.Math64.Tan
import AsIf.Machine.Math64.Trig
import AsIf.Machine.Math64.TrigApart
import AsIf.Math64.Source.Acos
import AsIf.Math64.Source.Acosh
import AsIf.Math64.Source.Acospi
import AsIf.Math64.Source.Asin
import AsIf.Math64.Source.Asinh
import AsIf.Math64.Source.Asinpi
import AsIf.Math64.Source.Atan
import AsIf.Math64.Source.Atan2
import AsIf.Math64.Source.Atanh
import AsIf.Math64.Source.Atanpi
import AsIf.Math64.Source.Cbrt
import AsIf.Math64.Source.Cos
import AsIf.Math64.Source.Cosh
import AsIf.Math64.Source.Cospi
import AsIf.Math64.Source.Exp
import AsIf.Math64.Source.Exp10
import AsIf.Math64.Source.Exp2
import AsIf.Math64.Source.Expm1
import AsIf.Math64.Source.Fma
import AsIf.Math64.Source.Fmod
import AsIf.Math64.Source.Hypot
import AsIf.Math64.Source.Log
import AsIf.Math64.Source.Log10
import AsIf.Math64.Source.Log1p
import AsIf.Math64.Source.Log2
import AsIf.Math64.Source.Pow
import AsIf.Math64.Source.Rsqrt
import AsIf.Math64.Source.Sin
import AsIf.Math64.Source.Sinh
import AsIf.Math64.Source.Sinpi
import AsIf.Math64.Source.Tan
import AsIf.Math64.Source.Tanh
import AsIf.Math64.Source.Tanpi

/-!
The contracts of the PTX functions, `Specs.F`. They are the contracts of the CPU functions
(AsIf/X86/Math64, AsIf/AArch64/Math64), with the registers of Calls64.lean. A contract states what
the function gives and for which arguments; it says nothing about the text before `F` is proved.
-/

namespace AsIf.GPU.PTX64

open AsIf.Machine AsIf.Math64

ptx_spec asif_m64_nearest := Math64.nearest
ptx_spec asif_m64_dd_code := Math64.dd_code
ptx_spec asif_m64_dd_near := Math64.dd_near
ptx_spec asif_m64_normalize := Math64.normalize
ptx_spec asif_m64_atan_unit := Math64.atan_unit
ptx_spec asif_m64_atan_core := Math64.atan_core
ptx_spec asif_m64_atan_word := Math64.atan_word
ptx_spec asif_m64_atan_leg := Math64.atan_leg
ptx_spec asif_m64_atan_half_turns := Math64.atan_half_turns
ptx_spec asif_m64_atanpi_tiny := Math64.atanpi_tiny
ptx_spec asif_m64_sinpi_above := Math64.sinpi_above
ptx_spec asif_m64_trig_above := Math64.trig_above
ptx_spec asif_m64_atan2_above := Math64.atan2_above
ptx_spec asif_m64_acos_near := Math64.acos_near
ptx_spec as_if_acos_cr := Math64.unary as_if_acos_cr
ptx_spec asif_m64_hyper_above := Math64.hyper_above
ptx_spec asif_m64_ln := Math64.ln
ptx_spec asif_m64_log_dd := Math64.log_dd
ptx_spec asif_m64_arc_near := Math64.arc_near
ptx_spec asif_m64_acosh_core := Math64.acosh_core
ptx_spec as_if_acosh_cr := Math64.unary as_if_acosh_cr
ptx_spec asif_m64_acospi_near := Math64.acospi_near
ptx_spec as_if_acospi_cr := Math64.unary as_if_acospi_cr
ptx_spec asif_m64_asin_near := Math64.asin_near
ptx_spec as_if_asin_cr := Math64.unary as_if_asin_cr
ptx_spec asif_m64_asinh_core := Math64.asinh_core
ptx_spec as_if_asinh_cr := Math64.unary as_if_asinh_cr
ptx_spec asif_m64_asinpi_near := Math64.asinpi_near
ptx_spec as_if_asinpi_cr := Math64.unary as_if_asinpi_cr
ptx_spec asif_m64_atan2_fast := Math64.atan2_fast
ptx_spec asif_m64_atan2_slow := Math64.atan2_slow
ptx_spec as_if_atan2f_cr := Math64.atan2f_cr
ptx_spec asif_m64_atan2_near := Math64.atan2_near
ptx_spec asif_m64_atan2_tiny := Math64.atan2_tiny
ptx_spec asif_m64_atan2_angle := Math64.atan2_angle
ptx_spec as_if_atan2_cr := Math64.binary as_if_atan2_cr
ptx_spec as_if_atan_cr := Math64.unary as_if_atan_cr
ptx_spec asif_m64_atanh_core := Math64.atanh_core
ptx_spec as_if_atanh_cr := Math64.unary as_if_atanh_cr
ptx_spec asif_m64_atanpi_above := Math64.atanpi_above
ptx_spec asif_m64_atanpi_near := Math64.atanpi_near
ptx_spec as_if_atanpi_cr := Math64.unary as_if_atanpi_cr
ptx_spec asif_m64_cbrt_guess := Math64.cbrtGuess
ptx_spec asif_m64_cbrt_search := Math64.cbrtSearch
ptx_spec as_if_cbrt_cr := Math64.unary' as_if_cbrt_cr
ptx_spec asif_m64_sine_core := Math64.sine_core
ptx_spec asif_m64_sine_hard := Math64.sine_hard
ptx_spec asif_m64_sine_round := Math64.sine_round
ptx_spec asif_m64_quarter_turns := Math64.quarter_turns_apart
ptx_spec asif_m64_trig_near := Math64.trig_near
ptx_spec as_if_cos_cr := Math64.unary as_if_cos_cr
ptx_spec asif_m64_exp_core := Math64.exp_core
ptx_spec asif_m64_exp_parts := Math64.exp_parts
ptx_spec asif_m64_exp_dd := Math64.exp_dd
ptx_spec asif_m64_expm1_ratio := Math64.expm1_ratio
ptx_spec asif_m64_expm1_core := Math64.expm1_core
ptx_spec asif_m64_hyper_near := Math64.hyper_near
ptx_spec asif_m64_exp_far := Math64.exp_far
ptx_spec asif_m64_cosh_dd := Math64.cosh_dd
ptx_spec as_if_cosh_cr := Math64.unary as_if_cosh_cr
ptx_spec asif_m64_sinpi_near := Math64.sinpi_near
ptx_spec asif_m64_sinpi_tiny := Math64.sinpi_tiny
ptx_spec asif_m64_sinpi_guess := Math64.sinpi_guess
ptx_spec as_if_cospi_cr := Math64.unary as_if_cospi_cr
ptx_spec asif_m64_ln_side := Math64.ln_side
ptx_spec asif_m64_power_near := Math64.power_near
ptx_spec asif_m64_power_hard := Math64.power_hard
ptx_spec asif_m64_power_round := Math64.power_round
ptx_spec as_if_exp10_cr := Math64.unary as_if_exp10_cr
ptx_spec as_if_exp2_cr := Math64.unary as_if_exp2_cr
ptx_spec as_if_exp_cr := Math64.unary as_if_exp_cr
ptx_spec asif_m64_expm1_guess := Math64.expm1_guess
ptx_spec as_if_expm1_cr := Math64.unary as_if_expm1_cr
ptx_spec as_if_fmaf_cr := Math64.fmaf_cr
ptx_spec asif_m64_round_even := Math64.round_even
ptx_spec as_if_fma_cr := Math64.ternary' as_if_fma_cr
ptx_spec as_if_fmodf_cr := Math64.fmodf_cr
ptx_spec as_if_fmod_cr := Math64.binary' as_if_fmod_cr
ptx_spec as_if_hypotf_cr := Math64.hypotf_cr
ptx_spec asif_m64_hypot_guess := Math64.hypot_guess
ptx_spec asif_m64_hypot_search := Math64.hypot_search
ptx_spec as_if_hypot_cr := Math64.binary' as_if_hypot_cr
ptx_spec asif_m64_log_special := Math64.log_special
ptx_spec asif_m64_log_exact := Math64.log_exact
ptx_spec as_if_log10_cr := Math64.unary as_if_log10_cr
ptx_spec asif_m64_log1p_dd := Math64.log1p_dd
ptx_spec asif_m64_log1p_guess := Math64.log1p_guess
ptx_spec asif_m64_log1p_near := Math64.log1p_near
ptx_spec as_if_log1p_cr := Math64.unary as_if_log1p_cr
ptx_spec as_if_log2_cr := Math64.unary as_if_log2_cr
ptx_spec as_if_log_cr := Math64.unary as_if_log_cr
ptx_spec asif_m64_powf_tie := Math64.powf_tie
ptx_spec asif_m64_powf_near := Math64.powf_near
ptx_spec asif_m64_parity32 := Math64.parity32
ptx_spec as_if_powf_cr := Math64.powf
ptx_spec asif_m64_pow_ln := Math64.pow_ln
ptx_spec asif_m64_pow_exp := Math64.pow_exp
ptx_spec asif_m64_pow_tie := Math64.pow_tie
ptx_spec asif_m64_pow_near := Math64.pow_near
ptx_spec asif_m64_parity64 := Math64.parity64
ptx_spec as_if_pow_cr := Math64.binary as_if_pow_cr
ptx_spec asif_m64_rsqrt_guess := Math64.rsqrt_guess
ptx_spec asif_m64_rsqrt_search := Math64.rsqrt_search
ptx_spec as_if_rsqrt_cr := Math64.unary' as_if_rsqrt_cr
ptx_spec as_if_sin_cr := Math64.unary as_if_sin_cr
ptx_spec asif_m64_sinh_dd := Math64.sinh_dd
ptx_spec as_if_sinh_cr := Math64.unary as_if_sinh_cr
ptx_spec as_if_sinpi_cr := Math64.unary as_if_sinpi_cr
ptx_spec asif_m64_tan_above := Math64.tan_above
ptx_spec asif_m64_tanpi_above := Math64.tanpi_above
ptx_spec asif_m64_tan_guess := Math64.tan_guess
ptx_spec asif_m64_tan_near := Math64.tan_near
ptx_spec as_if_tan_cr := Math64.unary as_if_tan_cr
ptx_spec asif_m64_tanh_dd := Math64.tanh_dd
ptx_spec as_if_tanh_cr := Math64.unary as_if_tanh_cr
ptx_spec asif_m64_tanpi_near := Math64.tanpi_near
ptx_spec asif_m64_tanpi_guess := Math64.tanpi_guess
ptx_spec as_if_tanpi_cr := Math64.unary as_if_tanpi_cr

end AsIf.GPU.PTX64
