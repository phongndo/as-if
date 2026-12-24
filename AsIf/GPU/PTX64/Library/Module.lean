import AsIf.GPU.PTX64.Library.Tables
import AsIf.GPU.PTX64.Library.Parts01
import AsIf.GPU.PTX64.Library.Parts02
import AsIf.GPU.PTX64.Library.Parts03
import AsIf.GPU.PTX64.Library.Parts04
import AsIf.GPU.PTX64.Library.Parts05
import AsIf.GPU.PTX64.Library.Parts06
import AsIf.GPU.PTX64.Library.Parts07

/-!
The PTX modules kernels/ptx/math64/library.ptx and memory.ptx: all functions and tables, in the
order of the text. Written by `python3 -B tools/ptx64_text.py lean`, and compared with the modules
by `check`. `HasMath64 W` says that a module on a GPU has them. `NAME.mem` is for proofs.
-/

namespace AsIf.GPU.PTX64.Lib

def library : List Func := [
  asif_m64_more,
  asif_m64_limbs,
  asif_m64_free,
  asif_m64_nearest,
  asif_m64_dd_code,
  asif_m64_dd_near,
  asif_m64_normalize,
  asif_m64_atan_unit,
  asif_m64_atan_core,
  asif_m64_atan_word,
  asif_m64_atan_leg,
  asif_m64_atan_half_turns,
  asif_m64_atanpi_tiny,
  asif_m64_copy,
  asif_m64_mul_limb,
  asif_m64_div_limb,
  asif_m64_add,
  asif_m64_sub,
  asif_m64_shr,
  asif_m64_mul,
  asif_m64_part,
  asif_m64_whole,
  asif_m64_order,
  asif_m64_arctan,
  asif_m64_pi,
  asif_m64_tail,
  asif_m64_cos_rest,
  asif_m64_sin_rest,
  asif_m64_angle_side,
  asif_m64_sinpi_side,
  asif_m64_quarter,
  asif_m64_trig_side,
  asif_m64_atan2_side,
  asif_m64_sinpi_above,
  asif_m64_trig_above,
  asif_m64_atan2_above,
  asif_m64_acos_near,
  as_if_acos_cr,
  asif_m64_ln_two_sum,
  asif_m64_ln_two,
  asif_m64_ln_split,
  asif_m64_exp_limbs,
  asif_m64_hyper_side,
  asif_m64_hyper_above,
  asif_m64_ln,
  asif_m64_log_dd,
  asif_m64_arc_near,
  asif_m64_acosh_core,
  as_if_acosh_cr,
  asif_m64_acospi_near,
  as_if_acospi_cr,
  asif_m64_asin_near,
  as_if_asin_cr,
  asif_m64_asinh_core,
  as_if_asinh_cr,
  asif_m64_asinpi_near,
  as_if_asinpi_cr,
  asif_m64_atan2_fast,
  asif_m64_atan2_slow,
  as_if_atan2f_cr,
  asif_m64_atan2_near,
  asif_m64_atan2_tiny,
  asif_m64_atan2_angle,
  as_if_atan2_cr,
  as_if_atan_cr,
  asif_m64_atanh_core,
  as_if_atanh_cr,
  asif_m64_atanpi_side,
  asif_m64_atanpi_above,
  asif_m64_atanpi_near,
  as_if_atanpi_cr,
  asif_m64_cbrt_guess,
  asif_m64_cbrt_search,
  as_if_cbrt_cr,
  asif_m64_sine_core,
  asif_m64_sine_hard,
  asif_m64_sine_round,
  asif_m64_quarter_turns,
  asif_m64_trig_near,
  as_if_cos_cr,
  asif_m64_exp_core,
  asif_m64_exp_parts,
  asif_m64_exp_dd,
  asif_m64_expm1_ratio,
  asif_m64_expm1_core,
  asif_m64_hyper_near,
  asif_m64_exp_far,
  asif_m64_cosh_dd,
  as_if_cosh_cr,
  asif_m64_sinpi_near,
  asif_m64_sinpi_tiny,
  asif_m64_sinpi_guess,
  as_if_cospi_cr,
  asif_m64_two_atanh,
  asif_m64_ln_ratio,
  asif_m64_ln_mantissa,
  asif_m64_ln_term,
  asif_m64_ln_try,
  asif_m64_ln_side,
  asif_m64_power_near,
  asif_m64_power_hard,
  asif_m64_power_round,
  as_if_exp10_cr,
  as_if_exp2_cr,
  as_if_exp_cr,
  asif_m64_expm1_guess,
  as_if_expm1_cr,
  as_if_fmaf_cr,
  asif_m64_round_even,
  as_if_fma_cr,
  as_if_fmodf_cr,
  as_if_fmod_cr,
  as_if_hypotf_cr,
  asif_m64_hypot_guess,
  asif_m64_hypot_search,
  as_if_hypot_cr,
  asif_m64_log_special,
  asif_m64_log_exact,
  as_if_log10_cr,
  asif_m64_log1p_dd,
  asif_m64_log1p_guess,
  asif_m64_log1p_near,
  as_if_log1p_cr,
  as_if_log2_cr,
  as_if_log_cr,
  asif_m64_powf_tie,
  asif_m64_powf_near,
  asif_m64_parity32,
  as_if_powf_cr,
  asif_m64_pow_ln,
  asif_m64_pow_exp,
  asif_m64_pow_tie,
  asif_m64_pow_near,
  asif_m64_parity64,
  as_if_pow_cr,
  asif_m64_rsqrt_guess,
  asif_m64_rsqrt_search,
  as_if_rsqrt_cr,
  as_if_sin_cr,
  asif_m64_sinh_dd,
  as_if_sinh_cr,
  as_if_sinpi_cr,
  asif_m64_ratio_side,
  asif_m64_tan_side,
  asif_m64_tanpi_side,
  asif_m64_tan_above,
  asif_m64_tanpi_above,
  asif_m64_tan_guess,
  asif_m64_tan_near,
  as_if_tan_cr,
  asif_m64_tanh_dd,
  as_if_tanh_cr,
  asif_m64_tanpi_near,
  asif_m64_tanpi_guess,
  as_if_tanpi_cr,
  asif_ptx_calloc,
  asif_ptx_free,
  asif_ptx_abort]

def tables : List Table := [
  ASIF_M64_ATAN_TURN,
  ASIF_M64_ATAN,
  ASIF_M64_LN2,
  ASIF_M64_LN_CELLS,
  ASIF_M64_ATAN2_BASE,
  ASIF_M64_CBRT_SCALE,
  ASIF_M64_SINE,
  ASIF_M64_TWO_OVER_PI,
  ASIF_M64_EXP2,
  ASIF_M64_LN]

/-- The names are different, so a name means one function. -/
theorem library_names : (library.map (·.name)).Nodup := by decide +kernel

end AsIf.GPU.PTX64.Lib

namespace AsIf.GPU.PTX64

/-- The module has all functions and tables of the library. It can have others too. -/
structure HasMath64 (W : World) : Prop where
  find : ∀ f ∈ Lib.library, W.find f.name = some f
  tables : ∀ t ∈ Lib.tables, t ∈ W.tables

theorem find_of_mem {f : Func} : ∀ {l : List Func}, (l.map (·.name)).Nodup → f ∈ l →
    l.find? (fun g => Nat.beq g.name f.name) = some f
  | g :: l, d, h => by
    rw [List.map_cons, List.nodup_cons] at d
    rw [List.find?_cons]
    rcases List.mem_cons.1 h with rfl | h
    · rw [Nat.beq_refl]
    · have n : Nat.beq g.name f.name = false := Bool.eq_false_iff.2 fun e =>
        d.1 (Nat.eq_of_beq_eq_true e ▸ List.mem_map_of_mem (f := (·.name)) h)
      rw [n]
      exact find_of_mem d.2 h

/-- The library alone is such a module. -/
theorem HasMath64.alone {W : World} (l : W.lib = Lib.library) (t : W.tables = Lib.tables) :
    HasMath64 W where
  find := fun f h => by rw [World.find, l]; exact find_of_mem Lib.library_names h
  tables := fun _ h => t ▸ h

end AsIf.GPU.PTX64

namespace AsIf.GPU.PTX64.Lib

theorem asif_m64_more.mem : asif_m64_more ∈ library :=
  List.mem_of_getElem? (i := 0) rfl
theorem asif_m64_limbs.mem : asif_m64_limbs ∈ library :=
  List.mem_of_getElem? (i := 1) rfl
theorem asif_m64_free.mem : asif_m64_free ∈ library :=
  List.mem_of_getElem? (i := 2) rfl
theorem asif_m64_nearest.mem : asif_m64_nearest ∈ library :=
  List.mem_of_getElem? (i := 3) rfl
theorem asif_m64_dd_code.mem : asif_m64_dd_code ∈ library :=
  List.mem_of_getElem? (i := 4) rfl
theorem asif_m64_dd_near.mem : asif_m64_dd_near ∈ library :=
  List.mem_of_getElem? (i := 5) rfl
theorem asif_m64_normalize.mem : asif_m64_normalize ∈ library :=
  List.mem_of_getElem? (i := 6) rfl
theorem asif_m64_atan_unit.mem : asif_m64_atan_unit ∈ library :=
  List.mem_of_getElem? (i := 7) rfl
theorem asif_m64_atan_core.mem : asif_m64_atan_core ∈ library :=
  List.mem_of_getElem? (i := 8) rfl
theorem asif_m64_atan_word.mem : asif_m64_atan_word ∈ library :=
  List.mem_of_getElem? (i := 9) rfl
theorem asif_m64_atan_leg.mem : asif_m64_atan_leg ∈ library :=
  List.mem_of_getElem? (i := 10) rfl
theorem asif_m64_atan_half_turns.mem : asif_m64_atan_half_turns ∈ library :=
  List.mem_of_getElem? (i := 11) rfl
theorem asif_m64_atanpi_tiny.mem : asif_m64_atanpi_tiny ∈ library :=
  List.mem_of_getElem? (i := 12) rfl
theorem asif_m64_copy.mem : asif_m64_copy ∈ library :=
  List.mem_of_getElem? (i := 13) rfl
theorem asif_m64_mul_limb.mem : asif_m64_mul_limb ∈ library :=
  List.mem_of_getElem? (i := 14) rfl
theorem asif_m64_div_limb.mem : asif_m64_div_limb ∈ library :=
  List.mem_of_getElem? (i := 15) rfl
theorem asif_m64_add.mem : asif_m64_add ∈ library :=
  List.mem_of_getElem? (i := 16) rfl
theorem asif_m64_sub.mem : asif_m64_sub ∈ library :=
  List.mem_of_getElem? (i := 17) rfl
theorem asif_m64_shr.mem : asif_m64_shr ∈ library :=
  List.mem_of_getElem? (i := 18) rfl
theorem asif_m64_mul.mem : asif_m64_mul ∈ library :=
  List.mem_of_getElem? (i := 19) rfl
theorem asif_m64_part.mem : asif_m64_part ∈ library :=
  List.mem_of_getElem? (i := 20) rfl
theorem asif_m64_whole.mem : asif_m64_whole ∈ library :=
  List.mem_of_getElem? (i := 21) rfl
theorem asif_m64_order.mem : asif_m64_order ∈ library :=
  List.mem_of_getElem? (i := 22) rfl
theorem asif_m64_arctan.mem : asif_m64_arctan ∈ library :=
  List.mem_of_getElem? (i := 23) rfl
theorem asif_m64_pi.mem : asif_m64_pi ∈ library :=
  List.mem_of_getElem? (i := 24) rfl
theorem asif_m64_tail.mem : asif_m64_tail ∈ library :=
  List.mem_of_getElem? (i := 25) rfl
theorem asif_m64_cos_rest.mem : asif_m64_cos_rest ∈ library :=
  List.mem_of_getElem? (i := 26) rfl
theorem asif_m64_sin_rest.mem : asif_m64_sin_rest ∈ library :=
  List.mem_of_getElem? (i := 27) rfl
theorem asif_m64_angle_side.mem : asif_m64_angle_side ∈ library :=
  List.mem_of_getElem? (i := 28) rfl
theorem asif_m64_sinpi_side.mem : asif_m64_sinpi_side ∈ library :=
  List.mem_of_getElem? (i := 29) rfl
theorem asif_m64_quarter.mem : asif_m64_quarter ∈ library :=
  List.mem_of_getElem? (i := 30) rfl
theorem asif_m64_trig_side.mem : asif_m64_trig_side ∈ library :=
  List.mem_of_getElem? (i := 31) rfl
theorem asif_m64_atan2_side.mem : asif_m64_atan2_side ∈ library :=
  List.mem_of_getElem? (i := 32) rfl
theorem asif_m64_sinpi_above.mem : asif_m64_sinpi_above ∈ library :=
  List.mem_of_getElem? (i := 33) rfl
theorem asif_m64_trig_above.mem : asif_m64_trig_above ∈ library :=
  List.mem_of_getElem? (i := 34) rfl
theorem asif_m64_atan2_above.mem : asif_m64_atan2_above ∈ library :=
  List.mem_of_getElem? (i := 35) rfl
theorem asif_m64_acos_near.mem : asif_m64_acos_near ∈ library :=
  List.mem_of_getElem? (i := 36) rfl
theorem as_if_acos_cr.mem : as_if_acos_cr ∈ library :=
  List.mem_of_getElem? (i := 37) rfl
theorem asif_m64_ln_two_sum.mem : asif_m64_ln_two_sum ∈ library :=
  List.mem_of_getElem? (i := 38) rfl
theorem asif_m64_ln_two.mem : asif_m64_ln_two ∈ library :=
  List.mem_of_getElem? (i := 39) rfl
theorem asif_m64_ln_split.mem : asif_m64_ln_split ∈ library :=
  List.mem_of_getElem? (i := 40) rfl
theorem asif_m64_exp_limbs.mem : asif_m64_exp_limbs ∈ library :=
  List.mem_of_getElem? (i := 41) rfl
theorem asif_m64_hyper_side.mem : asif_m64_hyper_side ∈ library :=
  List.mem_of_getElem? (i := 42) rfl
theorem asif_m64_hyper_above.mem : asif_m64_hyper_above ∈ library :=
  List.mem_of_getElem? (i := 43) rfl
theorem asif_m64_ln.mem : asif_m64_ln ∈ library :=
  List.mem_of_getElem? (i := 44) rfl
theorem asif_m64_log_dd.mem : asif_m64_log_dd ∈ library :=
  List.mem_of_getElem? (i := 45) rfl
theorem asif_m64_arc_near.mem : asif_m64_arc_near ∈ library :=
  List.mem_of_getElem? (i := 46) rfl
theorem asif_m64_acosh_core.mem : asif_m64_acosh_core ∈ library :=
  List.mem_of_getElem? (i := 47) rfl
theorem as_if_acosh_cr.mem : as_if_acosh_cr ∈ library :=
  List.mem_of_getElem? (i := 48) rfl
theorem asif_m64_acospi_near.mem : asif_m64_acospi_near ∈ library :=
  List.mem_of_getElem? (i := 49) rfl
theorem as_if_acospi_cr.mem : as_if_acospi_cr ∈ library :=
  List.mem_of_getElem? (i := 50) rfl
theorem asif_m64_asin_near.mem : asif_m64_asin_near ∈ library :=
  List.mem_of_getElem? (i := 51) rfl
theorem as_if_asin_cr.mem : as_if_asin_cr ∈ library :=
  List.mem_of_getElem? (i := 52) rfl
theorem asif_m64_asinh_core.mem : asif_m64_asinh_core ∈ library :=
  List.mem_of_getElem? (i := 53) rfl
theorem as_if_asinh_cr.mem : as_if_asinh_cr ∈ library :=
  List.mem_of_getElem? (i := 54) rfl
theorem asif_m64_asinpi_near.mem : asif_m64_asinpi_near ∈ library :=
  List.mem_of_getElem? (i := 55) rfl
theorem as_if_asinpi_cr.mem : as_if_asinpi_cr ∈ library :=
  List.mem_of_getElem? (i := 56) rfl
theorem asif_m64_atan2_fast.mem : asif_m64_atan2_fast ∈ library :=
  List.mem_of_getElem? (i := 57) rfl
theorem asif_m64_atan2_slow.mem : asif_m64_atan2_slow ∈ library :=
  List.mem_of_getElem? (i := 58) rfl
theorem as_if_atan2f_cr.mem : as_if_atan2f_cr ∈ library :=
  List.mem_of_getElem? (i := 59) rfl
theorem asif_m64_atan2_near.mem : asif_m64_atan2_near ∈ library :=
  List.mem_of_getElem? (i := 60) rfl
theorem asif_m64_atan2_tiny.mem : asif_m64_atan2_tiny ∈ library :=
  List.mem_of_getElem? (i := 61) rfl
theorem asif_m64_atan2_angle.mem : asif_m64_atan2_angle ∈ library :=
  List.mem_of_getElem? (i := 62) rfl
theorem as_if_atan2_cr.mem : as_if_atan2_cr ∈ library :=
  List.mem_of_getElem? (i := 63) rfl
theorem as_if_atan_cr.mem : as_if_atan_cr ∈ library :=
  List.mem_of_getElem? (i := 64) rfl
theorem asif_m64_atanh_core.mem : asif_m64_atanh_core ∈ library :=
  List.mem_of_getElem? (i := 65) rfl
theorem as_if_atanh_cr.mem : as_if_atanh_cr ∈ library :=
  List.mem_of_getElem? (i := 66) rfl
theorem asif_m64_atanpi_side.mem : asif_m64_atanpi_side ∈ library :=
  List.mem_of_getElem? (i := 67) rfl
theorem asif_m64_atanpi_above.mem : asif_m64_atanpi_above ∈ library :=
  List.mem_of_getElem? (i := 68) rfl
theorem asif_m64_atanpi_near.mem : asif_m64_atanpi_near ∈ library :=
  List.mem_of_getElem? (i := 69) rfl
theorem as_if_atanpi_cr.mem : as_if_atanpi_cr ∈ library :=
  List.mem_of_getElem? (i := 70) rfl
theorem asif_m64_cbrt_guess.mem : asif_m64_cbrt_guess ∈ library :=
  List.mem_of_getElem? (i := 71) rfl
theorem asif_m64_cbrt_search.mem : asif_m64_cbrt_search ∈ library :=
  List.mem_of_getElem? (i := 72) rfl
theorem as_if_cbrt_cr.mem : as_if_cbrt_cr ∈ library :=
  List.mem_of_getElem? (i := 73) rfl
theorem asif_m64_sine_core.mem : asif_m64_sine_core ∈ library :=
  List.mem_of_getElem? (i := 74) rfl
theorem asif_m64_sine_hard.mem : asif_m64_sine_hard ∈ library :=
  List.mem_of_getElem? (i := 75) rfl
theorem asif_m64_sine_round.mem : asif_m64_sine_round ∈ library :=
  List.mem_of_getElem? (i := 76) rfl
theorem asif_m64_quarter_turns.mem : asif_m64_quarter_turns ∈ library :=
  List.mem_of_getElem? (i := 77) rfl
theorem asif_m64_trig_near.mem : asif_m64_trig_near ∈ library :=
  List.mem_of_getElem? (i := 78) rfl
theorem as_if_cos_cr.mem : as_if_cos_cr ∈ library :=
  List.mem_of_getElem? (i := 79) rfl
theorem asif_m64_exp_core.mem : asif_m64_exp_core ∈ library :=
  List.mem_of_getElem? (i := 80) rfl
theorem asif_m64_exp_parts.mem : asif_m64_exp_parts ∈ library :=
  List.mem_of_getElem? (i := 81) rfl
theorem asif_m64_exp_dd.mem : asif_m64_exp_dd ∈ library :=
  List.mem_of_getElem? (i := 82) rfl
theorem asif_m64_expm1_ratio.mem : asif_m64_expm1_ratio ∈ library :=
  List.mem_of_getElem? (i := 83) rfl
theorem asif_m64_expm1_core.mem : asif_m64_expm1_core ∈ library :=
  List.mem_of_getElem? (i := 84) rfl
theorem asif_m64_hyper_near.mem : asif_m64_hyper_near ∈ library :=
  List.mem_of_getElem? (i := 85) rfl
theorem asif_m64_exp_far.mem : asif_m64_exp_far ∈ library :=
  List.mem_of_getElem? (i := 86) rfl
theorem asif_m64_cosh_dd.mem : asif_m64_cosh_dd ∈ library :=
  List.mem_of_getElem? (i := 87) rfl
theorem as_if_cosh_cr.mem : as_if_cosh_cr ∈ library :=
  List.mem_of_getElem? (i := 88) rfl
theorem asif_m64_sinpi_near.mem : asif_m64_sinpi_near ∈ library :=
  List.mem_of_getElem? (i := 89) rfl
theorem asif_m64_sinpi_tiny.mem : asif_m64_sinpi_tiny ∈ library :=
  List.mem_of_getElem? (i := 90) rfl
theorem asif_m64_sinpi_guess.mem : asif_m64_sinpi_guess ∈ library :=
  List.mem_of_getElem? (i := 91) rfl
theorem as_if_cospi_cr.mem : as_if_cospi_cr ∈ library :=
  List.mem_of_getElem? (i := 92) rfl
theorem asif_m64_two_atanh.mem : asif_m64_two_atanh ∈ library :=
  List.mem_of_getElem? (i := 93) rfl
theorem asif_m64_ln_ratio.mem : asif_m64_ln_ratio ∈ library :=
  List.mem_of_getElem? (i := 94) rfl
theorem asif_m64_ln_mantissa.mem : asif_m64_ln_mantissa ∈ library :=
  List.mem_of_getElem? (i := 95) rfl
theorem asif_m64_ln_term.mem : asif_m64_ln_term ∈ library :=
  List.mem_of_getElem? (i := 96) rfl
theorem asif_m64_ln_try.mem : asif_m64_ln_try ∈ library :=
  List.mem_of_getElem? (i := 97) rfl
theorem asif_m64_ln_side.mem : asif_m64_ln_side ∈ library :=
  List.mem_of_getElem? (i := 98) rfl
theorem asif_m64_power_near.mem : asif_m64_power_near ∈ library :=
  List.mem_of_getElem? (i := 99) rfl
theorem asif_m64_power_hard.mem : asif_m64_power_hard ∈ library :=
  List.mem_of_getElem? (i := 100) rfl
theorem asif_m64_power_round.mem : asif_m64_power_round ∈ library :=
  List.mem_of_getElem? (i := 101) rfl
theorem as_if_exp10_cr.mem : as_if_exp10_cr ∈ library :=
  List.mem_of_getElem? (i := 102) rfl
theorem as_if_exp2_cr.mem : as_if_exp2_cr ∈ library :=
  List.mem_of_getElem? (i := 103) rfl
theorem as_if_exp_cr.mem : as_if_exp_cr ∈ library :=
  List.mem_of_getElem? (i := 104) rfl
theorem asif_m64_expm1_guess.mem : asif_m64_expm1_guess ∈ library :=
  List.mem_of_getElem? (i := 105) rfl
theorem as_if_expm1_cr.mem : as_if_expm1_cr ∈ library :=
  List.mem_of_getElem? (i := 106) rfl
theorem as_if_fmaf_cr.mem : as_if_fmaf_cr ∈ library :=
  List.mem_of_getElem? (i := 107) rfl
theorem asif_m64_round_even.mem : asif_m64_round_even ∈ library :=
  List.mem_of_getElem? (i := 108) rfl
theorem as_if_fma_cr.mem : as_if_fma_cr ∈ library :=
  List.mem_of_getElem? (i := 109) rfl
theorem as_if_fmodf_cr.mem : as_if_fmodf_cr ∈ library :=
  List.mem_of_getElem? (i := 110) rfl
theorem as_if_fmod_cr.mem : as_if_fmod_cr ∈ library :=
  List.mem_of_getElem? (i := 111) rfl
theorem as_if_hypotf_cr.mem : as_if_hypotf_cr ∈ library :=
  List.mem_of_getElem? (i := 112) rfl
theorem asif_m64_hypot_guess.mem : asif_m64_hypot_guess ∈ library :=
  List.mem_of_getElem? (i := 113) rfl
theorem asif_m64_hypot_search.mem : asif_m64_hypot_search ∈ library :=
  List.mem_of_getElem? (i := 114) rfl
theorem as_if_hypot_cr.mem : as_if_hypot_cr ∈ library :=
  List.mem_of_getElem? (i := 115) rfl
theorem asif_m64_log_special.mem : asif_m64_log_special ∈ library :=
  List.mem_of_getElem? (i := 116) rfl
theorem asif_m64_log_exact.mem : asif_m64_log_exact ∈ library :=
  List.mem_of_getElem? (i := 117) rfl
theorem as_if_log10_cr.mem : as_if_log10_cr ∈ library :=
  List.mem_of_getElem? (i := 118) rfl
theorem asif_m64_log1p_dd.mem : asif_m64_log1p_dd ∈ library :=
  List.mem_of_getElem? (i := 119) rfl
theorem asif_m64_log1p_guess.mem : asif_m64_log1p_guess ∈ library :=
  List.mem_of_getElem? (i := 120) rfl
theorem asif_m64_log1p_near.mem : asif_m64_log1p_near ∈ library :=
  List.mem_of_getElem? (i := 121) rfl
theorem as_if_log1p_cr.mem : as_if_log1p_cr ∈ library :=
  List.mem_of_getElem? (i := 122) rfl
theorem as_if_log2_cr.mem : as_if_log2_cr ∈ library :=
  List.mem_of_getElem? (i := 123) rfl
theorem as_if_log_cr.mem : as_if_log_cr ∈ library :=
  List.mem_of_getElem? (i := 124) rfl
theorem asif_m64_powf_tie.mem : asif_m64_powf_tie ∈ library :=
  List.mem_of_getElem? (i := 125) rfl
theorem asif_m64_powf_near.mem : asif_m64_powf_near ∈ library :=
  List.mem_of_getElem? (i := 126) rfl
theorem asif_m64_parity32.mem : asif_m64_parity32 ∈ library :=
  List.mem_of_getElem? (i := 127) rfl
theorem as_if_powf_cr.mem : as_if_powf_cr ∈ library :=
  List.mem_of_getElem? (i := 128) rfl
theorem asif_m64_pow_ln.mem : asif_m64_pow_ln ∈ library :=
  List.mem_of_getElem? (i := 129) rfl
theorem asif_m64_pow_exp.mem : asif_m64_pow_exp ∈ library :=
  List.mem_of_getElem? (i := 130) rfl
theorem asif_m64_pow_tie.mem : asif_m64_pow_tie ∈ library :=
  List.mem_of_getElem? (i := 131) rfl
theorem asif_m64_pow_near.mem : asif_m64_pow_near ∈ library :=
  List.mem_of_getElem? (i := 132) rfl
theorem asif_m64_parity64.mem : asif_m64_parity64 ∈ library :=
  List.mem_of_getElem? (i := 133) rfl
theorem as_if_pow_cr.mem : as_if_pow_cr ∈ library :=
  List.mem_of_getElem? (i := 134) rfl
theorem asif_m64_rsqrt_guess.mem : asif_m64_rsqrt_guess ∈ library :=
  List.mem_of_getElem? (i := 135) rfl
theorem asif_m64_rsqrt_search.mem : asif_m64_rsqrt_search ∈ library :=
  List.mem_of_getElem? (i := 136) rfl
theorem as_if_rsqrt_cr.mem : as_if_rsqrt_cr ∈ library :=
  List.mem_of_getElem? (i := 137) rfl
theorem as_if_sin_cr.mem : as_if_sin_cr ∈ library :=
  List.mem_of_getElem? (i := 138) rfl
theorem asif_m64_sinh_dd.mem : asif_m64_sinh_dd ∈ library :=
  List.mem_of_getElem? (i := 139) rfl
theorem as_if_sinh_cr.mem : as_if_sinh_cr ∈ library :=
  List.mem_of_getElem? (i := 140) rfl
theorem as_if_sinpi_cr.mem : as_if_sinpi_cr ∈ library :=
  List.mem_of_getElem? (i := 141) rfl
theorem asif_m64_ratio_side.mem : asif_m64_ratio_side ∈ library :=
  List.mem_of_getElem? (i := 142) rfl
theorem asif_m64_tan_side.mem : asif_m64_tan_side ∈ library :=
  List.mem_of_getElem? (i := 143) rfl
theorem asif_m64_tanpi_side.mem : asif_m64_tanpi_side ∈ library :=
  List.mem_of_getElem? (i := 144) rfl
theorem asif_m64_tan_above.mem : asif_m64_tan_above ∈ library :=
  List.mem_of_getElem? (i := 145) rfl
theorem asif_m64_tanpi_above.mem : asif_m64_tanpi_above ∈ library :=
  List.mem_of_getElem? (i := 146) rfl
theorem asif_m64_tan_guess.mem : asif_m64_tan_guess ∈ library :=
  List.mem_of_getElem? (i := 147) rfl
theorem asif_m64_tan_near.mem : asif_m64_tan_near ∈ library :=
  List.mem_of_getElem? (i := 148) rfl
theorem as_if_tan_cr.mem : as_if_tan_cr ∈ library :=
  List.mem_of_getElem? (i := 149) rfl
theorem asif_m64_tanh_dd.mem : asif_m64_tanh_dd ∈ library :=
  List.mem_of_getElem? (i := 150) rfl
theorem as_if_tanh_cr.mem : as_if_tanh_cr ∈ library :=
  List.mem_of_getElem? (i := 151) rfl
theorem asif_m64_tanpi_near.mem : asif_m64_tanpi_near ∈ library :=
  List.mem_of_getElem? (i := 152) rfl
theorem asif_m64_tanpi_guess.mem : asif_m64_tanpi_guess ∈ library :=
  List.mem_of_getElem? (i := 153) rfl
theorem as_if_tanpi_cr.mem : as_if_tanpi_cr ∈ library :=
  List.mem_of_getElem? (i := 154) rfl
theorem asif_ptx_calloc.mem : asif_ptx_calloc ∈ library :=
  List.mem_of_getElem? (i := 155) rfl
theorem asif_ptx_free.mem : asif_ptx_free ∈ library :=
  List.mem_of_getElem? (i := 156) rfl
theorem asif_ptx_abort.mem : asif_ptx_abort ∈ library :=
  List.mem_of_getElem? (i := 157) rfl
theorem ASIF_M64_ATAN_TURN.mem : ASIF_M64_ATAN_TURN ∈ tables :=
  List.mem_of_getElem? (i := 0) rfl
theorem ASIF_M64_ATAN.mem : ASIF_M64_ATAN ∈ tables :=
  List.mem_of_getElem? (i := 1) rfl
theorem ASIF_M64_LN2.mem : ASIF_M64_LN2 ∈ tables :=
  List.mem_of_getElem? (i := 2) rfl
theorem ASIF_M64_LN_CELLS.mem : ASIF_M64_LN_CELLS ∈ tables :=
  List.mem_of_getElem? (i := 3) rfl
theorem ASIF_M64_ATAN2_BASE.mem : ASIF_M64_ATAN2_BASE ∈ tables :=
  List.mem_of_getElem? (i := 4) rfl
theorem ASIF_M64_CBRT_SCALE.mem : ASIF_M64_CBRT_SCALE ∈ tables :=
  List.mem_of_getElem? (i := 5) rfl
theorem ASIF_M64_SINE.mem : ASIF_M64_SINE ∈ tables :=
  List.mem_of_getElem? (i := 6) rfl
theorem ASIF_M64_TWO_OVER_PI.mem : ASIF_M64_TWO_OVER_PI ∈ tables :=
  List.mem_of_getElem? (i := 7) rfl
theorem ASIF_M64_EXP2.mem : ASIF_M64_EXP2 ∈ tables :=
  List.mem_of_getElem? (i := 8) rfl
theorem ASIF_M64_LN.mem : ASIF_M64_LN ∈ tables :=
  List.mem_of_getElem? (i := 9) rfl

end AsIf.GPU.PTX64.Lib
