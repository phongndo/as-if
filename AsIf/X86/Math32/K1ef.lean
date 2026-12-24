import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Parts
import AsIf.X86.Tables32
import AsIf.X86.Calls32
import AsIf.Machine.Math32.Bessel
import AsIf.Machine.Math32.BesselUp

/-!
The x86-64 code of `as_if_k1ef_cr` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_k1ef_cr

abbrev callees : Callees := [C.asif_df_add X86.Calls32.asif_df_add,
  C.asif_df_add_f X86.Calls32.asif_df_add_f, C.asif_df_mul X86.Calls32.asif_df_mul,
  C.asif_df_mul_f X86.Calls32.asif_df_mul_f, C.asif_df_div X86.Calls32.asif_df_div,
  C.asif_mc_scale_df_pow2 Math32.scaleCallX64,
  C.asif_exp_df_scaled_regs X86.Calls32.asif_exp_df_scaled_regs,
  C.asif_lgamma_log_df_pos Math32.logCallX64,
  C.asif_bessel_inv_sqrt_norm X86.Calls32.asif_bessel_inv_sqrt_norm]

set_option maxRecDepth 50000 in
lift_program F (X64.cfg32 callees) X86.Calls32.as_if_k1ef_cr 4000

-- What is left of the theorem behind the code.
set_option maxRecDepth 50000 in
word_left Goal {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.as_if_k1ef_cr X86.Calls32.as_if_k1ef_cr) := by
  refine X64.fn32_of F.prog_eq F.checks h ?_
  word_goal [x]

set_option maxRecDepth 50000 in
theorem part0 {x : W} (range : Span.Is x [(0, 0x200000), (0x7f800000, 0xffffffff)]) : Goal x := by
  delta Goal
  word_cases [as_if_k1ef_cr, asif_df_fast2sum, asif_ibessel_eval_df, asif_df_2prod,
    ASIF_BLOOM1_K1E, ASIF_BLOOM2_K1E, Bessel.even_left, Bessel.even_right, Bessel.even_left',
    Bessel.even_right', Bessel.add_not, Bessel.not_add, Bessel.neg_sub_clz, Bessel.zero_sub,
    Bessel.or_one, Bessel.xor_exponent, BesselUp.left, BesselUp.right, BesselUp.left',
    BesselUp.right']
  all_goals (cases x &&& 0x7fffffff#32 == 0#32 <;> word_cases [])

set_option maxRecDepth 50000 in
theorem part1 {x : W} (range : Span.Is x [(0x200001, 0x31ffffff)]) : Goal x := by
  delta Goal
  word_cases [as_if_k1ef_cr, asif_df_fast2sum, asif_ibessel_eval_df, asif_df_2prod,
    ASIF_BLOOM1_K1E, ASIF_BLOOM2_K1E, Bessel.even_left, Bessel.even_right, Bessel.even_left',
    Bessel.even_right', Bessel.add_not, Bessel.not_add, Bessel.neg_sub_clz, Bessel.zero_sub,
    Bessel.or_one, Bessel.xor_exponent, BesselUp.left, BesselUp.right, BesselUp.left',
    BesselUp.right']
  all_goals (cases x &&& 0x7fffffff#32 == 0#32 <;> word_cases [])

set_option maxRecDepth 50000 in
theorem part2 {x : W} (range : Span.Is x [(0x32000000, 0x3fffffff)]) : Goal x := by
  delta Goal
  word_cases [as_if_k1ef_cr, asif_df_fast2sum, asif_ibessel_eval_df, asif_df_2prod,
    ASIF_BLOOM1_K1E, ASIF_BLOOM2_K1E, Bessel.even_left, Bessel.even_right, Bessel.even_left',
    Bessel.even_right', Bessel.add_not, Bessel.not_add, Bessel.neg_sub_clz, Bessel.zero_sub,
    Bessel.or_one, Bessel.xor_exponent, BesselUp.left, BesselUp.right, BesselUp.left',
    BesselUp.right']
  all_goals (cases x &&& 0x7fffffff#32 == 0#32 <;> word_cases [])

set_option maxRecDepth 50000 in
theorem part3 {x : W} (range : Span.Is x [(0x40000000, 0x4c7fffff)]) : Goal x := by
  delta Goal
  word_cases [as_if_k1ef_cr, asif_df_fast2sum, asif_ibessel_eval_df, asif_df_2prod,
    ASIF_BLOOM1_K1E, ASIF_BLOOM2_K1E, Bessel.even_left, Bessel.even_right, Bessel.even_left',
    Bessel.even_right', Bessel.add_not, Bessel.not_add, Bessel.neg_sub_clz, Bessel.zero_sub,
    Bessel.or_one, Bessel.xor_exponent, BesselUp.left, BesselUp.right, BesselUp.left',
    BesselUp.right']
  all_goals (cases x &&& 0x7fffffff#32 == 0#32 <;> word_cases [])

set_option maxRecDepth 50000 in
theorem part4 {x : W} (range : Span.Is x [(0x4c800000, 0x7f7fffff)]) : Goal x := by
  delta Goal
  word_cases [as_if_k1ef_cr, asif_df_fast2sum, asif_ibessel_eval_df, asif_df_2prod,
    ASIF_BLOOM1_K1E, ASIF_BLOOM2_K1E, Bessel.even_left, Bessel.even_right, Bessel.even_left',
    Bessel.even_right', Bessel.add_not, Bessel.not_add, Bessel.neg_sub_clz, Bessel.zero_sub,
    Bessel.or_one, Bessel.xor_exponent, BesselUp.left, BesselUp.right, BesselUp.left',
    BesselUp.right']
  all_goals (cases x &&& 0x7fffffff#32 == 0#32 <;> word_cases [])

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.as_if_k1ef_cr X86.Calls32.as_if_k1ef_cr) :=
  Goal.all h fun x => Parts.two _ (.start x) part0 fun h =>
    Parts.two _ h part1 fun h =>
    Parts.two _ h part2 fun h =>
    Parts.two _ h part3 fun h =>
    Parts.last h rfl part4

end as_if_k1ef_cr

end AsIf.X86.Machine32
