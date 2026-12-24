import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Parts
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32
import AsIf.Machine.Math32.BesselUp
import AsIf.Machine.Math32.Lets

/-!
The AArch64 code of `as_if_i0ef_cr` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_i0ef_cr

abbrev callees : Callees := [C.asif_df_add_f AArch64.Calls32.asif_df_add_f,
  C.asif_df_mul AArch64.Calls32.asif_df_mul, C.asif_df_mul_f AArch64.Calls32.asif_df_mul_f,
  C.asif_df_div AArch64.Calls32.asif_df_div, C.asif_mc_scale_df_pow2 Math32.scaleCallA64,
  C.asif_exp_df_scaled_regs AArch64.Calls32.asif_exp_df_scaled_regs,
  C.asif_bessel_inv_sqrt_norm AArch64.Calls32.asif_bessel_inv_sqrt_norm,
  C.asif_df_add AArch64.Calls32.asif_df_add]

set_option maxRecDepth 50000 in
lift_program F (A64.cfg32 callees) AArch64.Calls32.as_if_i0ef_cr 4000

-- What is left of the theorem behind the code.
set_option maxRecDepth 50000 in
word_left Goal {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.as_if_i0ef_cr AArch64.Calls32.as_if_i0ef_cr) := by
  refine A64.fn32_of F.prog_eq F.checks h ?_
  word_goal [x]

set_option maxRecDepth 50000 in
theorem part0 {x : W} (range : Span.Is x [(0, 0x40ffffff), (0x80000000, 0xc0ffffff)]) : Goal x := by
  with_lets
    delta Goal
    word_cases [as_if_i0ef_cr, asif_df_fast2sum, asif_ibessel_eval_df, asif_df_2prod,
      ASIF_BLOOM1_I0E, ASIF_BLOOM2_I0E, Bessel.even_left, Bessel.even_right, Bessel.even_left',
      Bessel.even_right', Bessel.add_not, Bessel.not_add, Bessel.zero_sub, BesselUp.left,
      BesselUp.right, BesselUp.left', BesselUp.right', BesselUp.not_shift, BesselUp.not_sshift]

set_option maxRecDepth 50000 in
theorem part1 {x : W}
    (range : Span.Is x [(0x41000000, 0x4c7fffff), (0xc1000000, 0xcc7fffff)]) : Goal x := by
  with_lets
    delta Goal
    word_cases [as_if_i0ef_cr, asif_df_fast2sum, asif_ibessel_eval_df, asif_df_2prod,
      ASIF_BLOOM1_I0E, ASIF_BLOOM2_I0E, Bessel.even_left, Bessel.even_right, Bessel.even_left',
      Bessel.even_right', Bessel.add_not, Bessel.not_add, Bessel.zero_sub, BesselUp.left,
      BesselUp.right, BesselUp.left', BesselUp.right', BesselUp.not_shift, BesselUp.not_sshift]

set_option maxRecDepth 50000 in
theorem part2 {x : W}
    (range : Span.Is x [(0x4c800000, 0x7fffffff), (0xcc800000, 0xffffffff)]) : Goal x := by
  with_lets
    delta Goal
    word_cases [as_if_i0ef_cr, asif_df_fast2sum, asif_ibessel_eval_df, asif_df_2prod,
      ASIF_BLOOM1_I0E, ASIF_BLOOM2_I0E, Bessel.even_left, Bessel.even_right, Bessel.even_left',
      Bessel.even_right', Bessel.add_not, Bessel.not_add, Bessel.zero_sub, BesselUp.left,
      BesselUp.right, BesselUp.left', BesselUp.right', BesselUp.not_shift, BesselUp.not_sshift]

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.as_if_i0ef_cr AArch64.Calls32.as_if_i0ef_cr) :=
  Goal.all h fun x => Parts.two _ (.start x) part0 fun h =>
    Parts.two _ h part1 fun h =>
    Parts.last h rfl part2

end as_if_i0ef_cr

end AsIf.AArch64.Machine32
