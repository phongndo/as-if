import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32
import AsIf.Machine.Math32.Trigamma
import AsIf.Machine.Math32.GammaCall

/-!
The AArch64 code of `as_if_trigammaf_cr` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_trigammaf_cr

abbrev callees : Callees := [C.asif_df_add AArch64.Calls32.asif_df_add,
  C.asif_df_mul AArch64.Calls32.asif_df_mul, C.asif_df_mul_f AArch64.Calls32.asif_df_mul_f,
  C.asif_df_div AArch64.Calls32.asif_df_div, C.asif_mc_scale_df_pow2 Math32.scaleCallA64,
  C.asif_mc_sincos_reduced_regs AArch64.Calls32.asif_mc_sincos_reduced_regs,
  C.asif_trigamma_ge1_df AArch64.Calls32.asif_trigamma_ge1_df,
  C.asif_trigamma_pos_df AArch64.Calls32.asif_trigamma_pos_df,
  C.asif_mc_trigamma_tail AArch64.Calls32.asif_mc_trigamma_tail]

set_option maxRecDepth 50000 in
lift_program F (A64.cfg32 callees) AArch64.Calls32.as_if_trigammaf_cr 4000

set_option maxRecDepth 50000 in
theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.as_if_trigammaf_cr AArch64.Calls32.as_if_trigammaf_cr) := by
  refine A64.fn32_of F.prog_eq F.checks h ?_
  word_goal [x]
  have low := Trigamma.low x
  word_cases [as_if_trigammaf_cr, asif_df_2sum, asif_df_2prod, Bool.cond_self, GammaCall.no_high,
    GammaCall.twice_sum, GammaCall.twice_shift, GammaCall.scale_shift]

end as_if_trigammaf_cr

end AsIf.AArch64.Machine32
