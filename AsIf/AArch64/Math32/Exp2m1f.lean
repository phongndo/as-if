import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32
import AsIf.Machine.Math32.Exps
import AsIf.Machine.Math32.Scales

/-!
The AArch64 code of `as_if_exp2m1f_cr` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_exp2m1f_cr

abbrev callees : Callees := [C.asif_df_add AArch64.Calls32.asif_df_add,
  C.asif_df_add_f AArch64.Calls32.asif_df_add_f, C.asif_df_mul AArch64.Calls32.asif_df_mul,
  C.asif_df_mul_f AArch64.Calls32.asif_df_mul_f, C.asif_mc_scale_df_pow2 Math32.scaleCallA64]

lift_program F (A64.cfg32 callees) AArch64.Calls32.as_if_exp2m1f_cr 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.as_if_exp2m1f_cr AArch64.Calls32.as_if_exp2m1f_cr) := by
  refine A64.fn32_of F.prog_eq F.checks h ?_
  word_goal [x]
  word_cases [as_if_exp2m1f_cr, ASIF_BLOOM1_EXP2M1, ASIF_BLOOM2_EXP2M1, Exps.shift_index,
    Exps.neg_hi, Exps.neg_lo, ↑Exps.scaleNumber, Exps.less_64th]

end as_if_exp2m1f_cr

end AsIf.AArch64.Machine32
