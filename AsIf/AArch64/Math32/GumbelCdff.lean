import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32
import AsIf.Machine.Math32.Cmn
import AsIf.Machine.Math32.ExpRange

/-!
The AArch64 code of `as_if_gumbel_cdff_cr` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_gumbel_cdff_cr

abbrev callees : Callees := [C.asif_mc_scale_df_pow2 Math32.scaleCallA64,
  C.asif_exp_df_scaled_regs AArch64.Calls32.asif_exp_df_scaled_regs]

lift_program F (A64.cfg32 callees) AArch64.Calls32.as_if_gumbel_cdff_cr 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.as_if_gumbel_cdff_cr AArch64.Calls32.as_if_gumbel_cdff_cr) := by
  refine A64.fn32_of F.prog_eq F.checks h ?_
  word_goal [x]
  word_cases [as_if_gumbel_cdff_cr, Cmn.over, Cmn.over1, Cmn.over2, Cmn.over3, Cmn.over4,
    Cmn.over5, Cmn.over6, Cmn.over7, Cmn.carry, Exps.neg_hi, Exps.neg_lo, ExpRange.hi0,
    ExpRange.hi0_number, ExpRange.hi1, ExpRange.hi1_number, ExpRange.hi2, ExpRange.hi2_number,
    ExpRange.hi3, ExpRange.hi3_number, ExpRange.hi4, ExpRange.hi4_number, ExpRange.hi5,
    ExpRange.hi5_number, ExpRange.lo0, ExpRange.lo0_number, ExpRange.lo1, ExpRange.lo1_number,
    ExpRange.lo2, ExpRange.lo2_number, ExpRange.lo3, ExpRange.lo3_number, ExpRange.lo4,
    ExpRange.lo4_number, ExpRange.lo5, ExpRange.lo5_number]

end as_if_gumbel_cdff_cr

end AsIf.AArch64.Machine32
