import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32
import AsIf.Machine.Math32.Lists

/-!
The AArch64 code of `asif_lgamma_2_div_t` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_lgamma_2_div_t

abbrev callees : Callees := [C.asif_df_add AArch64.Calls32.asif_df_add,
  C.asif_df_mul AArch64.Calls32.asif_df_mul]

lift_program F (A64.cfg32 callees) AArch64.Calls32.asif_lgamma_2_div_t 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.asif_lgamma_2_div_t AArch64.Calls32.asif_lgamma_2_div_t) := by
  refine A64.fn32_of F.prog_eq F.checks h ?_
  word_goal [t_hi, t_lo]
  word_cases [asif_lgamma_2_div_t, Cases.entryOfList]

end asif_lgamma_2_div_t

end AsIf.AArch64.Machine32
