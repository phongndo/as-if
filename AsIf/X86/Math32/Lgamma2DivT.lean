import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.X86.Tables32
import AsIf.X86.Calls32
import AsIf.Machine.Math32.Lists

/-!
The x86-64 code of `asif_lgamma_2_div_t` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_lgamma_2_div_t

abbrev callees : Callees := [C.asif_df_add X86.Calls32.asif_df_add,
  C.asif_df_mul X86.Calls32.asif_df_mul]

lift_program F (X64.cfg32 callees) X86.Calls32.asif_lgamma_2_div_t 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.asif_lgamma_2_div_t X86.Calls32.asif_lgamma_2_div_t) := by
  refine X64.fn32_of F.prog_eq F.checks h ?_
  word_goal [t_hi, t_lo]
  word_cases [asif_lgamma_2_div_t, Cases.entryOfList]

end asif_lgamma_2_div_t

end AsIf.X86.Machine32
