import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.X86.Tables32
import AsIf.X86.Calls32
import AsIf.Machine.Math32.TrigSign

/-!
The x86-64 code of `as_if_sincf_cr` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_sincf_cr

abbrev callees : Callees := [C.asif_df_add X86.Calls32.asif_df_add,
  C.asif_df_add_f X86.Calls32.asif_df_add_f, C.asif_df_mul X86.Calls32.asif_df_mul,
  C.asif_df_mul_f X86.Calls32.asif_df_mul_f, C.asif_df_div X86.Calls32.asif_df_div,
  C.asif_lgamma_sinpi_half_df X86.Calls32.asif_lgamma_sinpi_half_df]

lift_program F (X64.cfg32 callees) X86.Calls32.as_if_sincf_cr 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.as_if_sincf_cr X86.Calls32.as_if_sincf_cr) := by
  refine X64.fn32_of F.prog_eq F.checks h ?_
  word_goal [x]
  word_cases [as_if_sincf_cr, ASIF_BLOOM1_SINC, ASIF_BLOOM2_SINC, TrigSign.sign_beq]
  all_goals exact absurd ‹isNaN32 0#32 = true› (by decide)

end as_if_sincf_cr

end AsIf.X86.Machine32
