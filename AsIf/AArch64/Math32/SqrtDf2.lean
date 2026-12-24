import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32

/-!
The AArch64 code of `asif_sqrt_df2` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_sqrt_df2

abbrev callees : Callees := []

lift_program F (A64.cfg32 callees) AArch64.Calls32.asif_sqrt_df2 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.asif_sqrt_df2 AArch64.Calls32.asif_sqrt_df2) := by
  refine A64.fn32_of F.prog_eq F.checks h ?_
  word_goal [z_hi, z_lo]
  word_cases [asif_sqrt_df2, asif_df_2sum]

end asif_sqrt_df2

end AsIf.AArch64.Machine32
