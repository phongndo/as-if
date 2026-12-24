import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.X86.Tables32
import AsIf.X86.Calls32

/-!
The x86-64 code of `asif_sqrt_df2` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_sqrt_df2

abbrev callees : Callees := []

lift_program F (X64.cfg32 callees) X86.Calls32.asif_sqrt_df2 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.asif_sqrt_df2 X86.Calls32.asif_sqrt_df2) := by
  refine X64.fn32_of F.prog_eq F.checks h ?_
  word_goal [z_hi, z_lo]
  word_cases [asif_sqrt_df2, asif_df_2sum]

end asif_sqrt_df2

end AsIf.X86.Machine32
