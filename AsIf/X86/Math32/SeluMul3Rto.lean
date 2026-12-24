import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.X86.Tables32
import AsIf.X86.Calls32

/-!
The x86-64 code of `asif_selu_mul3_rto` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_selu_mul3_rto

abbrev callees : Callees := [C.asif_mc_rto_add3 X86.Calls32.asif_mc_rto_add3]

lift_program F (X64.cfg32 callees) X86.Calls32.asif_selu_mul3_rto 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.asif_selu_mul3_rto X86.Calls32.asif_selu_mul3_rto) := by
  refine X64.fn32_of F.prog_eq F.checks h ?_
  word_goal [c0, c1, c2, x]
  word_cases [asif_selu_mul3_rto, asif_df_2sum, asif_df_2prod]

end asif_selu_mul3_rto

end AsIf.X86.Machine32
