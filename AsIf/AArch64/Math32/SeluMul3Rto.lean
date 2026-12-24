import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32

/-!
The AArch64 code of `asif_selu_mul3_rto` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_selu_mul3_rto

abbrev callees : Callees := [C.asif_mc_rto_add3 AArch64.Calls32.asif_mc_rto_add3]

lift_program F (A64.cfg32 callees) AArch64.Calls32.asif_selu_mul3_rto 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.asif_selu_mul3_rto AArch64.Calls32.asif_selu_mul3_rto) := by
  refine A64.fn32_of F.prog_eq F.checks h ?_
  word_goal [c0, c1, c2, x]
  word_cases [asif_selu_mul3_rto, asif_df_2sum, asif_df_2prod]

end asif_selu_mul3_rto

end AsIf.AArch64.Machine32
