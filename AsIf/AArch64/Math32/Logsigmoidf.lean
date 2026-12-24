import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32

/-!
The AArch64 code of `as_if_logsigmoidf_cr` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_logsigmoidf_cr

abbrev callees : Callees := [C.as_if_softplusf_cr AArch64.Calls32.as_if_softplusf_cr]

lift_program F (A64.cfg32 callees) AArch64.Calls32.as_if_logsigmoidf_cr 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.as_if_logsigmoidf_cr AArch64.Calls32.as_if_logsigmoidf_cr) := by
  refine A64.fn32_of F.prog_eq F.checks h ?_
  word_goal [x]
  word_cases [as_if_logsigmoidf_cr]

end as_if_logsigmoidf_cr

end AsIf.AArch64.Machine32
