import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32
import AsIf.Machine.Math32.Logs

/-!
The AArch64 code of `asif_erfcinv_guess` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_erfcinv_guess

abbrev callees : Callees := [C.as_if_logf_cr AArch64.Calls32.as_if_logf_cr]

lift_program F (A64.cfg32 callees) AArch64.Calls32.asif_erfcinv_guess 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.asif_erfcinv_guess AArch64.Calls32.asif_erfcinv_guess) := by
  refine A64.fn32_of F.prog_eq F.checks h ?_
  word_goal [mq, eq]
  word_cases [asif_erfcinv_guess, Logs.minus_both]

end asif_erfcinv_guess

end AsIf.AArch64.Machine32
