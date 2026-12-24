import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.X86.Tables32
import AsIf.X86.Calls32
import AsIf.Machine.Math32.Logs

/-!
The x86-64 code of `asif_erfcinv_guess` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_erfcinv_guess

abbrev callees : Callees := [C.as_if_logf_cr X86.Calls32.as_if_logf_cr]

lift_program F (X64.cfg32 callees) X86.Calls32.asif_erfcinv_guess 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.asif_erfcinv_guess X86.Calls32.asif_erfcinv_guess) := by
  refine X64.fn32_of F.prog_eq F.checks h ?_
  word_goal [mq, eq]
  word_cases [asif_erfcinv_guess, Logs.minus_both]

end asif_erfcinv_guess

end AsIf.X86.Machine32
