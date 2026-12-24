import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.Machine.Math32.E1Tail
import AsIf.X86.Tables32
import AsIf.X86.Calls32

/-!
The x86-64 code of `asif_mc_e1e_tail` computes the definition in Source.lean, for an argument from
`2^25` to `2^126`. The code calls nothing. E1Tail.lean has the arithmetic.
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_mc_e1e_tail

abbrev callees : Callees := []

lift_program F (X64.cfg32 callees) X86.Calls32.asif_mc_e1e_tail 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.asif_mc_e1e_tail X86.Calls32.asif_mc_e1e_tail) := by
  refine X64.fn32_of F.prog_eq F.checks h ?_
  word_goal [ux, q]
  have r : E1Tail.Arg ux := AsIf.Machine.lo_up ux ▸ hp
  exact ⟨fun c => E1Tail.tail_x r c, fun c => E1Tail.done_x r c⟩

end asif_mc_e1e_tail

end AsIf.X86.Machine32
