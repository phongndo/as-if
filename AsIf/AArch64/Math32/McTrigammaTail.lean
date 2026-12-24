import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.Machine.Math32.Tails
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32

/-!
The AArch64 code of `asif_mc_trigamma_tail` computes the definition in Source.lean, for an argument
from `2^33`, up to the largest finite number. The code calls nothing. Tails.lean has the arithmetic.
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_mc_trigamma_tail

abbrev callees : Callees := []

lift_program F (A64.cfg32 callees) AArch64.Calls32.asif_mc_trigamma_tail 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.asif_mc_trigamma_tail AArch64.Calls32.asif_mc_trigamma_tail) := by
  refine A64.fn32_of F.prog_eq F.checks h ?_
  word_goal [ux, q]
  have r : Tails.TrigammaArg ux := AsIf.Machine.lo_up ux ▸ hp
  exact ⟨fun c => Tails.trigamma_a r c, fun c => Tails.trigamma_done_a c⟩

end asif_mc_trigamma_tail

end AsIf.AArch64.Machine32
