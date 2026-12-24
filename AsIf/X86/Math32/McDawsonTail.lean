import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.Machine.Math32.Tails
import AsIf.X86.Tables32
import AsIf.X86.Calls32

/-!
The x86-64 code of `asif_mc_dawson_tail` computes the definition in Source.lean, for an argument
from `2^14` to `2^125`. The code calls nothing. Tails.lean has the arithmetic.
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_mc_dawson_tail

abbrev callees : Callees := []

lift_program F (X64.cfg32 callees) X86.Calls32.asif_mc_dawson_tail 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.asif_mc_dawson_tail X86.Calls32.asif_mc_dawson_tail) := by
  refine X64.fn32_of F.prog_eq F.checks h ?_
  word_goal [ax, q]
  have r : Tails.DawsonArg ax := AsIf.Machine.lo_up ax ▸ hp
  exact ⟨fun c => ⟨fun d => Tails.dawson_x r c d, fun d => Tails.dawson_gap_x r c d⟩,
    fun c => Tails.dawson_done_x c⟩

end asif_mc_dawson_tail

end AsIf.X86.Machine32
