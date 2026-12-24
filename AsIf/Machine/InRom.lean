import AsIf.Machine.InRange
import AsIf.Machine.Glue

/-!
`num64_range` for the conditions of `machine_goal` on the constants of the program: the offset is
inside of the chunk.
-/

namespace AsIf.Machine

open AsIf.Math64

theorem In.table {c : Sym.Chunk} {n : Nat} {w : W64} {A : Range.Abs} [In w A]
    (e : A.inside c.off c.size n = true) : c.Has n w := In.inside e

macro_rules
  | `(tactic| in_range) => `(tactic| (with_reducible refine In.table ?_; decide +kernel))

end AsIf.Machine
