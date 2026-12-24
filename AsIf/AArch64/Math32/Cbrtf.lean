import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32
import AsIf.Machine.Math32.Cbrts

/-!
The AArch64 code of `as_if_cbrtf_cr` computes the definition in Source.lean. The
premise is the same statement for the functions that the code calls. This file is generated.
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace as_if_cbrtf_cr

abbrev callees : Callees := []

lift_program F (A64.cfg32 callees) AArch64.Calls32.as_if_cbrtf_cr 4000

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.as_if_cbrtf_cr AArch64.Calls32.as_if_cbrtf_cr) := by
  refine A64.fn32_of F.prog_eq F.checks h ?_
  word_goal [x]
  have := Cbrts.poly x
  have := Cbrts.poly (x <<< (clz (x &&& 0x7fffffff#32) - 8#32).toNat)
  have := Cbrts.scaled x
  have ⟨_, _⟩ :=
    Cbrts.scaled_low (x <<< (clz (x &&& 0x7fffffff#32) - 8#32).toNat) (x &&& 0x7fffffff#32)
  refine Cube.by_kind x ?_ ?_ ?_ <;> intro range
  iterate 2 word_cases [as_if_cbrtf_cr, Cube.third, Cube.rest_add, Cube.rest_test,
    Cube.rest_zero, Cube.rest_one]
  word_cases [as_if_cbrtf_cr, Cube.third, Cube.rest_add, Cube.rest_test, Cube.rest_zero,
    Cube.rest_one]

end as_if_cbrtf_cr

end AsIf.AArch64.Machine32
