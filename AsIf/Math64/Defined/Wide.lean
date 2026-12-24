import AsIf.Math64.DefinedC
import AsIf.Math64.Source.Wide
import AsIf.Math64.Defined.Base

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/wide.h`. Do not edit.

No operation of these functions needs a condition: asif_m64_mul_high.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_normalize_defined (u : W64) : Bool :=
  let e : W64 := (u >>> 52)
  cond (e == 0#64)
      ((u != 0#64) &&
      let s : W64 := ((BitVec.signExtend 64 (clzll u)) - 11#64)
      (Nat.blt s.toNat 64))
      (true)

end AsIf.Math64
