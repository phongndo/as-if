import AsIf.Math64.DefinedC
import AsIf.Math64.Source.Rsqrt
import AsIf.Math64.Defined.Wide

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/rsqrt.h`. Do not edit.

No operation of these functions needs a condition: asif_m64_rsqrt_guess, asif_m64_rsqrt_above,
asif_m64_rsqrt_search.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def as_if_rsqrt_cr_defined (x : W64) : Bool :=
  let u : W64 := x
  cond (BitVec.ule 0x7fefffffffffffff#64 (u - 1#64))
      (true)
      ((asif_m64_normalize_defined u) &&
      let n : Sscaled := (asif_m64_normalize u)
      let r : W64 := (urem n.e 2#64)
      (Nat.blt r.toNat 64))

end AsIf.Math64
