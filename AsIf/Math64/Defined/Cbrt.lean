import AsIf.Math64.DefinedC
import AsIf.Math64.Source.Cbrt
import AsIf.Math64.Defined.Wide

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/cbrt.h`. Do not edit.

No operation of these functions needs a condition: asif_m64_cbrt_above, asif_m64_cbrt_search.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_cbrt_guess_defined (m : W64) (r : W64) : Bool :=
  let t : W64 := (m + 0x3fe0000000000000#64)
  let a : W64 := ((m + 0x3fe0000000000000#64) + (r <<< 52))
  let t2 : W64 := (dmul t t)
  let p : W64 := (dfma (dfma t (dneg 0x3fa99154744057f5#64) 0x3fd456220696234c#64) t2 (dfma t (dneg 0x3fe9eb31f3076e9a#64) 0x3ff8ab91ba763fe7#64))
  let d : W64 := (dfma (dneg (dmul t p)) (dmul p p) 0x3ff0000000000000#64)
  let v : W64 := (dfma (dmul p d) (dfma d 0x3fcc71c71c71c71c#64 0x3fd5555555555555#64) p)
  (Nat.blt r.toNat 3)

def as_if_cbrt_cr_defined (x : W64) : Bool :=
  let w : W64 := x
  let u : W64 := (w &&& 0x7fffffffffffffff#64)
  cond (BitVec.ule 0x7fefffffffffffff#64 (u - 1#64))
      (true)
      ((asif_m64_normalize_defined u) &&
      let n : Sscaled := (asif_m64_normalize u)
      let q : W64 := (udiv n.e 3#64)
      let r : W64 := (urem n.e 3#64)
      (Nat.blt r.toNat 64) &&
      let m : W64 := (n.m <<< r.toNat)
      (asif_m64_cbrt_guess_defined n.m r))

end AsIf.Math64
