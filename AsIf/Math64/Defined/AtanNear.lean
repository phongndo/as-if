import AsIf.Math64.DefinedC
import AsIf.Math64.Source.AtanNear
import AsIf.Math64.Defined.Round
import AsIf.Math64.Defined.TrigSide

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/atan_near.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_atan2_near_defined (fuel : Nat) (m : W64) (d : W64) (k : W) (left : W) (c : W64) : Bool :=
  (asif_m64_mid_defined c) &&
  let z : Spoint := (asif_m64_mid c)
  (cond (BitVec.slt k 0#32) ((!(BitVec.negOverflow k))) true) &&
  (!(BitVec.ssubOverflow (-10#32) z.e)) &&
  (asif_m64_atan2_above_defined fuel m (cond (BitVec.slt k 0#32) (-k) 0#32) d (cond (BitVec.slt k 0#32) 0#32 k) left (z.m >>> 10) (((-10#32) - z.e) &&& 0x7ff#32))

end AsIf.Math64
