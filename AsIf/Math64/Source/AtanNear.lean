import AsIf.Math64.C
import AsIf.Math64.Source.Round
import AsIf.Math64.Source.TrigSide

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/atan_near.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_atan2_near (fuel : Nat) (m : W64) (d : W64) (k : W) (left : W) (c : W64) : Option (W64) :=
  let z : Spoint := (asif_m64_mid c)
  match (asif_m64_atan2_above fuel m (cond (BitVec.slt k 0#32) (-k) 0#32) d (cond (BitVec.slt k 0#32) 0#32 k) left (z.m >>> 10) (((-10#32) - z.e) &&& 0x7ff#32)) with
  | none => none
  | some side =>
    some (c + (BitVec.setWidth 64 side))

end AsIf.Math64
