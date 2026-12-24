import AsIf.Math64.DefinedC
import AsIf.Math64.Source.Atan2
import AsIf.Math64.Defined.AtanCore
import AsIf.Math64.Defined.AtanNear

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/atan2.h`. Do not edit.

No operation of these functions needs a condition: asif_m64_atan2_limit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_atan2_tiny_defined (m : W64) (d : W64) (k : W) : Bool :=
  ((BitVec.setWidth 128 d) != 0#128) &&
  let v : W128 := (udiv (((BitVec.setWidth 128 m) <<< 66) - 1#128) (BitVec.setWidth 128 d))
  (!(BitVec.ssubOverflow k 66#32)) &&
  (asif_m64_nearest_defined v (k - 66#32))

def asif_m64_atan2_angle_defined (fuel : Nat) (m : W64) (d : W64) (k : W) (left : W) : Bool :=
  cond (BitVec.slt 60#32 k)
      (true)
      (cond (BitVec.slt k (-61#32))
          ((cond (left != 0#32) true ((asif_m64_atan2_tiny_defined m d k))))
          ((!(BitVec.saddOverflow k 1022#32)) &&
          let v : W64 := (m + ((BitVec.signExtend 64 (k + 1022#32)) <<< 52))
          let u : W64 := (d + 0x3fe0000000000000#64)
          (asif_m64_atan_core_defined (Sdd.mk v 0x0000000000000000#64) (Sdd.mk u 0x0000000000000000#64) left) &&
          let p : Sdd := (asif_m64_atan_core (Sdd.mk v 0x0000000000000000#64) (Sdd.mk u 0x0000000000000000#64) left)
          (asif_m64_dd_near_defined p 67#32) &&
          let r : Sguess := (asif_m64_dd_near p 67#32)
          cond (r.sure != 0#32)
              (true)
              ((asif_m64_atan2_near_defined fuel m d k left r.c))))

def as_if_atan2_cr_defined (fuel : Nat) (y : W64) (x : W64) : Bool :=
  let b : W64 := (y &&& 0x7fffffffffffffff#64)
  let a : W64 := (x &&& 0x7fffffffffffffff#64)
  let sign : W64 := (y &&& 0x8000000000000000#64)
  let left : W := (BitVec.setWidth 32 (x >>> 63))
  cond ((BitVec.ule 0x7fefffffffffffff#64 (b - 1#64)) || (BitVec.ule 0x7fefffffffffffff#64 (a - 1#64)))
      (true)
      ((asif_m64_normalize_defined b) &&
      let n : Sscaled := (asif_m64_normalize b)
      (asif_m64_normalize_defined a) &&
      let d : Sscaled := (asif_m64_normalize a)
      (!(BitVec.ssubOverflow (BitVec.setWidth 32 n.e) (BitVec.setWidth 32 d.e))) &&
      (asif_m64_atan2_angle_defined fuel n.m d.m ((BitVec.setWidth 32 n.e) - (BitVec.setWidth 32 d.e)) left))

end AsIf.Math64
