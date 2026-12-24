import AsIf.Math64.C
import AsIf.Math64.Source.AtanCore
import AsIf.Math64.Source.AtanNear

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/atan2.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_atan2_tiny (m : W64) (d : W64) (k : W) : W64 :=
  let v : W128 := (udiv (((BitVec.setWidth 128 m) <<< 66) - 1#128) (BitVec.setWidth 128 d))
  (asif_m64_nearest v (k - 66#32))

def asif_m64_atan2_limit (b : W64) (a : W64) (left : W) : W64 :=
  cond ((b == 0x7ff0000000000000#64) && (a == 0x7ff0000000000000#64))
      ((cond (left != 0#32) 0x4002d97c7f3321d2#64 0x3fe921fb54442d18#64))
    <|
  cond ((b == 0#64) || (a == 0x7ff0000000000000#64))
      ((cond (left != 0#32) 0x400921fb54442d18#64 0#64))
    <|
  0x3ff921fb54442d18#64

def asif_m64_atan2_angle (fuel : Nat) (m : W64) (d : W64) (k : W) (left : W) : Option (W64) :=
  cond (BitVec.slt 60#32 k)
      (some 0x3ff921fb54442d18#64)
    <|
  cond (BitVec.slt k (-61#32))
      (some (cond (left != 0#32) 0x400921fb54442d18#64 (asif_m64_atan2_tiny m d k)))
    <|
  let v : W64 := (m + ((BitVec.signExtend 64 (k + 1022#32)) <<< 52))
  let u : W64 := (d + 0x3fe0000000000000#64)
  let p : Sdd := (asif_m64_atan_core (Sdd.mk v 0x0000000000000000#64) (Sdd.mk u 0x0000000000000000#64) left)
  let r : Sguess := (asif_m64_dd_near p 67#32)
  cond (r.sure != 0#32)
      (some r.c)
    <|
  (asif_m64_atan2_near fuel m d k left r.c)

def as_if_atan2_cr (fuel : Nat) (y : W64) (x : W64) : Option (W64) :=
  let b : W64 := (y &&& 0x7fffffffffffffff#64)
  let a : W64 := (x &&& 0x7fffffffffffffff#64)
  let sign : W64 := (y &&& 0x8000000000000000#64)
  let left : W := (BitVec.setWidth 32 (x >>> 63))
  cond ((BitVec.ule 0x7fefffffffffffff#64 (b - 1#64)) || (BitVec.ule 0x7fefffffffffffff#64 (a - 1#64)))
      (cond ((BitVec.ult 0x7ff0000000000000#64 b) || (BitVec.ult 0x7ff0000000000000#64 a))
          (some (dadd x y))
        <|
      some ((asif_m64_atan2_limit b a left) ||| sign))
    <|
  let n : Sscaled := (asif_m64_normalize b)
  let d : Sscaled := (asif_m64_normalize a)
  match (asif_m64_atan2_angle fuel n.m d.m ((BitVec.setWidth 32 n.e) - (BitVec.setWidth 32 d.e)) left) with
  | none => none
  | some c =>
    some (c ||| sign)

end AsIf.Math64
