import AsIf.Math64.C
import AsIf.Math64.Source.AtanCore
import AsIf.Math64.Source.TrigSide

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/acospi.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_acospi_near (fuel : Nat) (u : W64) (left : W) (c : W64) : Option (W64) :=
  let m : W64 := ((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64)
  let z : Spoint := (asif_m64_mid c)
  let y : W64 := (cond (left != 0#32) (0x40000000000000#64 - (z.m >>> 10)) (z.m >>> 10))
  match (asif_m64_sinpi_above fuel 1#32 y (((-10#32) - z.e) &&& 0x7ff#32) m (0x433#32 - (BitVec.setWidth 32 (u >>> 52)))) with
  | none => none
  | some side =>
    some (c + (BitVec.setWidth 64 (side ^^^ left)))

def as_if_acospi_cr (fuel : Nat) (x : W64) : Option (W64) :=
  let w : W64 := x
  let u : W64 := (w &&& 0x7fffffffffffffff#64)
  let left : W := (BitVec.setWidth 32 (w >>> 63))
  cond (BitVec.ule 0x3ff0000000000000#64 u)
      (cond (u == 0x3ff0000000000000#64)
          (some (cond (left != 0#32) 0x3ff0000000000000#64 0x0000000000000000#64))
        <|
      some (ddiv (dsub x x) (dsub x x)))
    <|
  cond (BitVec.ult u 0x3c80000000000000#64)
      (some 0x3fe0000000000000#64)
    <|
  let v : W64 := u
  let p : Sdd := (asif_m64_atan_core (asif_m64_atan_leg v) (Sdd.mk v 0x0000000000000000#64) left)
  let r : Sguess := (asif_m64_dd_near (asif_m64_atan_half_turns p) 67#32)
  cond (r.sure != 0#32)
      (some r.c)
    <|
  match (asif_m64_acospi_near fuel u left r.c) with
  | none => none
  | some c =>
    some c

end AsIf.Math64
