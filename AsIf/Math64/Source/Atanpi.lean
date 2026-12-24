import AsIf.Math64.C
import AsIf.Math64.Source.AtanCore
import AsIf.Math64.Source.AtanSide

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/atanpi.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_atanpi_near (fuel : Nat) (u : W64) (c : W64) : Option (W64) :=
  let e : W := (BitVec.setWidth 32 (u >>> 52))
  let f : W64 := (u &&& 0xfffffffffffff#64)
  let m : W64 := (cond (e == 0#32) f (f ||| 0x10000000000000#64))
  let k : W := (cond (e == 0#32) 1#32 e)
  let z : Spoint := (asif_m64_mid c)
  match (asif_m64_atanpi_above fuel m (cond (BitVec.ult k 0x433#32) (0x433#32 - k) 0#32) 1#64 (cond (BitVec.ult k 0x433#32) 0#32 (k - 0x433#32)) (z.m >>> 10) (((-10#32) - z.e) &&& 0x7ff#32)) with
  | none => none
  | some side =>
    some (c + (BitVec.setWidth 64 side))

def as_if_atanpi_cr (fuel : Nat) (x : W64) : Option (W64) :=
  let w : W64 := x
  let u : W64 := (w &&& 0x7fffffffffffffff#64)
  let sign : W64 := (w &&& 0x8000000000000000#64)
  cond (BitVec.ule 0x4370000000000000#64 u)
      (cond (BitVec.ult 0x7ff0000000000000#64 u)
          (some (dadd x x))
        <|
      some (sign ||| 0x3fe0000000000000#64))
    <|
  cond (u == 0#64)
      (some x)
    <|
  cond (u == 0x3ff0000000000000#64)
      (some (sign ||| 0x3fd0000000000000#64))
    <|
  let r : Sguess := (cond (BitVec.ult u 0x3db0000000000000#64) (asif_m64_atanpi_tiny u) (asif_m64_dd_near (asif_m64_atan_half_turns (asif_m64_atan_word u)) 67#32))
  cond (r.sure != 0#32)
      (some (sign ||| r.c))
    <|
  match (asif_m64_atanpi_near fuel u r.c) with
  | none => none
  | some c =>
    some (sign ||| c)

end AsIf.Math64
