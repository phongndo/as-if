import AsIf.Math64.C
import AsIf.Math64.Source.TanCore
import AsIf.Math64.Source.TrigReduce

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/tan.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_tan_near (fuel : Nat) (u : W64) (c : W64) : Option (W64) :=
  let e : W := (BitVec.setWidth 32 (u >>> 52))
  let m : W64 := ((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64)
  let z : Spoint := (asif_m64_mid c)
  match (asif_m64_tan_above fuel m (cond (BitVec.ult 1022#32 e) (e - 1022#32) 0#32) (cond (BitVec.ult 1022#32 e) 0#32 (1022#32 - e)) (z.m >>> 10) ((0#32 - z.e) &&& 0x7ff#32)) with
  | none => none
  | some side =>
    some (c + (BitVec.setWidth 64 side))

def as_if_tan_cr (fuel : Nat) (x : W64) : Option (W64) :=
  let w : W64 := x
  let u : W64 := (w &&& 0x7fffffffffffffff#64)
  cond (BitVec.ule 0x7ff0000000000000#64 u)
      (some (dsub x x))
    <|
  cond (BitVec.ult u 0x3e40000000000000#64)
      (some x)
    <|
  let t : Sangle := (asif_m64_quarter_turns 0#32 u)
  let sign : W64 := ((w ^^^ ((BitVec.setWidth 64 t.q) <<< 63)) &&& 0x8000000000000000#64)
  let r : Sguess := (asif_m64_tan_guess t.r.hi t.r.lo t.j)
  cond (r.sure != 0#32)
      (some (sign ||| r.c))
    <|
  match (asif_m64_tan_near fuel u r.c) with
  | none => none
  | some c =>
    some (sign ||| c)

end AsIf.Math64
