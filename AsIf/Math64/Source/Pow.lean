import AsIf.Math64.C
import AsIf.Math64.Source.PowCore
import AsIf.Math64.Source.PowNear

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/pow.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_parity64 (u : W64) : W :=
  let e : W := (BitVec.setWidth 32 (u >>> 52))
  cond (BitVec.ult e 1023#32)
      (0#32)
    <|
  cond (BitVec.ult 0x433#32 e)
      (2#32)
    <|
  let m : W64 := ((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64)
  let s : W := (0x433#32 - e)
  cond ((m &&& ((1#64 <<< s.toNat) - 1#64)) != 0#64)
      (0#32)
    <|
  (2#32 - (BitVec.setWidth 32 ((m >>> s.toNat) &&& 1#64)))

def as_if_pow_cr (fuel : Nat) (x : W64) (y : W64) : Option (W64) :=
  let ux : W64 := x
  let uy : W64 := y
  let ax : W64 := (ux &&& 0x7fffffffffffffff#64)
  let ay : W64 := (uy &&& 0x7fffffffffffffff#64)
  cond ((ay == 0#64) || (ux == 0x3ff0000000000000#64))
      (some 0x3ff0000000000000#64)
    <|
  cond ((BitVec.ult 0x7ff0000000000000#64 ax) || (BitVec.ult 0x7ff0000000000000#64 ay))
      (some (dadd x y))
    <|
  let p : W := (asif_m64_parity64 ay)
  let sign : W64 := (cond (p == 1#32) (ux &&& 0x8000000000000000#64) 0#64)
  cond ((ax == 0x3ff0000000000000#64) && (p != 0#32))
      (some (sign ||| 0x3ff0000000000000#64))
    <|
  cond (((ax == 0#64) || (ax == 0x7ff0000000000000#64)) || (BitVec.ule 0x43f0000000000000#64 ay))
      (let up : W64 := ((BitVec.signExtend 64 (cond (BitVec.ult 0x3ff0000000000000#64 ax) 1#32 0#32)) ^^^ (uy >>> 63))
      some (sign ||| (cond (up != 0#64) 0x7ff0000000000000#64 0#64)))
    <|
  cond ((ux != ax) && (p == 0#32))
      (some (ddiv (dsub x x) (dsub x x)))
    <|
  cond (BitVec.ult ay 0x3bf0000000000000#64)
      (some 0x3ff0000000000000#64)
    <|
  let t : Sdd := (asif_m64_dd_mul_d (asif_m64_pow_ln (asif_m64_normalize ax)) y)
  cond (dlt 0x40862e6666666666#64 t.hi)
      (some (sign ||| 0x7ff0000000000000#64))
    <|
  cond (dlt t.hi (dneg 0x408749999999999a#64))
      (some sign)
    <|
  let g : Sguess := (asif_m64_pow_exp t)
  cond (g.sure != 0#32)
      (some (sign ||| g.c))
    <|
  match (asif_m64_pow_near fuel g.c ax uy) with
  | none => none
  | some w =>
    some (sign ||| w)

end AsIf.Math64
