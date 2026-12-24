import AsIf.Math64.C
import AsIf.Math64.Source.AtanCore
import AsIf.Math64.Source.TrigSide

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/asin.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_asin_near (fuel : Nat) (u : W64) (c : W64) : Option (W64) :=
  let m : W64 := ((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64)
  let z : Spoint := (asif_m64_mid c)
  match (asif_m64_trig_above fuel 0#32 (z.m >>> 10) 2#32 (((-61#32) - z.e) &&& 0x7ff#32) m (0x433#32 - (BitVec.setWidth 32 (u >>> 52)))) with
  | none => none
  | some below =>
    some ((c + 1#64) - (BitVec.setWidth 64 below))

def as_if_asin_cr (fuel : Nat) (x : W64) : Option (W64) :=
  let w : W64 := x
  let u : W64 := (w &&& 0x7fffffffffffffff#64)
  let sign : W64 := (w &&& 0x8000000000000000#64)
  cond (BitVec.ule 0x3ff0000000000000#64 u)
      (cond (u == 0x3ff0000000000000#64)
          (some (sign ||| 0x3ff921fb54442d18#64))
        <|
      some (ddiv (dsub x x) (dsub x x)))
    <|
  cond (BitVec.ult u 0x3e50000000000000#64)
      (some x)
    <|
  let v : W64 := u
  let p : Sdd := (asif_m64_atan_core (Sdd.mk v 0x0000000000000000#64) (asif_m64_atan_leg v) 0#32)
  let r : Sguess := (asif_m64_dd_near p 67#32)
  cond (r.sure != 0#32)
      (some (sign ||| r.c))
    <|
  match (asif_m64_asin_near fuel u r.c) with
  | none => none
  | some c =>
    some (sign ||| c)

end AsIf.Math64
