import AsIf.Math64.C
import AsIf.Math64.Source.AtanCore
import AsIf.Math64.Source.AtanNear

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/atan.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def as_if_atan_cr (fuel : Nat) (x : W64) : Option (W64) :=
  let w : W64 := x
  let u : W64 := (w &&& 0x7fffffffffffffff#64)
  let sign : W64 := (w &&& 0x8000000000000000#64)
  cond (BitVec.ule 0x4370000000000000#64 u)
      (cond (BitVec.ult 0x7ff0000000000000#64 u)
          (some (dadd x x))
        <|
      some (sign ||| 0x3ff921fb54442d18#64))
    <|
  cond (BitVec.ult u 0x3e40000000000000#64)
      (some x)
    <|
  let r : Sguess := (asif_m64_dd_near (asif_m64_atan_word u) 67#32)
  cond (r.sure != 0#32)
      (some (sign ||| r.c))
    <|
  match (asif_m64_atan2_near fuel ((u &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) 0x10000000000000#64 ((BitVec.setWidth 32 (u >>> 52)) - 1023#32) 0#32 r.c) with
  | none => none
  | some c =>
    some (sign ||| c)

end AsIf.Math64
