import AsIf.Math64.C
import AsIf.Math64.Source.TrigReduce

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/cos.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def as_if_cos_cr (fuel : Nat) (x : W64) : Option (W64) :=
  let u : W64 := (x &&& 0x7fffffffffffffff#64)
  cond (BitVec.ule 0x7ff0000000000000#64 u)
      (some (dsub x x))
    <|
  cond (BitVec.ult u 0x3e40000000000000#64)
      (some 0x3ff0000000000000#64)
    <|
  let t : Sangle := (asif_m64_quarter_turns 1#32 u)
  let sign : W64 := (((BitVec.setWidth 64 t.q) <<< 62) &&& 0x8000000000000000#64)
  let r : Sguess := (asif_m64_sine_round (asif_m64_sine_core t.r.hi t.r.lo t.j))
  cond (r.sure != 0#32)
      (some (sign ||| r.c))
    <|
  match (asif_m64_trig_near fuel 1#32 u r.c) with
  | none => none
  | some c =>
    some (sign ||| c)

end AsIf.Math64
