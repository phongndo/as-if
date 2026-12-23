import AsIf.Math64.C
import AsIf.Math64.Source.TrigReduce

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/sin.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def as_if_sin_cr (fuel : Nat) (x : W64) : Option (W64) :=
  let w : W64 := x
  let u : W64 := (w &&& 0x7fffffffffffffff#64)
  cond (BitVec.ule 0x7ff0000000000000#64 u)
      (some (dsub x x))
    <|
  cond (BitVec.ult u 0x3e50000000000000#64)
      (some x)
    <|
  let t : Sangle := (asif_m64_quarter_turns 0#32 u)
  let sign : W64 := ((w ^^^ ((BitVec.setWidth 64 t.q) <<< 62)) &&& 0x8000000000000000#64)
  let r : Sguess := (asif_m64_sine_round (asif_m64_sine_core t.r.hi t.r.lo t.j))
  cond (r.sure != 0#32)
      (some (sign ||| r.c))
    <|
  match (asif_m64_trig_near fuel 0#32 u r.c) with
  | none => none
  | some c =>
    some (sign ||| c)

end AsIf.Math64
