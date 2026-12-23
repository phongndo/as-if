import AsIf.Math64.C
import AsIf.Math64.Source.TrigTurn

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/sinpi.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def as_if_sinpi_cr (fuel : Nat) (x : W64) : Option (W64) :=
  let w : W64 := x
  let u : W64 := (w &&& 0x7fffffffffffffff#64)
  cond (BitVec.ule 0x7ff0000000000000#64 u)
      (some (dsub x x))
    <|
  let t : Sturn := (asif_m64_half_turns u)
  cond (deq t.f 0x0000000000000000#64)
      (some (w &&& 0x8000000000000000#64))
    <|
  let sign : W64 := (((w ^^^ t.f) ^^^ (t.odd <<< 63)) &&& 0x8000000000000000#64)
  let g : W64 := (dabs t.f)
  let r : Sguess := (cond (dlt g 0x3c30000000000000#64) (asif_m64_sinpi_tiny g) (asif_m64_sinpi_guess 0#32 g))
  cond (r.sure != 0#32)
      (some (sign ||| r.c))
    <|
  match (asif_m64_sinpi_near fuel 0#32 g r.c) with
  | none => none
  | some c =>
    some (sign ||| c)

end AsIf.Math64
