import AsIf.Math64.C
import AsIf.Math64.Source.TrigTurn

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/cospi.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def as_if_cospi_cr (fuel : Nat) (x : W64) : Option (W64) :=
  let u : W64 := (x &&& 0x7fffffffffffffff#64)
  cond (BitVec.ule 0x7ff0000000000000#64 u)
      (some (dsub x x))
    <|
  let t : Sturn := (asif_m64_half_turns u)
  let g : W64 := (dabs t.f)
  let sign : W64 := (t.odd <<< 63)
  cond (dlt g 0x3e20000000000000#64)
      (some (sign ||| 0x3ff0000000000000#64))
    <|
  let r : Sguess := (asif_m64_sinpi_guess 1#32 g)
  cond (r.sure != 0#32)
      (some (sign ||| r.c))
    <|
  match (asif_m64_sinpi_near fuel 1#32 g r.c) with
  | none => none
  | some c =>
    some (sign ||| c)

end AsIf.Math64
