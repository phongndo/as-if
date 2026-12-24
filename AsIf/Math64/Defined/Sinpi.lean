import AsIf.Math64.DefinedC
import AsIf.Math64.Source.Sinpi
import AsIf.Math64.Defined.TrigTurn

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/sinpi.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def as_if_sinpi_cr_defined (fuel : Nat) (x : W64) : Bool :=
  let w : W64 := x
  let u : W64 := (w &&& 0x7fffffffffffffff#64)
  cond (BitVec.ule 0x7ff0000000000000#64 u)
      (true)
      ((asif_m64_half_turns_defined u) &&
      let t : Sturn := (asif_m64_half_turns u)
      cond (deq t.f 0x0000000000000000#64)
          (true)
          (let sign : W64 := (((w ^^^ t.f) ^^^ (t.odd <<< 63)) &&& 0x8000000000000000#64)
          let g : W64 := (dabs t.f)
          (cond (dlt g 0x3c30000000000000#64) ((asif_m64_sinpi_tiny_defined g)) ((asif_m64_sinpi_guess_defined 0#32 g))) &&
          let r : Sguess := (cond (dlt g 0x3c30000000000000#64) (asif_m64_sinpi_tiny g) (asif_m64_sinpi_guess 0#32 g))
          cond (r.sure != 0#32)
              (true)
              ((asif_m64_sinpi_near_defined fuel 0#32 g r.c))))

end AsIf.Math64
