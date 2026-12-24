import AsIf.Math64.DefinedC
import AsIf.Math64.Source.Cospi
import AsIf.Math64.Defined.TrigTurn

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/cospi.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def as_if_cospi_cr_defined (fuel : Nat) (x : W64) : Bool :=
  let u : W64 := (x &&& 0x7fffffffffffffff#64)
  cond (BitVec.ule 0x7ff0000000000000#64 u)
      (true)
      ((asif_m64_half_turns_defined u) &&
      let t : Sturn := (asif_m64_half_turns u)
      let g : W64 := (dabs t.f)
      let sign : W64 := (t.odd <<< 63)
      cond (dlt g 0x3e20000000000000#64)
          (true)
          ((asif_m64_sinpi_guess_defined 1#32 g) &&
          let r : Sguess := (asif_m64_sinpi_guess 1#32 g)
          cond (r.sure != 0#32)
              (true)
              ((asif_m64_sinpi_near_defined fuel 1#32 g r.c))))

end AsIf.Math64
