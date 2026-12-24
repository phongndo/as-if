import AsIf.Math64.DefinedC
import AsIf.Math64.Source.ExpCore
import AsIf.Math64.Defined.Base

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/exp_core.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_exp_core_defined (rh : W64) (rl : W64) (j : W) : Bool :=
  (Nat.blt j.toNat 128) &&
  let th : W64 := (get (get ASIF_M64_EXP2 j) 0#32)
  (Nat.blt j.toNat 128)

end AsIf.Math64
