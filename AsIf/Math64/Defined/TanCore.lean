import AsIf.Math64.DefinedC
import AsIf.Math64.Source.TanCore
import AsIf.Math64.Defined.Dd
import AsIf.Math64.Defined.DdRound
import AsIf.Math64.Defined.TanSide
import AsIf.Math64.Defined.TrigCore

/-! Written by `tests/oracle/lean_defined64.py` from `kernels/math64/tan_core.h`. Do not edit.
-/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_tan_guess_defined (x : W64) (y : W64) (j : W) : Bool :=
  (asif_m64_sine_core_defined x y j) &&
  let s : Sdd := (asif_m64_dd_norm (asif_m64_sine_core x y j))
  (asif_m64_sine_core_defined (dneg x) (dneg y) (256#32 - j)) &&
  let c : Sdd := (asif_m64_dd_norm (asif_m64_sine_core (dneg x) (dneg y) (256#32 - j)))
  (asif_m64_dd_near_defined (asif_m64_dd_div s c) 65#32)

end AsIf.Math64
