import AsIf.Math64.C
import AsIf.Math64.Source.Dd
import AsIf.Math64.Source.DdRound
import AsIf.Math64.Source.TanSide
import AsIf.Math64.Source.TrigCore

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/tan_core.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def asif_m64_tan_guess (x : W64) (y : W64) (j : W) : Sguess :=
  let s : Sdd := (asif_m64_dd_norm (asif_m64_sine_core x y j))
  let c : Sdd := (asif_m64_dd_norm (asif_m64_sine_core (dneg x) (dneg y) (256#32 - j)))
  (asif_m64_dd_near (asif_m64_dd_div s c) 65#32)

end AsIf.Math64
