import AsIf.Math64.Source.Base
import AsIf.Math64.Source.Cbrt
import AsIf.Math64.Source.ExpCore
import AsIf.Math64.Source.Fmaf
import AsIf.Math64.Source.Fmodf
import AsIf.Math64.Source.Hypotf
import AsIf.Math64.Source.Limbs
import AsIf.Math64.Source.LnSide
import AsIf.Math64.Source.LogCore
import AsIf.Math64.Source.PowfNear
import AsIf.Math64.Source.Round
import AsIf.Math64.Source.Rsqrt
import AsIf.Math64.Source.TrigSide
import AsIf.Math64.Source.Wide

/-! Written by `tests/oracle/lean_core64.py`. Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

/-- The name of each public function, its argument types and result type (`f` or `d`), and
its value on words, with a number of steps for its loops. -/
def table : List (String × String × (Nat → List W64 → Option W64)) := [
  ("as_if_cbrt_cr", "dd", fun n w => some ((as_if_cbrt_cr w[0]!))),
  ("as_if_fmaf_cr", "ffff", fun n w => some ((as_if_fmaf_cr (w[0]!.setWidth 32) (w[1]!.setWidth 32) (w[2]!.setWidth 32)).setWidth 64)),
  ("as_if_fmodf_cr", "fff", fun n w => some ((as_if_fmodf_cr (w[0]!.setWidth 32) (w[1]!.setWidth 32)).setWidth 64)),
  ("as_if_hypotf_cr", "fff", fun n w => some ((as_if_hypotf_cr (w[0]!.setWidth 32) (w[1]!.setWidth 32)).setWidth 64)),
  ("as_if_rsqrt_cr", "dd", fun n w => some ((as_if_rsqrt_cr w[0]!)))]

end AsIf.Math64
