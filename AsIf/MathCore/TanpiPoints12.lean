import AsIf.MathCore.TanpiGrid
import AsIf.MathCore.TanpiPoint

/-! The kernel runs the arithmetic on the exceptions of tiles 73 to 126. -/

namespace AsIf.Tanpi

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem points12 (i : Nat) (h : i < 54) : pointsOk (tile (73+i)) = true := by
  iterate 54 (rcases i with _ | i; · decide +kernel)
  omega

end AsIf.Tanpi
