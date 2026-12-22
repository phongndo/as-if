import AsIf.MathCore.TanpiGrid
import AsIf.MathCore.TanpiPoint

/-! The kernel runs the arithmetic on the exceptions of tiles 0 to 10. -/

namespace AsIf.Tanpi

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem points1 (i : Nat) (h : i < 11) : pointsOk (tile (0+i)) = true := by
  iterate 11 (rcases i with _ | i; · decide +kernel)
  omega

end AsIf.Tanpi
