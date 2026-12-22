import AsIf.MathCore.TanpiGrid
import AsIf.MathCore.TanpiPoint

/-! The kernel runs the arithmetic on the exceptions of tiles 11 to 16. -/

namespace AsIf.Tanpi

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem points2 (i : Nat) (h : i < 6) : pointsOk (tile (11+i)) = true := by
  iterate 4 (rcases i with _ | i; · decide +kernel)
  rcases i with _ | i
  · exact split_points 27 (by decide +kernel) (by decide +kernel)
  rcases i with _ | i
  · exact split_points 20 (by decide +kernel) (by decide +kernel)
  omega

end AsIf.Tanpi
