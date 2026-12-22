import AsIf.MathCore.TanpiGrid
import AsIf.MathCore.TanpiPoint

/-! The kernel runs the arithmetic on the exceptions of tiles 54 to 59. -/

namespace AsIf.Tanpi

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem points9 (i : Nat) (h : i < 6) : pointsOk (tile (54+i)) = true := by
  rcases i with _ | i
  · exact split_points 20 (by decide +kernel) (by decide +kernel)
  iterate 1 (rcases i with _ | i; · decide +kernel)
  rcases i with _ | i
  · exact split_points 24 (by decide +kernel) (by decide +kernel)
  rcases i with _ | i
  · exact split_points 19 (by decide +kernel) (by decide +kernel)
  iterate 1 (rcases i with _ | i; · decide +kernel)
  rcases i with _ | i
  · exact split_points 23 (by decide +kernel) (by decide +kernel)
  omega

end AsIf.Tanpi
