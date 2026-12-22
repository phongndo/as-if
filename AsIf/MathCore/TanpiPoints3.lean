import AsIf.MathCore.TanpiGrid
import AsIf.MathCore.TanpiPoint

/-! The kernel runs the arithmetic on the exceptions of tiles 17 to 21. -/

namespace AsIf.Tanpi

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem points3 (i : Nat) (h : i < 5) : pointsOk (tile (17+i)) = true := by
  rcases i with _ | i
  · exact split_points 24 (by decide +kernel) (by decide +kernel)
  rcases i with _ | i
  · exact split_points 27 (by decide +kernel) (by decide +kernel)
  iterate 1 (rcases i with _ | i; · decide +kernel)
  rcases i with _ | i
  · exact split_points 36 (by decide +kernel) (by decide +kernel)
  rcases i with _ | i
  · exact split_points 22 (by decide +kernel) (by decide +kernel)
  omega

end AsIf.Tanpi
