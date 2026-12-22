import AsIf.MathCore.TanpiGrid
import AsIf.MathCore.TanpiPoint

/-! The kernel runs the arithmetic on the exceptions of tiles 48 to 53. -/

namespace AsIf.Tanpi

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem points8 (i : Nat) (h : i < 6) : pointsOk (tile (48+i)) = true := by
  iterate 2 (rcases i with _ | i; · decide +kernel)
  rcases i with _ | i
  · exact split_points 24 (by decide +kernel) (by decide +kernel)
  rcases i with _ | i
  · exact split_points 19 (by decide +kernel) (by decide +kernel)
  iterate 1 (rcases i with _ | i; · decide +kernel)
  rcases i with _ | i
  · exact split_points 32 (by decide +kernel) (by decide +kernel)
  omega

end AsIf.Tanpi
