import AsIf.MathCore.TanpiGrid
import AsIf.MathCore.TanpiPoint

/-! The kernel runs the arithmetic on the exceptions of tiles 60 to 66. -/

namespace AsIf.Tanpi

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem points10 (i : Nat) (h : i < 7) : pointsOk (tile (60+i)) = true := by
  rcases i with _ | i
  · exact split_points 21 (by decide +kernel) (by decide +kernel)
  iterate 1 (rcases i with _ | i; · decide +kernel)
  rcases i with _ | i
  · exact split_points 22 (by decide +kernel) (by decide +kernel)
  rcases i with _ | i
  · exact split_points 21 (by decide +kernel) (by decide +kernel)
  iterate 1 (rcases i with _ | i; · decide +kernel)
  rcases i with _ | i
  · exact split_points 23 (by decide +kernel) (by decide +kernel)
  rcases i with _ | i
  · exact split_points 21 (by decide +kernel) (by decide +kernel)
  omega

end AsIf.Tanpi
