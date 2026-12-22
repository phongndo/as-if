import AsIf.MathCore.TanpiGrid
import AsIf.MathCore.TanpiNear

/-! The errors, the margin and the binade of every tile. -/

namespace AsIf.Tanpi

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem shape_check (i : Nat) (h : i < 127) : ((tile i).shape && (tile i).ranges) = true := by
  iterate 127 (rcases i with _ | i; · decide +kernel)
  omega

theorem good (i : Nat) (h : i < 127) : Good (tile i) := by
  have := shape_check i h
  rw [Bool.and_eq_true] at this
  exact good_of this.1 this.2

end AsIf.Tanpi
