import AsIf.Float.CbrtNear

/-! Parts 2 to 3 of the significands for exponent residue 0. See `CbrtCases`. -/

namespace AsIf.CbrtUnit

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gaps0_2 : gaps 0 2 83356506036590055285803511 near0 = true := by
  decide +kernel
theorem errors0_2 : errors 0 2 = true := by decide +kernel
theorem points0_2 : points 0 2 near0 = true := by decide +kernel

theorem gaps0_3 : gaps 0 3 86046245509269378301305788 near0 = true := by
  decide +kernel
theorem errors0_3 : errors 0 3 = true := by decide +kernel
theorem points0_3 : points 0 3 near0 = true := by decide +kernel

end AsIf.CbrtUnit
