import AsIf.Float.CbrtNear

/-! Parts 6 to 7 of the significands for exponent residue 0. See `CbrtCases`. -/

namespace AsIf.CbrtUnit

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gaps0_6 : gaps 0 6 93246533657222731107896020 near0 = true := by
  decide +kernel
theorem errors0_6 : errors 0 6 = true := by decide +kernel
theorem points0_6 : points 0 6 near0 = true := by decide +kernel

theorem gaps0_7 : gaps 0 7 95415239640940671147333721 near0 = true := by
  decide +kernel
theorem errors0_7 : errors 0 7 = true := by decide +kernel
theorem points0_7 : points 0 7 near0 = true := by decide +kernel

end AsIf.CbrtUnit
