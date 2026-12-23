import AsIf.Float.CbrtNear

/-! Parts 0 to 1 of the significands for exponent residue 1. See `CbrtCases`. -/

namespace AsIf.CbrtUnit

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gaps1_0 : gaps 1 0 97497533200692051158559717 near1 = true := by
  decide +kernel
theorem errors1_0 : errors 1 0 = true := by decide +kernel
theorem points1_0 : points 1 0 near1 = true := by decide +kernel

theorem gaps1_1 : gaps 1 1 101399687866087515933441531 near1 = true := by
  decide +kernel
theorem errors1_1 : errors 1 1 = true := by decide +kernel
theorem points1_1 : points 1 1 near1 = true := by decide +kernel

end AsIf.CbrtUnit
