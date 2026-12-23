import AsIf.Float.CbrtNear

/-! Parts 0 to 1 of the significands for exponent residue 2. See `CbrtCases`. -/

namespace AsIf.CbrtUnit

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gaps2_0 : gaps 2 0 122839194392376182713953708 near2 = true := by
  decide +kernel
theorem errors2_0 : errors 2 0 = true := by decide +kernel
theorem points2_0 : points 2 0 near2 = true := by decide +kernel

theorem gaps2_1 : gaps 2 1 127755601195253414187798928 near2 = true := by
  decide +kernel
theorem errors2_1 : errors 2 1 = true := by decide +kernel
theorem points2_1 : points 2 1 near2 = true := by decide +kernel

end AsIf.CbrtUnit
