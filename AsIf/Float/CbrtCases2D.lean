import AsIf.Float.CbrtNear

/-! Parts 6 to 7 of the significands for exponent residue 2. See `CbrtCases`. -/

namespace AsIf.CbrtUnit

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gaps2_6 : gaps 2 6 148019645619863482011104827 near2 = true := by
  decide +kernel
theorem errors2_6 : errors 2 6 = true := by decide +kernel
theorem points2_6 : points 2 6 near2 = true := by decide +kernel

theorem gaps2_7 : gaps 2 7 151462251779827068911589805 near2 = true := by
  decide +kernel
theorem errors2_7 : errors 2 7 = true := by decide +kernel
theorem points2_7 : points 2 7 near2 = true := by decide +kernel

end AsIf.CbrtUnit
