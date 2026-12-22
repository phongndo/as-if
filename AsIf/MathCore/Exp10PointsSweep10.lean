import AsIf.MathCore.Exp10Runs
import AsIf.MathCore.Exp10Main
import AsIf.MathCore.Exp10PointsSweep9

/-! The skipped inputs of `exp10f`, part 10. -/

namespace AsIf.Exp10
open AsIf.Exp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem nm18_points : points nm18 0 nm18.skip.length = true := by decide +kernel
theorem pm19_points : points pm19 0 pm19.skip.length = true := by decide +kernel
theorem nm19_points : points nm19 0 nm19.skip.length = true := by decide +kernel
theorem pm20_points : points pm20 0 pm20.skip.length = true := by decide +kernel
theorem nm20_points : points nm20 0 nm20.skip.length = true := by decide +kernel
theorem pm21_points : points pm21 0 pm21.skip.length = true := by decide +kernel
theorem nm21_points : points nm21 0 nm21.skip.length = true := by decide +kernel
theorem pm22_points : points pm22 0 pm22.skip.length = true := by decide +kernel
theorem nm22_points : points nm22 0 nm22.skip.length = true := by decide +kernel
theorem pm23_points : points pm23 0 pm23.skip.length = true := by decide +kernel
theorem nm23_points : points nm23 0 nm23.skip.length = true := by decide +kernel
theorem pm24_points : points pm24 0 pm24.skip.length = true := by decide +kernel
theorem nm24_points : points nm24 0 nm24.skip.length = true := by decide +kernel
theorem pm25_points : points pm25 0 pm25.skip.length = true := by decide +kernel
theorem nm25_points : points nm25 0 nm25.skip.length = true := by decide +kernel

end AsIf.Exp10
