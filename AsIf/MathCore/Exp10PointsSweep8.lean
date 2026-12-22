import AsIf.MathCore.Exp10Runs
import AsIf.MathCore.Exp10Main
import AsIf.MathCore.Exp10PointsSweep7

/-! The skipped inputs of `exp10f`, part 8. -/

namespace AsIf.Exp10
open AsIf.Exp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem nm3_points : points nm3 0 nm3.skip.length = true := by decide +kernel
theorem pm4_points : points pm4 0 pm4.skip.length = true := by decide +kernel
theorem nm4_points : points nm4 0 nm4.skip.length = true := by decide +kernel
theorem pm5_points : points pm5 0 pm5.skip.length = true := by decide +kernel
theorem nm5_points : points nm5 0 nm5.skip.length = true := by decide +kernel
theorem pm6_points : points pm6 0 pm6.skip.length = true := by decide +kernel
theorem nm6_points : points nm6 0 nm6.skip.length = true := by decide +kernel
theorem pm7_points : points pm7 0 pm7.skip.length = true := by decide +kernel
theorem nm7_points : points nm7 0 nm7.skip.length = true := by decide +kernel
theorem pm8_points : points pm8 0 pm8.skip.length = true := by decide +kernel
theorem nm8_points : points nm8 0 nm8.skip.length = true := by decide +kernel
theorem pm9_points : points pm9 0 pm9.skip.length = true := by decide +kernel
theorem nm9_points : points nm9 0 nm9.skip.length = true := by decide +kernel
theorem pm10_points : points pm10 0 pm10.skip.length = true := by decide +kernel
theorem nm10_points : points nm10 0 nm10.skip.length = true := by decide +kernel
theorem pm11_points : points pm11 0 pm11.skip.length = true := by decide +kernel

end AsIf.Exp10
