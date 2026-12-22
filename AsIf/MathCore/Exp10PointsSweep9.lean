import AsIf.MathCore.Exp10Runs
import AsIf.MathCore.Exp10Main
import AsIf.MathCore.Exp10PointsSweep8

/-! The skipped inputs of `exp10f`, part 9. -/

namespace AsIf.Exp10
open AsIf.Exp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem nm11_points : points nm11 0 nm11.skip.length = true := by decide +kernel
theorem pm12_points : points pm12 0 pm12.skip.length = true := by decide +kernel
theorem nm12_points : points nm12 0 nm12.skip.length = true := by decide +kernel
theorem pm13_points : points pm13 0 pm13.skip.length = true := by decide +kernel
theorem nm13_points : points nm13 0 nm13.skip.length = true := by decide +kernel
theorem pm14_points : points pm14 0 pm14.skip.length = true := by decide +kernel
theorem nm14_points : points nm14 0 nm14.skip.length = true := by decide +kernel
theorem pm15_points : points pm15 0 pm15.skip.length = true := by decide +kernel
theorem nm15_points : points nm15 0 nm15.skip.length = true := by decide +kernel
theorem pm16_points : points pm16 0 pm16.skip.length = true := by decide +kernel
theorem nm16_points : points nm16 0 nm16.skip.length = true := by decide +kernel
theorem pm17_points : points pm17 0 pm17.skip.length = true := by decide +kernel
theorem nm17_points : points nm17 0 nm17.skip.length = true := by decide +kernel
theorem pm18_points : points pm18 0 pm18.skip.length = true := by decide +kernel

end AsIf.Exp10
