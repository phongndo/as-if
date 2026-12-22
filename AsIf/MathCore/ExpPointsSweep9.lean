import AsIf.MathCore.ExpGridRuns
import AsIf.MathCore.ExpMain
import AsIf.MathCore.ExpPointsSweep8

/-! The skipped inputs of `expf`, part 9. -/

namespace AsIf.Exp
open AsIf.Exp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem nm11_points : nm11.points 0 nm11.skip.length = true := by decide +kernel
theorem pm12_points : pm12.points 0 pm12.skip.length = true := by decide +kernel
theorem nm12_points : nm12.points 0 nm12.skip.length = true := by decide +kernel
theorem pm13_points : pm13.points 0 pm13.skip.length = true := by decide +kernel
theorem nm13_points : nm13.points 0 nm13.skip.length = true := by decide +kernel
theorem pm14_points : pm14.points 0 pm14.skip.length = true := by decide +kernel
theorem nm14_points : nm14.points 0 nm14.skip.length = true := by decide +kernel
theorem pm15_points : pm15.points 0 pm15.skip.length = true := by decide +kernel
theorem nm15_points : nm15.points 0 nm15.skip.length = true := by decide +kernel
theorem pm16_points : pm16.points 0 pm16.skip.length = true := by decide +kernel
theorem nm16_points : nm16.points 0 nm16.skip.length = true := by decide +kernel
theorem pm17_points : pm17.points 0 pm17.skip.length = true := by decide +kernel
theorem nm17_points : nm17.points 0 nm17.skip.length = true := by decide +kernel
theorem pm18_points : pm18.points 0 pm18.skip.length = true := by decide +kernel
theorem nm18_points : nm18.points 0 nm18.skip.length = true := by decide +kernel

end AsIf.Exp
