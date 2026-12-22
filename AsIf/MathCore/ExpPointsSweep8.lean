import AsIf.MathCore.ExpGridRuns
import AsIf.MathCore.ExpMain
import AsIf.MathCore.ExpPointsSweep7

/-! The skipped inputs of `expf`, part 8. -/

namespace AsIf.Exp
open AsIf.Exp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem nm3_points : nm3.points 0 nm3.skip.length = true := by decide +kernel
theorem pm4_points : pm4.points 0 pm4.skip.length = true := by decide +kernel
theorem nm4_points : nm4.points 0 nm4.skip.length = true := by decide +kernel
theorem pm5_points : pm5.points 0 pm5.skip.length = true := by decide +kernel
theorem nm5_points : nm5.points 0 nm5.skip.length = true := by decide +kernel
theorem pm6_points : pm6.points 0 pm6.skip.length = true := by decide +kernel
theorem nm6_points : nm6.points 0 nm6.skip.length = true := by decide +kernel
theorem pm7_points : pm7.points 0 pm7.skip.length = true := by decide +kernel
theorem nm7_points : nm7.points 0 nm7.skip.length = true := by decide +kernel
theorem pm8_points : pm8.points 0 pm8.skip.length = true := by decide +kernel
theorem nm8_points : nm8.points 0 nm8.skip.length = true := by decide +kernel
theorem pm9_points : pm9.points 0 pm9.skip.length = true := by decide +kernel
theorem nm9_points : nm9.points 0 nm9.skip.length = true := by decide +kernel
theorem pm10_points : pm10.points 0 pm10.skip.length = true := by decide +kernel
theorem nm10_points : nm10.points 0 nm10.skip.length = true := by decide +kernel
theorem pm11_points : pm11.points 0 pm11.skip.length = true := by decide +kernel

end AsIf.Exp
