import AsIf.MathCore.ExpGridRuns
import AsIf.MathCore.ExpMain
import AsIf.MathCore.ExpPointsSweep9

/-! The skipped inputs of `expf`, part 10. -/

namespace AsIf.Exp
open AsIf.Exp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem pm19_points : pm19.points 0 pm19.skip.length = true := by decide +kernel
theorem nm19_points : nm19.points 0 nm19.skip.length = true := by decide +kernel
theorem pm20_points : pm20.points 0 pm20.skip.length = true := by decide +kernel
theorem nm20_points : nm20.points 0 nm20.skip.length = true := by decide +kernel
theorem pm21_points : pm21.points 0 pm21.skip.length = true := by decide +kernel
theorem nm21_points : nm21.points 0 nm21.skip.length = true := by decide +kernel
theorem pm22_points : pm22.points 0 pm22.skip.length = true := by decide +kernel
theorem nm22_points : nm22.points 0 nm22.skip.length = true := by decide +kernel
theorem pm23_points : pm23.points 0 pm23.skip.length = true := by decide +kernel
theorem nm23_points : nm23.points 0 nm23.skip.length = true := by decide +kernel
theorem pm24_points : pm24.points 0 pm24.skip.length = true := by decide +kernel
theorem nm24_points : nm24.points 0 nm24.skip.length = true := by decide +kernel
theorem pm25_points : pm25.points 0 pm25.skip.length = true := by decide +kernel
theorem nm25_points : nm25.points 0 nm25.skip.length = true := by decide +kernel

end AsIf.Exp
