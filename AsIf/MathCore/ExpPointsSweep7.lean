import AsIf.MathCore.ExpGridRuns
import AsIf.MathCore.ExpMain
import AsIf.MathCore.ExpPointsSweep6

/-! The skipped inputs of `expf`, part 7. -/

namespace AsIf.Exp
open AsIf.Exp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem n1_points : n1.points 0 n1.skip.length = true := by decide +kernel
theorem p0_points : p0.points 0 p0.skip.length = true := by decide +kernel
theorem n0_points : n0.points 0 n0.skip.length = true := by decide +kernel
theorem pm1_points : pm1.points 0 pm1.skip.length = true := by decide +kernel
theorem nm1_points : nm1.points 0 nm1.skip.length = true := by decide +kernel
theorem pm2_points : pm2.points 0 pm2.skip.length = true := by decide +kernel
theorem nm2_points : nm2.points 0 nm2.skip.length = true := by decide +kernel
theorem pm3_points : pm3.points 0 pm3.skip.length = true := by decide +kernel

end AsIf.Exp
