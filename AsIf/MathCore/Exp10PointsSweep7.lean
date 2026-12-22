import AsIf.MathCore.Exp10Runs
import AsIf.MathCore.Exp10Main
import AsIf.MathCore.Exp10PointsSweep6

/-! The skipped inputs of `exp10f`, part 7. -/

namespace AsIf.Exp10
open AsIf.Exp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem n0_at1 : points n0 32 32 = true := by decide +kernel
theorem n0_points : points n0 0 n0.skip.length = true :=
  pointRange_join n0_at0 n0_at1 rfl (by decide +kernel)
theorem pm1_points : points pm1 0 pm1.skip.length = true := by decide +kernel
theorem nm1_points : points nm1 0 nm1.skip.length = true := by decide +kernel
theorem pm2_points : points pm2 0 pm2.skip.length = true := by decide +kernel
theorem nm2_points : points nm2 0 nm2.skip.length = true := by decide +kernel
theorem pm3_points : points pm3 0 pm3.skip.length = true := by decide +kernel

end AsIf.Exp10
