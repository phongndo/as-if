import AsIf.MathCore.ExpGridRuns
import AsIf.MathCore.ExpMain
import AsIf.MathCore.ExpPointsSweep5

/-! The skipped inputs of `expf`, part 6. -/

namespace AsIf.Exp
open AsIf.Exp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem n3_at0 : n3.points 0 46 = true := by decide +kernel
theorem n3_at1 : n3.points 46 46 = true := by decide +kernel
theorem n3_points : n3.points 0 n3.skip.length = true :=
  pointRange_join n3_at0 n3_at1 rfl (by decide +kernel)
theorem p2_at0 : p2.points 0 30 = true := by decide +kernel
theorem p2_at1 : p2.points 30 31 = true := by decide +kernel
theorem p2_points : p2.points 0 p2.skip.length = true :=
  pointRange_join p2_at0 p2_at1 rfl (by decide +kernel)
theorem n2_points : n2.points 0 n2.skip.length = true := by decide +kernel
theorem p1_points : p1.points 0 p1.skip.length = true := by decide +kernel

end AsIf.Exp
