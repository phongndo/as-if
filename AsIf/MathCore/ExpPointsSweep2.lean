import AsIf.MathCore.ExpGridRuns
import AsIf.MathCore.ExpMain
import AsIf.MathCore.ExpPointsSweep1

/-! The skipped inputs of `expf`, part 2. -/

namespace AsIf.Exp
open AsIf.Exp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem n6_at1 : n6.points 57 57 = true := by decide +kernel
theorem n6_at2 : n6.points 114 57 = true := by decide +kernel
theorem n6_at3 : n6.points 171 58 = true := by decide +kernel
theorem n6_to1 : n6.points 0 114 = true :=
  pointRange_join n6_at0 n6_at1 rfl (by decide +kernel)
theorem n6_to2 : n6.points 0 171 = true :=
  pointRange_join n6_to1 n6_at2 rfl (by decide +kernel)
theorem n6_points : n6.points 0 n6.skip.length = true :=
  pointRange_join n6_to2 n6_at3 rfl (by decide +kernel)
theorem p5_at0 : p5.points 0 54 = true := by decide +kernel
theorem p5_at1 : p5.points 54 54 = true := by decide +kernel

end AsIf.Exp
