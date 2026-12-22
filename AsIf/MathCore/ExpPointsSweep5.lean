import AsIf.MathCore.ExpGridRuns
import AsIf.MathCore.ExpMain
import AsIf.MathCore.ExpPointsSweep4

/-! The skipped inputs of `expf`, part 5. -/

namespace AsIf.Exp
open AsIf.Exp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem p4_at2 : p4.points 98 50 = true := by decide +kernel
theorem p4_to1 : p4.points 0 98 = true :=
  pointRange_join p4_at0 p4_at1 rfl (by decide +kernel)
theorem p4_points : p4.points 0 p4.skip.length = true :=
  pointRange_join p4_to1 p4_at2 rfl (by decide +kernel)
theorem n4_at0 : n4.points 0 47 = true := by decide +kernel
theorem n4_at1 : n4.points 47 48 = true := by decide +kernel
theorem n4_at2 : n4.points 95 48 = true := by decide +kernel
theorem n4_to1 : n4.points 0 95 = true :=
  pointRange_join n4_at0 n4_at1 rfl (by decide +kernel)
theorem n4_points : n4.points 0 n4.skip.length = true :=
  pointRange_join n4_to1 n4_at2 rfl (by decide +kernel)
theorem p3_at0 : p3.points 0 41 = true := by decide +kernel
theorem p3_at1 : p3.points 41 42 = true := by decide +kernel
theorem p3_points : p3.points 0 p3.skip.length = true :=
  pointRange_join p3_at0 p3_at1 rfl (by decide +kernel)

end AsIf.Exp
