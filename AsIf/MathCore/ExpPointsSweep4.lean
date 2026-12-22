import AsIf.MathCore.ExpGridRuns
import AsIf.MathCore.ExpMain
import AsIf.MathCore.ExpPointsSweep3

/-! The skipped inputs of `expf`, part 4. -/

namespace AsIf.Exp
open AsIf.Exp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem n5_at2 : n5.points 112 56 = true := by decide +kernel
theorem n5_at3 : n5.points 168 56 = true := by decide +kernel
theorem n5_at4 : n5.points 224 57 = true := by decide +kernel
theorem n5_to1 : n5.points 0 112 = true :=
  pointRange_join n5_at0 n5_at1 rfl (by decide +kernel)
theorem n5_to2 : n5.points 0 168 = true :=
  pointRange_join n5_to1 n5_at2 rfl (by decide +kernel)
theorem n5_to3 : n5.points 0 224 = true :=
  pointRange_join n5_to2 n5_at3 rfl (by decide +kernel)
theorem n5_points : n5.points 0 n5.skip.length = true :=
  pointRange_join n5_to3 n5_at4 rfl (by decide +kernel)
theorem p4_at0 : p4.points 0 49 = true := by decide +kernel
theorem p4_at1 : p4.points 49 49 = true := by decide +kernel

end AsIf.Exp
