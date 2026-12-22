import AsIf.MathCore.ExpGridRuns
import AsIf.MathCore.ExpMain

/-! The skipped inputs of `expf`, part 1. -/

namespace AsIf.Exp
open AsIf.Exp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem p6_at0 : p6.points 0 54 = true := by decide +kernel
theorem p6_at1 : p6.points 54 55 = true := by decide +kernel
theorem p6_at2 : p6.points 109 54 = true := by decide +kernel
theorem p6_at3 : p6.points 163 55 = true := by decide +kernel
theorem p6_to1 : p6.points 0 109 = true :=
  pointRange_join p6_at0 p6_at1 rfl (by decide +kernel)
theorem p6_to2 : p6.points 0 163 = true :=
  pointRange_join p6_to1 p6_at2 rfl (by decide +kernel)
theorem p6_points : p6.points 0 p6.skip.length = true :=
  pointRange_join p6_to2 p6_at3 rfl (by decide +kernel)
theorem n6_at0 : n6.points 0 57 = true := by decide +kernel

end AsIf.Exp
