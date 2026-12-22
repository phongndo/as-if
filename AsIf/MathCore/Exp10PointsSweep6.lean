import AsIf.MathCore.Exp10Runs
import AsIf.MathCore.Exp10Main
import AsIf.MathCore.Exp10PointsSweep5

/-! The skipped inputs of `exp10f`, part 6. -/

namespace AsIf.Exp10
open AsIf.Exp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem n2_at1 : points n2 41 41 = true := by decide +kernel
theorem n2_points : points n2 0 n2.skip.length = true :=
  pointRange_join n2_at0 n2_at1 rfl (by decide +kernel)
theorem p1_at0 : points p1 0 39 = true := by decide +kernel
theorem p1_at1 : points p1 39 39 = true := by decide +kernel
theorem p1_points : points p1 0 p1.skip.length = true :=
  pointRange_join p1_at0 p1_at1 rfl (by decide +kernel)
theorem n1_at0 : points n1 0 34 = true := by decide +kernel
theorem n1_at1 : points n1 34 34 = true := by decide +kernel
theorem n1_points : points n1 0 n1.skip.length = true :=
  pointRange_join n1_at0 n1_at1 rfl (by decide +kernel)
theorem p0_points : points p0 0 p0.skip.length = true := by decide +kernel
theorem n0_at0 : points n0 0 32 = true := by decide +kernel

end AsIf.Exp10
