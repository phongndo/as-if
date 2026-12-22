import AsIf.MathCore.Exp10Runs
import AsIf.MathCore.Exp10Main
import AsIf.MathCore.Exp10PointsSweep3

/-! The skipped inputs of `exp10f`, part 4. -/

namespace AsIf.Exp10
open AsIf.Exp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem n4_at3 : points n4 180 60 = true := by decide +kernel
theorem n4_to1 : points n4 0 120 = true :=
  pointRange_join n4_at0 n4_at1 rfl (by decide +kernel)
theorem n4_to2 : points n4 0 180 = true :=
  pointRange_join n4_to1 n4_at2 rfl (by decide +kernel)
theorem n4_points : points n4 0 n4.skip.length = true :=
  pointRange_join n4_to2 n4_at3 rfl (by decide +kernel)
theorem p3_at0 : points p3 0 54 = true := by decide +kernel
theorem p3_at1 : points p3 54 54 = true := by decide +kernel
theorem p3_at2 : points p3 108 54 = true := by decide +kernel
theorem p3_to1 : points p3 0 108 = true :=
  pointRange_join p3_at0 p3_at1 rfl (by decide +kernel)
theorem p3_points : points p3 0 p3.skip.length = true :=
  pointRange_join p3_to1 p3_at2 rfl (by decide +kernel)
theorem n3_at0 : points n3 0 51 = true := by decide +kernel

end AsIf.Exp10
