import AsIf.MathCore.Exp10Runs
import AsIf.MathCore.Exp10Main
import AsIf.MathCore.Exp10PointsSweep4

/-! The skipped inputs of `exp10f`, part 5. -/

namespace AsIf.Exp10
open AsIf.Exp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem n3_at1 : points n3 51 51 = true := by decide +kernel
theorem n3_at2 : points n3 102 52 = true := by decide +kernel
theorem n3_to1 : points n3 0 102 = true :=
  pointRange_join n3_at0 n3_at1 rfl (by decide +kernel)
theorem n3_points : points n3 0 n3.skip.length = true :=
  pointRange_join n3_to1 n3_at2 rfl (by decide +kernel)
theorem p2_at0 : points p2 0 49 = true := by decide +kernel
theorem p2_at1 : points p2 49 50 = true := by decide +kernel
theorem p2_points : points p2 0 p2.skip.length = true :=
  pointRange_join p2_at0 p2_at1 rfl (by decide +kernel)
theorem n2_at0 : points n2 0 41 = true := by decide +kernel

end AsIf.Exp10
