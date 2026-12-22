import AsIf.MathCore.Exp10Runs
import AsIf.MathCore.Exp10Main
import AsIf.MathCore.Exp10PointsSweep2

/-! The skipped inputs of `exp10f`, part 3. -/

namespace AsIf.Exp10
open AsIf.Exp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem p4_at4 : points p4 228 57 = true := by decide +kernel
theorem p4_to1 : points p4 0 114 = true :=
  pointRange_join p4_at0 p4_at1 rfl (by decide +kernel)
theorem p4_to2 : points p4 0 171 = true :=
  pointRange_join p4_to1 p4_at2 rfl (by decide +kernel)
theorem p4_to3 : points p4 0 228 = true :=
  pointRange_join p4_to2 p4_at3 rfl (by decide +kernel)
theorem p4_points : points p4 0 p4.skip.length = true :=
  pointRange_join p4_to3 p4_at4 rfl (by decide +kernel)
theorem n4_at0 : points n4 0 60 = true := by decide +kernel
theorem n4_at1 : points n4 60 60 = true := by decide +kernel
theorem n4_at2 : points n4 120 60 = true := by decide +kernel

end AsIf.Exp10
