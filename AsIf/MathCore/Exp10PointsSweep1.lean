import AsIf.MathCore.Exp10Runs
import AsIf.MathCore.Exp10Main

/-! The skipped inputs of `exp10f`, part 1. -/

namespace AsIf.Exp10
open AsIf.Exp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem p5_at0 : points p5 0 56 = true := by decide +kernel
theorem p5_at1 : points p5 56 56 = true := by decide +kernel
theorem p5_points : points p5 0 p5.skip.length = true :=
  pointRange_join p5_at0 p5_at1 rfl (by decide +kernel)
theorem n5_at0 : points n5 0 40 = true := by decide +kernel
theorem n5_at1 : points n5 40 41 = true := by decide +kernel
theorem n5_at2 : points n5 81 41 = true := by decide +kernel
theorem n5_to1 : points n5 0 81 = true :=
  pointRange_join n5_at0 n5_at1 rfl (by decide +kernel)
theorem n5_points : points n5 0 n5.skip.length = true :=
  pointRange_join n5_to1 n5_at2 rfl (by decide +kernel)

end AsIf.Exp10
