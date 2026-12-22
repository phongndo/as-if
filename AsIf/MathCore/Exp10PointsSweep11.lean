import AsIf.MathCore.Exp10Runs
import AsIf.MathCore.Exp10Main
import AsIf.MathCore.Exp10PointsSweep10

/-! The skipped inputs of `exp10f`, part 11. -/

namespace AsIf.Exp10
open AsIf.Exp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem pm26_points : points pm26 0 pm26.skip.length = true := by decide +kernel
theorem nm26_points : points nm26 0 nm26.skip.length = true := by decide +kernel
theorem pm27_points : points pm27 0 pm27.skip.length = true := by decide +kernel
theorem nm27_at0 : points nm27 0 43 = true := by decide +kernel
theorem nm27_at1 : points nm27 43 44 = true := by decide +kernel
theorem nm27_points : points nm27 0 nm27.skip.length = true :=
  pointRange_join nm27_at0 nm27_at1 rfl (by decide +kernel)

end AsIf.Exp10
