import AsIf.MathCore.Exp10Runs
import AsIf.MathCore.Exp10Main
import AsIf.MathCore.Exp10PointsSweep1

/-! The skipped inputs of `exp10f`, part 2. -/

namespace AsIf.Exp10
open AsIf.Exp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem p4_at0 : points p4 0 57 = true := by decide +kernel
theorem p4_at1 : points p4 57 57 = true := by decide +kernel
theorem p4_at2 : points p4 114 57 = true := by decide +kernel
theorem p4_at3 : points p4 171 57 = true := by decide +kernel

end AsIf.Exp10
