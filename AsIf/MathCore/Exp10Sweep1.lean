import AsIf.MathCore.Exp10Runs

/-! Sweeps of `exp10f`, part 1. -/

namespace AsIf.Exp10
open AsIf.Exp (Run)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem p5_0 : p5.part 0 347 = true := by decide +kernel
theorem p5_1 : p5.part 347 348 = true := by decide +kernel
theorem p5_01 : p5.part 0 695 = true := Run.join p5_0 p5_1 rfl rfl
theorem p5_clear : p5.part 0 p5.count = true := p5_01

theorem n5_0 : n5.part 0 349 = true := by decide +kernel
theorem n5_1 : n5.part 349 350 = true := by decide +kernel
theorem n5_2 : n5.part 699 350 = true := by decide +kernel
theorem n5_3 : n5.part 1049 350 = true := by decide +kernel
theorem n5_01 : n5.part 0 699 = true := Run.join n5_0 n5_1 rfl rfl
theorem n5_02 : n5.part 0 1049 = true := Run.join n5_01 n5_2 rfl rfl
theorem n5_03 : n5.part 0 1399 = true := Run.join n5_02 n5_3 rfl rfl
theorem n5_clear : n5.part 0 n5.count = true := n5_03

end AsIf.Exp10
