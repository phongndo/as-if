import AsIf.MathCore.Exp10Runs

/-! Sweeps of `exp10f`, part 3. -/

namespace AsIf.Exp10
open AsIf.Exp (Run)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem p3_0 : p3.part 0 170 = true := by decide +kernel
theorem p3_1 : p3.part 170 170 = true := by decide +kernel
theorem p3_2 : p3.part 340 170 = true := by decide +kernel
theorem p3_3 : p3.part 510 170 = true := by decide +kernel
theorem p3_4 : p3.part 680 171 = true := by decide +kernel
theorem p3_01 : p3.part 0 340 = true := Run.join p3_0 p3_1 rfl rfl
theorem p3_02 : p3.part 0 510 = true := Run.join p3_01 p3_2 rfl rfl
theorem p3_03 : p3.part 0 680 = true := Run.join p3_02 p3_3 rfl rfl
theorem p3_04 : p3.part 0 851 = true := Run.join p3_03 p3_4 rfl rfl
theorem p3_clear : p3.part 0 p3.count = true := p3_04

theorem n3_0 : n3.part 0 170 = true := by decide +kernel
theorem n3_1 : n3.part 170 170 = true := by decide +kernel
theorem n3_2 : n3.part 340 170 = true := by decide +kernel
theorem n3_3 : n3.part 510 170 = true := by decide +kernel
theorem n3_4 : n3.part 680 171 = true := by decide +kernel
theorem n3_01 : n3.part 0 340 = true := Run.join n3_0 n3_1 rfl rfl
theorem n3_02 : n3.part 0 510 = true := Run.join n3_01 n3_2 rfl rfl
theorem n3_03 : n3.part 0 680 = true := Run.join n3_02 n3_3 rfl rfl
theorem n3_04 : n3.part 0 851 = true := Run.join n3_03 n3_4 rfl rfl
theorem n3_clear : n3.part 0 n3.count = true := n3_04

end AsIf.Exp10
