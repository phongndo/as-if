import AsIf.MathCore.Exp10Runs

/-! Sweeps of `exp10f`, part 4. -/

namespace AsIf.Exp10
open AsIf.Exp (Run)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem p2_0 : p2.part 0 85 = true := by decide +kernel
theorem p2_1 : p2.part 85 85 = true := by decide +kernel
theorem p2_2 : p2.part 170 85 = true := by decide +kernel
theorem p2_3 : p2.part 255 85 = true := by decide +kernel
theorem p2_4 : p2.part 340 86 = true := by decide +kernel
theorem p2_01 : p2.part 0 170 = true := Run.join p2_0 p2_1 rfl rfl
theorem p2_02 : p2.part 0 255 = true := Run.join p2_01 p2_2 rfl rfl
theorem p2_03 : p2.part 0 340 = true := Run.join p2_02 p2_3 rfl rfl
theorem p2_04 : p2.part 0 426 = true := Run.join p2_03 p2_4 rfl rfl
theorem p2_clear : p2.part 0 p2.count = true := p2_04

theorem n2_0 : n2.part 0 85 = true := by decide +kernel
theorem n2_1 : n2.part 85 85 = true := by decide +kernel
theorem n2_2 : n2.part 170 85 = true := by decide +kernel
theorem n2_3 : n2.part 255 85 = true := by decide +kernel
theorem n2_4 : n2.part 340 86 = true := by decide +kernel
theorem n2_01 : n2.part 0 170 = true := Run.join n2_0 n2_1 rfl rfl
theorem n2_02 : n2.part 0 255 = true := Run.join n2_01 n2_2 rfl rfl
theorem n2_03 : n2.part 0 340 = true := Run.join n2_02 n2_3 rfl rfl
theorem n2_04 : n2.part 0 426 = true := Run.join n2_03 n2_4 rfl rfl
theorem n2_clear : n2.part 0 n2.count = true := n2_04

theorem p1_0 : p1.part 0 42 = true := by decide +kernel
theorem p1_1 : p1.part 42 43 = true := by decide +kernel
theorem p1_2 : p1.part 85 43 = true := by decide +kernel
theorem p1_3 : p1.part 128 43 = true := by decide +kernel
theorem p1_4 : p1.part 171 43 = true := by decide +kernel
theorem p1_01 : p1.part 0 85 = true := Run.join p1_0 p1_1 rfl rfl
theorem p1_02 : p1.part 0 128 = true := Run.join p1_01 p1_2 rfl rfl
theorem p1_03 : p1.part 0 171 = true := Run.join p1_02 p1_3 rfl rfl
theorem p1_04 : p1.part 0 214 = true := Run.join p1_03 p1_4 rfl rfl
theorem p1_clear : p1.part 0 p1.count = true := p1_04

end AsIf.Exp10
