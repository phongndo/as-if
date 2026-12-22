import AsIf.MathCore.Exp10Runs

/-! Sweeps of `exp10f`, part 2. -/

namespace AsIf.Exp10
open AsIf.Exp (Run)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem p4_0 : p4.part 0 340 = true := by decide +kernel
theorem p4_1 : p4.part 340 340 = true := by decide +kernel
theorem p4_2 : p4.part 680 341 = true := by decide +kernel
theorem p4_3 : p4.part 1021 340 = true := by decide +kernel
theorem p4_4 : p4.part 1361 341 = true := by decide +kernel
theorem p4_01 : p4.part 0 680 = true := Run.join p4_0 p4_1 rfl rfl
theorem p4_02 : p4.part 0 1021 = true := Run.join p4_01 p4_2 rfl rfl
theorem p4_03 : p4.part 0 1361 = true := Run.join p4_02 p4_3 rfl rfl
theorem p4_04 : p4.part 0 1702 = true := Run.join p4_03 p4_4 rfl rfl
theorem p4_clear : p4.part 0 p4.count = true := p4_04

theorem n4_0 : n4.part 0 340 = true := by decide +kernel
theorem n4_1 : n4.part 340 340 = true := by decide +kernel
theorem n4_2 : n4.part 680 341 = true := by decide +kernel
theorem n4_3 : n4.part 1021 340 = true := by decide +kernel
theorem n4_4 : n4.part 1361 341 = true := by decide +kernel
theorem n4_01 : n4.part 0 680 = true := Run.join n4_0 n4_1 rfl rfl
theorem n4_02 : n4.part 0 1021 = true := Run.join n4_01 n4_2 rfl rfl
theorem n4_03 : n4.part 0 1361 = true := Run.join n4_02 n4_3 rfl rfl
theorem n4_04 : n4.part 0 1702 = true := Run.join n4_03 n4_4 rfl rfl
theorem n4_clear : n4.part 0 n4.count = true := n4_04

end AsIf.Exp10
