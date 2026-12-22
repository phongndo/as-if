import AsIf.MathCore.ExpGridRuns

/-! Sweeps of `expf`, part 4. A theorem covers a few hundred cells, so that its numbers stay below 2 GiB. -/

namespace AsIf.Exp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem n3_0 : n3.part 0 92 = true := by decide +kernel
theorem n3_1 : n3.part 92 93 = true := by decide +kernel
theorem n3_2 : n3.part 185 92 = true := by decide +kernel
theorem n3_3 : n3.part 277 93 = true := by decide +kernel
theorem n3_01 : n3.part 0 185 = true := Run.join n3_0 n3_1 rfl rfl
theorem n3_02 : n3.part 0 277 = true := Run.join n3_01 n3_2 rfl rfl
theorem n3_03 : n3.part 0 370 = true := Run.join n3_02 n3_3 rfl rfl
theorem n3_clear : n3.part 0 n3.count = true := n3_03

theorem p2_0 : p2.part 0 46 = true := by decide +kernel
theorem p2_1 : p2.part 46 47 = true := by decide +kernel
theorem p2_2 : p2.part 93 46 = true := by decide +kernel
theorem p2_3 : p2.part 139 47 = true := by decide +kernel
theorem p2_01 : p2.part 0 93 = true := Run.join p2_0 p2_1 rfl rfl
theorem p2_02 : p2.part 0 139 = true := Run.join p2_01 p2_2 rfl rfl
theorem p2_03 : p2.part 0 186 = true := Run.join p2_02 p2_3 rfl rfl
theorem p2_clear : p2.part 0 p2.count = true := p2_03

theorem n2_0 : n2.part 0 46 = true := by decide +kernel
theorem n2_1 : n2.part 46 47 = true := by decide +kernel
theorem n2_2 : n2.part 93 46 = true := by decide +kernel
theorem n2_3 : n2.part 139 47 = true := by decide +kernel
theorem n2_01 : n2.part 0 93 = true := Run.join n2_0 n2_1 rfl rfl
theorem n2_02 : n2.part 0 139 = true := Run.join n2_01 n2_2 rfl rfl
theorem n2_03 : n2.part 0 186 = true := Run.join n2_02 n2_3 rfl rfl
theorem n2_clear : n2.part 0 n2.count = true := n2_03

theorem p1_0 : p1.part 0 31 = true := by decide +kernel
theorem p1_1 : p1.part 31 31 = true := by decide +kernel
theorem p1_2 : p1.part 62 31 = true := by decide +kernel
theorem p1_01 : p1.part 0 62 = true := Run.join p1_0 p1_1 rfl rfl
theorem p1_02 : p1.part 0 93 = true := Run.join p1_01 p1_2 rfl rfl
theorem p1_clear : p1.part 0 p1.count = true := p1_02

end AsIf.Exp
