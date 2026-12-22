import AsIf.MathCore.ExpGridRuns

/-! Sweeps of `expf`, part 3. A theorem covers a few hundred cells, so that its numbers stay below 2 GiB. -/

namespace AsIf.Exp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem p4_0 : p4.part 0 185 = true := by decide +kernel
theorem p4_1 : p4.part 185 185 = true := by decide +kernel
theorem p4_2 : p4.part 370 185 = true := by decide +kernel
theorem p4_3 : p4.part 555 185 = true := by decide +kernel
theorem p4_01 : p4.part 0 370 = true := Run.join p4_0 p4_1 rfl rfl
theorem p4_02 : p4.part 0 555 = true := Run.join p4_01 p4_2 rfl rfl
theorem p4_03 : p4.part 0 740 = true := Run.join p4_02 p4_3 rfl rfl
theorem p4_clear : p4.part 0 p4.count = true := p4_03

theorem n4_0 : n4.part 0 185 = true := by decide +kernel
theorem n4_1 : n4.part 185 185 = true := by decide +kernel
theorem n4_2 : n4.part 370 185 = true := by decide +kernel
theorem n4_3 : n4.part 555 185 = true := by decide +kernel
theorem n4_01 : n4.part 0 370 = true := Run.join n4_0 n4_1 rfl rfl
theorem n4_02 : n4.part 0 555 = true := Run.join n4_01 n4_2 rfl rfl
theorem n4_03 : n4.part 0 740 = true := Run.join n4_02 n4_3 rfl rfl
theorem n4_clear : n4.part 0 n4.count = true := n4_03

theorem p3_0 : p3.part 0 92 = true := by decide +kernel
theorem p3_1 : p3.part 92 93 = true := by decide +kernel
theorem p3_2 : p3.part 185 92 = true := by decide +kernel
theorem p3_3 : p3.part 277 93 = true := by decide +kernel
theorem p3_01 : p3.part 0 185 = true := Run.join p3_0 p3_1 rfl rfl
theorem p3_02 : p3.part 0 277 = true := Run.join p3_01 p3_2 rfl rfl
theorem p3_03 : p3.part 0 370 = true := Run.join p3_02 p3_3 rfl rfl
theorem p3_clear : p3.part 0 p3.count = true := p3_03

end AsIf.Exp
