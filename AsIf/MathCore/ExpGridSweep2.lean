import AsIf.MathCore.ExpGridRuns

/-! Sweeps of `expf`, part 2. A theorem covers a few hundred cells, so that its numbers stay below 2 GiB. -/

namespace AsIf.Exp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem p5_0 : p5.part 0 369 = true := by decide +kernel
theorem p5_1 : p5.part 369 370 = true := by decide +kernel
theorem p5_2 : p5.part 739 369 = true := by decide +kernel
theorem p5_3 : p5.part 1108 370 = true := by decide +kernel
theorem p5_01 : p5.part 0 739 = true := Run.join p5_0 p5_1 rfl rfl
theorem p5_02 : p5.part 0 1108 = true := Run.join p5_01 p5_2 rfl rfl
theorem p5_03 : p5.part 0 1478 = true := Run.join p5_02 p5_3 rfl rfl
theorem p5_clear : p5.part 0 p5.count = true := p5_03

theorem n5_0 : n5.part 0 369 = true := by decide +kernel
theorem n5_1 : n5.part 369 370 = true := by decide +kernel
theorem n5_2 : n5.part 739 369 = true := by decide +kernel
theorem n5_3 : n5.part 1108 370 = true := by decide +kernel
theorem n5_01 : n5.part 0 739 = true := Run.join n5_0 n5_1 rfl rfl
theorem n5_02 : n5.part 0 1108 = true := Run.join n5_01 n5_2 rfl rfl
theorem n5_03 : n5.part 0 1478 = true := Run.join n5_02 n5_3 rfl rfl
theorem n5_clear : n5.part 0 n5.count = true := n5_03

end AsIf.Exp
