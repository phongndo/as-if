import AsIf.MathCore.ExpGridRuns

/-! Sweeps of `expf`, part 1. A theorem covers a few hundred cells, so that its numbers stay below 2 GiB. -/

namespace AsIf.Exp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem p6_0 : p6.part 0 571 = true := by decide +kernel
theorem p6_1 : p6.part 571 571 = true := by decide +kernel
theorem p6_01 : p6.part 0 1142 = true := Run.join p6_0 p6_1 rfl rfl
theorem p6_clear : p6.part 0 p6.count = true := p6_01

theorem n6_0 : n6.part 0 616 = true := by decide +kernel
theorem n6_1 : n6.part 616 616 = true := by decide +kernel
theorem n6_2 : n6.part 1232 616 = true := by decide +kernel
theorem n6_01 : n6.part 0 1232 = true := Run.join n6_0 n6_1 rfl rfl
theorem n6_02 : n6.part 0 1848 = true := Run.join n6_01 n6_2 rfl rfl
theorem n6_clear : n6.part 0 n6.count = true := n6_02

end AsIf.Exp
