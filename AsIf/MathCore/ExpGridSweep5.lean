import AsIf.MathCore.ExpGridRuns

/-! Sweeps of `expf`, part 5. A theorem covers a few hundred cells, so that its numbers stay below 2 GiB. -/

namespace AsIf.Exp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem n1_0 : n1.part 0 31 = true := by decide +kernel
theorem n1_1 : n1.part 31 31 = true := by decide +kernel
theorem n1_2 : n1.part 62 31 = true := by decide +kernel
theorem n1_01 : n1.part 0 62 = true := Run.join n1_0 n1_1 rfl rfl
theorem n1_02 : n1.part 0 93 = true := Run.join n1_01 n1_2 rfl rfl
theorem n1_clear : n1.part 0 n1.count = true := n1_02

theorem p0_0 : p0.part 0 23 = true := by decide +kernel
theorem p0_1 : p0.part 23 24 = true := by decide +kernel
theorem p0_01 : p0.part 0 47 = true := Run.join p0_0 p0_1 rfl rfl
theorem p0_clear : p0.part 0 p0.count = true := p0_01

theorem n0_0 : n0.part 0 23 = true := by decide +kernel
theorem n0_1 : n0.part 23 24 = true := by decide +kernel
theorem n0_01 : n0.part 0 47 = true := Run.join n0_0 n0_1 rfl rfl
theorem n0_clear : n0.part 0 n0.count = true := n0_01

theorem pm1_0 : pm1.part 0 24 = true := by decide +kernel
theorem pm1_clear : pm1.part 0 pm1.count = true := pm1_0

theorem nm1_0 : nm1.part 0 24 = true := by decide +kernel
theorem nm1_clear : nm1.part 0 nm1.count = true := nm1_0

theorem pm2_0 : pm2.part 0 13 = true := by decide +kernel
theorem pm2_clear : pm2.part 0 pm2.count = true := pm2_0

theorem nm2_0 : nm2.part 0 13 = true := by decide +kernel
theorem nm2_clear : nm2.part 0 nm2.count = true := nm2_0

theorem pm3_0 : pm3.part 0 7 = true := by decide +kernel
theorem pm3_clear : pm3.part 0 pm3.count = true := pm3_0

theorem nm3_0 : nm3.part 0 7 = true := by decide +kernel
theorem nm3_clear : nm3.part 0 nm3.count = true := nm3_0

theorem pm4_0 : pm4.part 0 4 = true := by decide +kernel
theorem pm4_clear : pm4.part 0 pm4.count = true := pm4_0

theorem nm4_0 : nm4.part 0 4 = true := by decide +kernel
theorem nm4_clear : nm4.part 0 nm4.count = true := nm4_0

theorem pm5_0 : pm5.part 0 2 = true := by decide +kernel
theorem pm5_clear : pm5.part 0 pm5.count = true := pm5_0

theorem nm5_0 : nm5.part 0 2 = true := by decide +kernel
theorem nm5_clear : nm5.part 0 nm5.count = true := nm5_0

theorem pm6_0 : pm6.part 0 2 = true := by decide +kernel
theorem pm6_clear : pm6.part 0 pm6.count = true := pm6_0

theorem nm6_0 : nm6.part 0 2 = true := by decide +kernel
theorem nm6_clear : nm6.part 0 nm6.count = true := nm6_0

theorem pm7_0 : pm7.part 0 1 = true := by decide +kernel
theorem pm7_clear : pm7.part 0 pm7.count = true := pm7_0

theorem nm7_0 : nm7.part 0 1 = true := by decide +kernel
theorem nm7_clear : nm7.part 0 nm7.count = true := nm7_0

theorem pm8_0 : pm8.part 0 1 = true := by decide +kernel
theorem pm8_clear : pm8.part 0 pm8.count = true := pm8_0

end AsIf.Exp
