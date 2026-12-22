import AsIf.MathCore.Exp10Runs

/-! Sweeps of `exp10f`, part 5. -/

namespace AsIf.Exp10
open AsIf.Exp (Run)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem n1_0 : n1.part 0 42 = true := by decide +kernel
theorem n1_1 : n1.part 42 43 = true := by decide +kernel
theorem n1_2 : n1.part 85 43 = true := by decide +kernel
theorem n1_3 : n1.part 128 43 = true := by decide +kernel
theorem n1_4 : n1.part 171 43 = true := by decide +kernel
theorem n1_01 : n1.part 0 85 = true := Run.join n1_0 n1_1 rfl rfl
theorem n1_02 : n1.part 0 128 = true := Run.join n1_01 n1_2 rfl rfl
theorem n1_03 : n1.part 0 171 = true := Run.join n1_02 n1_3 rfl rfl
theorem n1_04 : n1.part 0 214 = true := Run.join n1_03 n1_4 rfl rfl
theorem n1_clear : n1.part 0 n1.count = true := n1_04

theorem p0_0 : p0.part 0 26 = true := by decide +kernel
theorem p0_1 : p0.part 26 27 = true := by decide +kernel
theorem p0_2 : p0.part 53 27 = true := by decide +kernel
theorem p0_3 : p0.part 80 27 = true := by decide +kernel
theorem p0_01 : p0.part 0 53 = true := Run.join p0_0 p0_1 rfl rfl
theorem p0_02 : p0.part 0 80 = true := Run.join p0_01 p0_2 rfl rfl
theorem p0_03 : p0.part 0 107 = true := Run.join p0_02 p0_3 rfl rfl
theorem p0_clear : p0.part 0 p0.count = true := p0_03

theorem n0_0 : n0.part 0 26 = true := by decide +kernel
theorem n0_1 : n0.part 26 27 = true := by decide +kernel
theorem n0_2 : n0.part 53 27 = true := by decide +kernel
theorem n0_3 : n0.part 80 27 = true := by decide +kernel
theorem n0_01 : n0.part 0 53 = true := Run.join n0_0 n0_1 rfl rfl
theorem n0_02 : n0.part 0 80 = true := Run.join n0_01 n0_2 rfl rfl
theorem n0_03 : n0.part 0 107 = true := Run.join n0_02 n0_3 rfl rfl
theorem n0_clear : n0.part 0 n0.count = true := n0_03

theorem pm1_0 : pm1.part 0 18 = true := by decide +kernel
theorem pm1_1 : pm1.part 18 18 = true := by decide +kernel
theorem pm1_2 : pm1.part 36 18 = true := by decide +kernel
theorem pm1_01 : pm1.part 0 36 = true := Run.join pm1_0 pm1_1 rfl rfl
theorem pm1_02 : pm1.part 0 54 = true := Run.join pm1_01 pm1_2 rfl rfl
theorem pm1_clear : pm1.part 0 pm1.count = true := pm1_02

theorem nm1_0 : nm1.part 0 18 = true := by decide +kernel
theorem nm1_1 : nm1.part 18 18 = true := by decide +kernel
theorem nm1_2 : nm1.part 36 18 = true := by decide +kernel
theorem nm1_01 : nm1.part 0 36 = true := Run.join nm1_0 nm1_1 rfl rfl
theorem nm1_02 : nm1.part 0 54 = true := Run.join nm1_01 nm1_2 rfl rfl
theorem nm1_clear : nm1.part 0 nm1.count = true := nm1_02

theorem pm2_0 : pm2.part 0 14 = true := by decide +kernel
theorem pm2_1 : pm2.part 14 14 = true := by decide +kernel
theorem pm2_01 : pm2.part 0 28 = true := Run.join pm2_0 pm2_1 rfl rfl
theorem pm2_clear : pm2.part 0 pm2.count = true := pm2_01

theorem nm2_0 : nm2.part 0 14 = true := by decide +kernel
theorem nm2_1 : nm2.part 14 14 = true := by decide +kernel
theorem nm2_01 : nm2.part 0 28 = true := Run.join nm2_0 nm2_1 rfl rfl
theorem nm2_clear : nm2.part 0 nm2.count = true := nm2_01

theorem pm3_0 : pm3.part 0 14 = true := by decide +kernel
theorem pm3_clear : pm3.part 0 pm3.count = true := pm3_0

theorem nm3_0 : nm3.part 0 14 = true := by decide +kernel
theorem nm3_clear : nm3.part 0 nm3.count = true := nm3_0

theorem pm4_0 : pm4.part 0 8 = true := by decide +kernel
theorem pm4_clear : pm4.part 0 pm4.count = true := pm4_0

end AsIf.Exp10
