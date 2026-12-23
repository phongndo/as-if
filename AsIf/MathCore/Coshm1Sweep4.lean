import AsIf.MathCore.Coshm1Runs

/-! Sweeps of `coshm1f`, part 4. The parts keep the numbers of a theorem small. -/

namespace AsIf.Coshm1
open Hyp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span54_clear : span54.part 0 span54.count = true := by decide +kernel
theorem span55_clear : span55.part 0 span55.count = true := by decide +kernel
theorem span56_clear : span56.part 0 span56.count = true := by decide +kernel
theorem span57_clear : span57.part 0 span57.count = true := by decide +kernel
theorem span58_clear : span58.part 0 span58.count = true := by decide +kernel
theorem span59_clear : span59.part 0 span59.count = true := by decide +kernel
theorem span60_clear : span60.part 0 span60.count = true := by decide +kernel
theorem span61_clear : span61.part 0 span61.count = true := by decide +kernel
theorem span62_clear : span62.part 0 span62.count = true := by decide +kernel
theorem run0_clear_0 : run0.part 0 117 = true := by decide +kernel
theorem run0_clear_1 : run0.part 117 118 = true := by decide +kernel
theorem run0_clear_2 : run0.part 235 117 = true := by decide +kernel
theorem run0_clear_3 : run0.part 352 118 = true := by decide +kernel
theorem run0_clear_4 : run0.part 470 118 = true := by decide +kernel
theorem run0_clear_5 : run0.part 588 117 = true := by decide +kernel
theorem run0_clear_6 : run0.part 705 118 = true := by decide +kernel
theorem run0_clear_7 : run0.part 823 118 = true := by decide +kernel
theorem run0_clear_8 : run0.part 941 117 = true := by decide +kernel
theorem run0_clear_9 : run0.part 1058 118 = true := by decide +kernel
theorem run0_clear_10 : run0.part 1176 118 = true := by decide +kernel
theorem run0_clear_01 : run0.part 0 235 = true :=
  Exp.Run.join run0_clear_0 run0_clear_1 rfl rfl
theorem run0_clear_02 : run0.part 0 352 = true :=
  Exp.Run.join run0_clear_01 run0_clear_2 rfl rfl
theorem run0_clear_03 : run0.part 0 470 = true :=
  Exp.Run.join run0_clear_02 run0_clear_3 rfl rfl
theorem run0_clear_04 : run0.part 0 588 = true :=
  Exp.Run.join run0_clear_03 run0_clear_4 rfl rfl
theorem run0_clear_05 : run0.part 0 705 = true :=
  Exp.Run.join run0_clear_04 run0_clear_5 rfl rfl
theorem run0_clear_06 : run0.part 0 823 = true :=
  Exp.Run.join run0_clear_05 run0_clear_6 rfl rfl
theorem run0_clear_07 : run0.part 0 941 = true :=
  Exp.Run.join run0_clear_06 run0_clear_7 rfl rfl
theorem run0_clear_08 : run0.part 0 1058 = true :=
  Exp.Run.join run0_clear_07 run0_clear_8 rfl rfl
theorem run0_clear_09 : run0.part 0 1176 = true :=
  Exp.Run.join run0_clear_08 run0_clear_9 rfl rfl
theorem run0_clear : run0.part 0 run0.count = true :=
  Exp.Run.join run0_clear_09 run0_clear_10 rfl rfl
theorem run1_clear_0 : run1.part 0 235 = true := by decide +kernel
theorem run1_clear_1 : run1.part 235 235 = true := by decide +kernel
theorem run1_clear_2 : run1.part 470 235 = true := by decide +kernel
theorem run1_clear_3 : run1.part 705 235 = true := by decide +kernel
theorem run1_clear_4 : run1.part 940 235 = true := by decide +kernel
theorem run1_clear_01 : run1.part 0 470 = true :=
  Exp.Run.join run1_clear_0 run1_clear_1 rfl rfl
theorem run1_clear_02 : run1.part 0 705 = true :=
  Exp.Run.join run1_clear_01 run1_clear_2 rfl rfl
theorem run1_clear_03 : run1.part 0 940 = true :=
  Exp.Run.join run1_clear_02 run1_clear_3 rfl rfl
theorem run1_clear : run1.part 0 run1.count = true :=
  Exp.Run.join run1_clear_03 run1_clear_4 rfl rfl

end AsIf.Coshm1
