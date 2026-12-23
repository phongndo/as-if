import AsIf.MathCore.TanhOverRuns

/-! Sweeps of `tanhOver`, part 7. The parts keep the numbers of a theorem small. -/

namespace AsIf.TanhOver
open AsIf.Quot

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span6_clear_0 : span6.part tanhOver 0 19 = true := by decide +kernel
theorem span6_clear_1 : span6.part tanhOver 19 19 = true := by decide +kernel
theorem span6_clear_2 : span6.part tanhOver 38 19 = true := by decide +kernel
theorem span6_clear_3 : span6.part tanhOver 57 19 = true := by decide +kernel
theorem span6_clear_4 : span6.part tanhOver 76 19 = true := by decide +kernel
theorem span6_clear_5 : span6.part tanhOver 95 19 = true := by decide +kernel
theorem span6_clear_6 : span6.part tanhOver 114 19 = true := by decide +kernel
theorem span6_clear_7 : span6.part tanhOver 133 19 = true := by decide +kernel
theorem span6_clear_8 : span6.part tanhOver 152 19 = true := by decide +kernel
theorem span6_clear_9 : span6.part tanhOver 171 15 = true := by decide +kernel
theorem span6_clear_01 : span6.part tanhOver 0 38 = true :=
  Lanes.join span6_clear_0 span6_clear_1 rfl rfl
theorem span6_clear_02 : span6.part tanhOver 0 57 = true :=
  Lanes.join span6_clear_01 span6_clear_2 rfl rfl
theorem span6_clear_03 : span6.part tanhOver 0 76 = true :=
  Lanes.join span6_clear_02 span6_clear_3 rfl rfl
theorem span6_clear_04 : span6.part tanhOver 0 95 = true :=
  Lanes.join span6_clear_03 span6_clear_4 rfl rfl
theorem span6_clear_05 : span6.part tanhOver 0 114 = true :=
  Lanes.join span6_clear_04 span6_clear_5 rfl rfl
theorem span6_clear_06 : span6.part tanhOver 0 133 = true :=
  Lanes.join span6_clear_05 span6_clear_6 rfl rfl
theorem span6_clear_07 : span6.part tanhOver 0 152 = true :=
  Lanes.join span6_clear_06 span6_clear_7 rfl rfl
theorem span6_clear_08 : span6.part tanhOver 0 171 = true :=
  Lanes.join span6_clear_07 span6_clear_8 rfl rfl
theorem span6_clear : span6.part tanhOver 0 span6.count = true :=
  Lanes.join span6_clear_08 span6_clear_9 rfl rfl
theorem span7_clear : span7.part tanhOver 0 span7.count = true := by decide +kernel

end AsIf.TanhOver
