import AsIf.MathCore.TanhOverRuns

/-! Sweeps of `tanhOver`, part 6. The parts keep the numbers of a theorem small. -/

namespace AsIf.TanhOver
open AsIf.Quot

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span2_clear_0 : span2.part tanhOver 0 9 = true := by decide +kernel
theorem span2_clear_1 : span2.part tanhOver 9 9 = true := by decide +kernel
theorem span2_clear_2 : span2.part tanhOver 18 9 = true := by decide +kernel
theorem span2_clear_3 : span2.part tanhOver 27 9 = true := by decide +kernel
theorem span2_clear_4 : span2.part tanhOver 36 7 = true := by decide +kernel
theorem span2_clear_01 : span2.part tanhOver 0 18 = true :=
  Lanes.join span2_clear_0 span2_clear_1 rfl rfl
theorem span2_clear_02 : span2.part tanhOver 0 27 = true :=
  Lanes.join span2_clear_01 span2_clear_2 rfl rfl
theorem span2_clear_03 : span2.part tanhOver 0 36 = true :=
  Lanes.join span2_clear_02 span2_clear_3 rfl rfl
theorem span2_clear : span2.part tanhOver 0 span2.count = true :=
  Lanes.join span2_clear_03 span2_clear_4 rfl rfl
theorem span3_clear : span3.part tanhOver 0 span3.count = true := by decide +kernel
theorem span4_clear_0 : span4.part tanhOver 0 12 = true := by decide +kernel
theorem span4_clear_1 : span4.part tanhOver 12 12 = true := by decide +kernel
theorem span4_clear_2 : span4.part tanhOver 24 12 = true := by decide +kernel
theorem span4_clear_3 : span4.part tanhOver 36 12 = true := by decide +kernel
theorem span4_clear_4 : span4.part tanhOver 48 12 = true := by decide +kernel
theorem span4_clear_5 : span4.part tanhOver 60 12 = true := by decide +kernel
theorem span4_clear_6 : span4.part tanhOver 72 12 = true := by decide +kernel
theorem span4_clear_7 : span4.part tanhOver 84 9 = true := by decide +kernel
theorem span4_clear_01 : span4.part tanhOver 0 24 = true :=
  Lanes.join span4_clear_0 span4_clear_1 rfl rfl
theorem span4_clear_02 : span4.part tanhOver 0 36 = true :=
  Lanes.join span4_clear_01 span4_clear_2 rfl rfl
theorem span4_clear_03 : span4.part tanhOver 0 48 = true :=
  Lanes.join span4_clear_02 span4_clear_3 rfl rfl
theorem span4_clear_04 : span4.part tanhOver 0 60 = true :=
  Lanes.join span4_clear_03 span4_clear_4 rfl rfl
theorem span4_clear_05 : span4.part tanhOver 0 72 = true :=
  Lanes.join span4_clear_04 span4_clear_5 rfl rfl
theorem span4_clear_06 : span4.part tanhOver 0 84 = true :=
  Lanes.join span4_clear_05 span4_clear_6 rfl rfl
theorem span4_clear : span4.part tanhOver 0 span4.count = true :=
  Lanes.join span4_clear_06 span4_clear_7 rfl rfl
theorem span5_clear : span5.part tanhOver 0 span5.count = true := by decide +kernel

end AsIf.TanhOver
