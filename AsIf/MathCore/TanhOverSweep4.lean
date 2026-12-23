import AsIf.MathCore.TanhOverRuns

/-! Sweeps of `tanhOver`, part 4. The parts keep the numbers of a theorem small. -/

namespace AsIf.TanhOver
open AsIf.Quot

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span8_clear_0 : span8.part tanhOver 0 21 = true := by decide +kernel
theorem span8_clear_1 : span8.part tanhOver 21 22 = true := by decide +kernel
theorem span8_clear_2 : span8.part tanhOver 43 22 = true := by decide +kernel
theorem span8_clear_3 : span8.part tanhOver 65 22 = true := by decide +kernel
theorem span8_clear_4 : span8.part tanhOver 87 21 = true := by decide +kernel
theorem span8_clear_5 : span8.part tanhOver 108 22 = true := by decide +kernel
theorem span8_clear_6 : span8.part tanhOver 130 22 = true := by decide +kernel
theorem span8_clear_7 : span8.part tanhOver 152 22 = true := by decide +kernel
theorem span8_clear_8 : span8.part tanhOver 174 21 = true := by decide +kernel
theorem span8_clear_9 : span8.part tanhOver 195 22 = true := by decide +kernel
theorem span8_clear_10 : span8.part tanhOver 217 22 = true := by decide +kernel
theorem span8_clear_11 : span8.part tanhOver 239 22 = true := by decide +kernel
theorem span8_clear_12 : span8.part tanhOver 261 21 = true := by decide +kernel
theorem span8_clear_13 : span8.part tanhOver 282 22 = true := by decide +kernel
theorem span8_clear_14 : span8.part tanhOver 304 22 = true := by decide +kernel
theorem span8_clear_15 : span8.part tanhOver 326 22 = true := by decide +kernel
theorem span8_clear_16 : span8.part tanhOver 348 22 = true := by decide +kernel
theorem span8_clear_01 : span8.part tanhOver 0 43 = true :=
  Lanes.join span8_clear_0 span8_clear_1 rfl rfl
theorem span8_clear_02 : span8.part tanhOver 0 65 = true :=
  Lanes.join span8_clear_01 span8_clear_2 rfl rfl
theorem span8_clear_03 : span8.part tanhOver 0 87 = true :=
  Lanes.join span8_clear_02 span8_clear_3 rfl rfl
theorem span8_clear_04 : span8.part tanhOver 0 108 = true :=
  Lanes.join span8_clear_03 span8_clear_4 rfl rfl
theorem span8_clear_05 : span8.part tanhOver 0 130 = true :=
  Lanes.join span8_clear_04 span8_clear_5 rfl rfl
theorem span8_clear_06 : span8.part tanhOver 0 152 = true :=
  Lanes.join span8_clear_05 span8_clear_6 rfl rfl
theorem span8_clear_07 : span8.part tanhOver 0 174 = true :=
  Lanes.join span8_clear_06 span8_clear_7 rfl rfl
theorem span8_clear_08 : span8.part tanhOver 0 195 = true :=
  Lanes.join span8_clear_07 span8_clear_8 rfl rfl
theorem span8_clear_09 : span8.part tanhOver 0 217 = true :=
  Lanes.join span8_clear_08 span8_clear_9 rfl rfl
theorem span8_clear_010 : span8.part tanhOver 0 239 = true :=
  Lanes.join span8_clear_09 span8_clear_10 rfl rfl
theorem span8_clear_011 : span8.part tanhOver 0 261 = true :=
  Lanes.join span8_clear_010 span8_clear_11 rfl rfl
theorem span8_clear_012 : span8.part tanhOver 0 282 = true :=
  Lanes.join span8_clear_011 span8_clear_12 rfl rfl
theorem span8_clear_013 : span8.part tanhOver 0 304 = true :=
  Lanes.join span8_clear_012 span8_clear_13 rfl rfl
theorem span8_clear_014 : span8.part tanhOver 0 326 = true :=
  Lanes.join span8_clear_013 span8_clear_14 rfl rfl
theorem span8_clear_015 : span8.part tanhOver 0 348 = true :=
  Lanes.join span8_clear_014 span8_clear_15 rfl rfl
theorem span8_clear : span8.part tanhOver 0 span8.count = true :=
  Lanes.join span8_clear_015 span8_clear_16 rfl rfl
theorem span9_clear_0 : span9.part tanhOver 0 46 = true := by decide +kernel
theorem span9_clear_1 : span9.part tanhOver 46 47 = true := by decide +kernel
theorem span9_clear_2 : span9.part tanhOver 93 46 = true := by decide +kernel
theorem span9_clear_3 : span9.part tanhOver 139 47 = true := by decide +kernel
theorem span9_clear_01 : span9.part tanhOver 0 93 = true :=
  Lanes.join span9_clear_0 span9_clear_1 rfl rfl
theorem span9_clear_02 : span9.part tanhOver 0 139 = true :=
  Lanes.join span9_clear_01 span9_clear_2 rfl rfl
theorem span9_clear : span9.part tanhOver 0 span9.count = true :=
  Lanes.join span9_clear_02 span9_clear_3 rfl rfl

end AsIf.TanhOver
