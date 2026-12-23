import AsIf.MathCore.TanhfRuns

/-! Sweeps of `tanhKind`, part 2. The parts keep the numbers of a theorem small. -/

namespace AsIf.Tanhf
open AsIf.Quot

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span3_clear : span3.part tanhKind 0 span3.count = true := by decide +kernel
theorem span4_clear_0 : span4.part tanhKind 0 15 = true := by decide +kernel
theorem span4_clear_1 : span4.part tanhKind 15 16 = true := by decide +kernel
theorem span4_clear_2 : span4.part tanhKind 31 16 = true := by decide +kernel
theorem span4_clear_01 : span4.part tanhKind 0 31 = true :=
  Lanes.join span4_clear_0 span4_clear_1 rfl rfl
theorem span4_clear : span4.part tanhKind 0 span4.count = true :=
  Lanes.join span4_clear_01 span4_clear_2 rfl rfl
theorem span5_clear_0 : span5.part tanhKind 0 23 = true := by decide +kernel
theorem span5_clear_1 : span5.part tanhKind 23 23 = true := by decide +kernel
theorem span5_clear_2 : span5.part tanhKind 46 23 = true := by decide +kernel
theorem span5_clear_3 : span5.part tanhKind 69 24 = true := by decide +kernel
theorem span5_clear_01 : span5.part tanhKind 0 46 = true :=
  Lanes.join span5_clear_0 span5_clear_1 rfl rfl
theorem span5_clear_02 : span5.part tanhKind 0 69 = true :=
  Lanes.join span5_clear_01 span5_clear_2 rfl rfl
theorem span5_clear : span5.part tanhKind 0 span5.count = true :=
  Lanes.join span5_clear_02 span5_clear_3 rfl rfl
theorem span6_clear_0 : span6.part tanhKind 0 37 = true := by decide +kernel
theorem span6_clear_1 : span6.part tanhKind 37 37 = true := by decide +kernel
theorem span6_clear_2 : span6.part tanhKind 74 37 = true := by decide +kernel
theorem span6_clear_3 : span6.part tanhKind 111 37 = true := by decide +kernel
theorem span6_clear_4 : span6.part tanhKind 148 38 = true := by decide +kernel
theorem span6_clear_01 : span6.part tanhKind 0 74 = true :=
  Lanes.join span6_clear_0 span6_clear_1 rfl rfl
theorem span6_clear_02 : span6.part tanhKind 0 111 = true :=
  Lanes.join span6_clear_01 span6_clear_2 rfl rfl
theorem span6_clear_03 : span6.part tanhKind 0 148 = true :=
  Lanes.join span6_clear_02 span6_clear_3 rfl rfl
theorem span6_clear : span6.part tanhKind 0 span6.count = true :=
  Lanes.join span6_clear_03 span6_clear_4 rfl rfl
theorem span7_clear_0 : span7.part tanhKind 0 23 = true := by decide +kernel
theorem span7_clear_1 : span7.part tanhKind 23 24 = true := by decide +kernel
theorem span7_clear : span7.part tanhKind 0 span7.count = true :=
  Lanes.join span7_clear_0 span7_clear_1 rfl rfl

end AsIf.Tanhf
