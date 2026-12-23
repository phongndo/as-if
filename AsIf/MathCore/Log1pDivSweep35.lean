import AsIf.MathCore.Log1pDivRuns

/-! The sweeps of the function, part 35. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run253_clear_0 : run253.r.part run253.make 0 13 = true := by decide +kernel
theorem run253_clear_1 : run253.r.part run253.make 13 13 = true := by decide +kernel
theorem run253_clear_2 : run253.r.part run253.make 26 13 = true := by decide +kernel
theorem run253_clear_3 : run253.r.part run253.make 39 13 = true := by decide +kernel
theorem run253_clear_4 : run253.r.part run253.make 52 13 = true := by decide +kernel
theorem run253_clear_5 : run253.r.part run253.make 65 13 = true := by decide +kernel
theorem run253_clear_6 : run253.r.part run253.make 78 13 = true := by decide +kernel
theorem run253_clear_7 : run253.r.part run253.make 91 13 = true := by decide +kernel
theorem run253_clear_8 : run253.r.part run253.make 104 13 = true := by decide +kernel
theorem run253_clear_9 : run253.r.part run253.make 117 11 = true := by decide +kernel
theorem run253_clear_01 : run253.r.part run253.make 0 26 = true :=
  Span.join run253_clear_0 run253_clear_1 rfl rfl
theorem run253_clear_02 : run253.r.part run253.make 0 39 = true :=
  Span.join run253_clear_01 run253_clear_2 rfl rfl
theorem run253_clear_03 : run253.r.part run253.make 0 52 = true :=
  Span.join run253_clear_02 run253_clear_3 rfl rfl
theorem run253_clear_04 : run253.r.part run253.make 0 65 = true :=
  Span.join run253_clear_03 run253_clear_4 rfl rfl
theorem run253_clear_05 : run253.r.part run253.make 0 78 = true :=
  Span.join run253_clear_04 run253_clear_5 rfl rfl
theorem run253_clear_06 : run253.r.part run253.make 0 91 = true :=
  Span.join run253_clear_05 run253_clear_6 rfl rfl
theorem run253_clear_07 : run253.r.part run253.make 0 104 = true :=
  Span.join run253_clear_06 run253_clear_7 rfl rfl
theorem run253_clear_08 : run253.r.part run253.make 0 117 = true :=
  Span.join run253_clear_07 run253_clear_8 rfl rfl
theorem run253_clear : run253.r.part run253.make 0 run253.r.count = true :=
  Span.join run253_clear_08 run253_clear_9 rfl rfl

end AsIf.Log1pDiv
