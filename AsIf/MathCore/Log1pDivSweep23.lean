import AsIf.MathCore.Log1pDivRuns

/-! The sweeps of the function, part 23. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run189_clear_0 : run189.r.part run189.make 0 13 = true := by decide +kernel
theorem run189_clear_1 : run189.r.part run189.make 13 13 = true := by decide +kernel
theorem run189_clear_2 : run189.r.part run189.make 26 13 = true := by decide +kernel
theorem run189_clear_3 : run189.r.part run189.make 39 13 = true := by decide +kernel
theorem run189_clear_4 : run189.r.part run189.make 52 13 = true := by decide +kernel
theorem run189_clear_5 : run189.r.part run189.make 65 13 = true := by decide +kernel
theorem run189_clear_6 : run189.r.part run189.make 78 13 = true := by decide +kernel
theorem run189_clear_7 : run189.r.part run189.make 91 13 = true := by decide +kernel
theorem run189_clear_8 : run189.r.part run189.make 104 13 = true := by decide +kernel
theorem run189_clear_9 : run189.r.part run189.make 117 11 = true := by decide +kernel
theorem run189_clear_01 : run189.r.part run189.make 0 26 = true :=
  Span.join run189_clear_0 run189_clear_1 rfl rfl
theorem run189_clear_02 : run189.r.part run189.make 0 39 = true :=
  Span.join run189_clear_01 run189_clear_2 rfl rfl
theorem run189_clear_03 : run189.r.part run189.make 0 52 = true :=
  Span.join run189_clear_02 run189_clear_3 rfl rfl
theorem run189_clear_04 : run189.r.part run189.make 0 65 = true :=
  Span.join run189_clear_03 run189_clear_4 rfl rfl
theorem run189_clear_05 : run189.r.part run189.make 0 78 = true :=
  Span.join run189_clear_04 run189_clear_5 rfl rfl
theorem run189_clear_06 : run189.r.part run189.make 0 91 = true :=
  Span.join run189_clear_05 run189_clear_6 rfl rfl
theorem run189_clear_07 : run189.r.part run189.make 0 104 = true :=
  Span.join run189_clear_06 run189_clear_7 rfl rfl
theorem run189_clear_08 : run189.r.part run189.make 0 117 = true :=
  Span.join run189_clear_07 run189_clear_8 rfl rfl
theorem run189_clear : run189.r.part run189.make 0 run189.r.count = true :=
  Span.join run189_clear_08 run189_clear_9 rfl rfl
theorem run190_clear_0 : run190.r.part run190.make 0 13 = true := by decide +kernel
theorem run190_clear_1 : run190.r.part run190.make 13 13 = true := by decide +kernel
theorem run190_clear_2 : run190.r.part run190.make 26 13 = true := by decide +kernel
theorem run190_clear_3 : run190.r.part run190.make 39 13 = true := by decide +kernel
theorem run190_clear_4 : run190.r.part run190.make 52 13 = true := by decide +kernel
theorem run190_clear_5 : run190.r.part run190.make 65 13 = true := by decide +kernel
theorem run190_clear_6 : run190.r.part run190.make 78 13 = true := by decide +kernel
theorem run190_clear_7 : run190.r.part run190.make 91 13 = true := by decide +kernel
theorem run190_clear_8 : run190.r.part run190.make 104 13 = true := by decide +kernel
theorem run190_clear_9 : run190.r.part run190.make 117 11 = true := by decide +kernel
theorem run190_clear_01 : run190.r.part run190.make 0 26 = true :=
  Span.join run190_clear_0 run190_clear_1 rfl rfl
theorem run190_clear_02 : run190.r.part run190.make 0 39 = true :=
  Span.join run190_clear_01 run190_clear_2 rfl rfl
theorem run190_clear_03 : run190.r.part run190.make 0 52 = true :=
  Span.join run190_clear_02 run190_clear_3 rfl rfl
theorem run190_clear_04 : run190.r.part run190.make 0 65 = true :=
  Span.join run190_clear_03 run190_clear_4 rfl rfl
theorem run190_clear_05 : run190.r.part run190.make 0 78 = true :=
  Span.join run190_clear_04 run190_clear_5 rfl rfl
theorem run190_clear_06 : run190.r.part run190.make 0 91 = true :=
  Span.join run190_clear_05 run190_clear_6 rfl rfl
theorem run190_clear_07 : run190.r.part run190.make 0 104 = true :=
  Span.join run190_clear_06 run190_clear_7 rfl rfl
theorem run190_clear_08 : run190.r.part run190.make 0 117 = true :=
  Span.join run190_clear_07 run190_clear_8 rfl rfl
theorem run190_clear : run190.r.part run190.make 0 run190.r.count = true :=
  Span.join run190_clear_08 run190_clear_9 rfl rfl
theorem run191_clear_0 : run191.r.part run191.make 0 13 = true := by decide +kernel
theorem run191_clear_1 : run191.r.part run191.make 13 13 = true := by decide +kernel
theorem run191_clear_2 : run191.r.part run191.make 26 13 = true := by decide +kernel
theorem run191_clear_3 : run191.r.part run191.make 39 13 = true := by decide +kernel
theorem run191_clear_4 : run191.r.part run191.make 52 13 = true := by decide +kernel
theorem run191_clear_5 : run191.r.part run191.make 65 13 = true := by decide +kernel
theorem run191_clear_6 : run191.r.part run191.make 78 13 = true := by decide +kernel
theorem run191_clear_7 : run191.r.part run191.make 91 13 = true := by decide +kernel
theorem run191_clear_8 : run191.r.part run191.make 104 13 = true := by decide +kernel
theorem run191_clear_9 : run191.r.part run191.make 117 11 = true := by decide +kernel
theorem run191_clear_01 : run191.r.part run191.make 0 26 = true :=
  Span.join run191_clear_0 run191_clear_1 rfl rfl
theorem run191_clear_02 : run191.r.part run191.make 0 39 = true :=
  Span.join run191_clear_01 run191_clear_2 rfl rfl
theorem run191_clear_03 : run191.r.part run191.make 0 52 = true :=
  Span.join run191_clear_02 run191_clear_3 rfl rfl
theorem run191_clear_04 : run191.r.part run191.make 0 65 = true :=
  Span.join run191_clear_03 run191_clear_4 rfl rfl
theorem run191_clear_05 : run191.r.part run191.make 0 78 = true :=
  Span.join run191_clear_04 run191_clear_5 rfl rfl
theorem run191_clear_06 : run191.r.part run191.make 0 91 = true :=
  Span.join run191_clear_05 run191_clear_6 rfl rfl
theorem run191_clear_07 : run191.r.part run191.make 0 104 = true :=
  Span.join run191_clear_06 run191_clear_7 rfl rfl
theorem run191_clear_08 : run191.r.part run191.make 0 117 = true :=
  Span.join run191_clear_07 run191_clear_8 rfl rfl
theorem run191_clear : run191.r.part run191.make 0 run191.r.count = true :=
  Span.join run191_clear_08 run191_clear_9 rfl rfl
theorem run192_clear_0 : run192.r.part run192.make 0 13 = true := by decide +kernel
theorem run192_clear_1 : run192.r.part run192.make 13 13 = true := by decide +kernel
theorem run192_clear_2 : run192.r.part run192.make 26 13 = true := by decide +kernel
theorem run192_clear_3 : run192.r.part run192.make 39 13 = true := by decide +kernel
theorem run192_clear_4 : run192.r.part run192.make 52 13 = true := by decide +kernel
theorem run192_clear_5 : run192.r.part run192.make 65 13 = true := by decide +kernel
theorem run192_clear_6 : run192.r.part run192.make 78 13 = true := by decide +kernel
theorem run192_clear_7 : run192.r.part run192.make 91 13 = true := by decide +kernel
theorem run192_clear_8 : run192.r.part run192.make 104 13 = true := by decide +kernel
theorem run192_clear_9 : run192.r.part run192.make 117 11 = true := by decide +kernel
theorem run192_clear_01 : run192.r.part run192.make 0 26 = true :=
  Span.join run192_clear_0 run192_clear_1 rfl rfl
theorem run192_clear_02 : run192.r.part run192.make 0 39 = true :=
  Span.join run192_clear_01 run192_clear_2 rfl rfl
theorem run192_clear_03 : run192.r.part run192.make 0 52 = true :=
  Span.join run192_clear_02 run192_clear_3 rfl rfl
theorem run192_clear_04 : run192.r.part run192.make 0 65 = true :=
  Span.join run192_clear_03 run192_clear_4 rfl rfl
theorem run192_clear_05 : run192.r.part run192.make 0 78 = true :=
  Span.join run192_clear_04 run192_clear_5 rfl rfl
theorem run192_clear_06 : run192.r.part run192.make 0 91 = true :=
  Span.join run192_clear_05 run192_clear_6 rfl rfl
theorem run192_clear_07 : run192.r.part run192.make 0 104 = true :=
  Span.join run192_clear_06 run192_clear_7 rfl rfl
theorem run192_clear_08 : run192.r.part run192.make 0 117 = true :=
  Span.join run192_clear_07 run192_clear_8 rfl rfl
theorem run192_clear : run192.r.part run192.make 0 run192.r.count = true :=
  Span.join run192_clear_08 run192_clear_9 rfl rfl

end AsIf.Log1pDiv
