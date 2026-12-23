import AsIf.MathCore.Log1pDivRuns

/-! The sweeps of the function, part 33. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run242_clear_0 : run242.r.part run242.make 0 13 = true := by decide +kernel
theorem run242_clear_1 : run242.r.part run242.make 13 13 = true := by decide +kernel
theorem run242_clear_2 : run242.r.part run242.make 26 13 = true := by decide +kernel
theorem run242_clear_3 : run242.r.part run242.make 39 13 = true := by decide +kernel
theorem run242_clear_4 : run242.r.part run242.make 52 13 = true := by decide +kernel
theorem run242_clear_5 : run242.r.part run242.make 65 13 = true := by decide +kernel
theorem run242_clear_6 : run242.r.part run242.make 78 13 = true := by decide +kernel
theorem run242_clear_7 : run242.r.part run242.make 91 13 = true := by decide +kernel
theorem run242_clear_8 : run242.r.part run242.make 104 13 = true := by decide +kernel
theorem run242_clear_9 : run242.r.part run242.make 117 11 = true := by decide +kernel
theorem run242_clear_01 : run242.r.part run242.make 0 26 = true :=
  Span.join run242_clear_0 run242_clear_1 rfl rfl
theorem run242_clear_02 : run242.r.part run242.make 0 39 = true :=
  Span.join run242_clear_01 run242_clear_2 rfl rfl
theorem run242_clear_03 : run242.r.part run242.make 0 52 = true :=
  Span.join run242_clear_02 run242_clear_3 rfl rfl
theorem run242_clear_04 : run242.r.part run242.make 0 65 = true :=
  Span.join run242_clear_03 run242_clear_4 rfl rfl
theorem run242_clear_05 : run242.r.part run242.make 0 78 = true :=
  Span.join run242_clear_04 run242_clear_5 rfl rfl
theorem run242_clear_06 : run242.r.part run242.make 0 91 = true :=
  Span.join run242_clear_05 run242_clear_6 rfl rfl
theorem run242_clear_07 : run242.r.part run242.make 0 104 = true :=
  Span.join run242_clear_06 run242_clear_7 rfl rfl
theorem run242_clear_08 : run242.r.part run242.make 0 117 = true :=
  Span.join run242_clear_07 run242_clear_8 rfl rfl
theorem run242_clear : run242.r.part run242.make 0 run242.r.count = true :=
  Span.join run242_clear_08 run242_clear_9 rfl rfl
theorem run243_clear_0 : run243.r.part run243.make 0 13 = true := by decide +kernel
theorem run243_clear_1 : run243.r.part run243.make 13 13 = true := by decide +kernel
theorem run243_clear_2 : run243.r.part run243.make 26 13 = true := by decide +kernel
theorem run243_clear_3 : run243.r.part run243.make 39 13 = true := by decide +kernel
theorem run243_clear_4 : run243.r.part run243.make 52 13 = true := by decide +kernel
theorem run243_clear_5 : run243.r.part run243.make 65 13 = true := by decide +kernel
theorem run243_clear_6 : run243.r.part run243.make 78 13 = true := by decide +kernel
theorem run243_clear_7 : run243.r.part run243.make 91 13 = true := by decide +kernel
theorem run243_clear_8 : run243.r.part run243.make 104 13 = true := by decide +kernel
theorem run243_clear_9 : run243.r.part run243.make 117 11 = true := by decide +kernel
theorem run243_clear_01 : run243.r.part run243.make 0 26 = true :=
  Span.join run243_clear_0 run243_clear_1 rfl rfl
theorem run243_clear_02 : run243.r.part run243.make 0 39 = true :=
  Span.join run243_clear_01 run243_clear_2 rfl rfl
theorem run243_clear_03 : run243.r.part run243.make 0 52 = true :=
  Span.join run243_clear_02 run243_clear_3 rfl rfl
theorem run243_clear_04 : run243.r.part run243.make 0 65 = true :=
  Span.join run243_clear_03 run243_clear_4 rfl rfl
theorem run243_clear_05 : run243.r.part run243.make 0 78 = true :=
  Span.join run243_clear_04 run243_clear_5 rfl rfl
theorem run243_clear_06 : run243.r.part run243.make 0 91 = true :=
  Span.join run243_clear_05 run243_clear_6 rfl rfl
theorem run243_clear_07 : run243.r.part run243.make 0 104 = true :=
  Span.join run243_clear_06 run243_clear_7 rfl rfl
theorem run243_clear_08 : run243.r.part run243.make 0 117 = true :=
  Span.join run243_clear_07 run243_clear_8 rfl rfl
theorem run243_clear : run243.r.part run243.make 0 run243.r.count = true :=
  Span.join run243_clear_08 run243_clear_9 rfl rfl
theorem run244_clear_0 : run244.r.part run244.make 0 13 = true := by decide +kernel
theorem run244_clear_1 : run244.r.part run244.make 13 13 = true := by decide +kernel
theorem run244_clear_2 : run244.r.part run244.make 26 13 = true := by decide +kernel
theorem run244_clear_3 : run244.r.part run244.make 39 13 = true := by decide +kernel
theorem run244_clear_4 : run244.r.part run244.make 52 13 = true := by decide +kernel
theorem run244_clear_5 : run244.r.part run244.make 65 13 = true := by decide +kernel
theorem run244_clear_6 : run244.r.part run244.make 78 13 = true := by decide +kernel
theorem run244_clear_7 : run244.r.part run244.make 91 13 = true := by decide +kernel
theorem run244_clear_8 : run244.r.part run244.make 104 13 = true := by decide +kernel
theorem run244_clear_9 : run244.r.part run244.make 117 11 = true := by decide +kernel
theorem run244_clear_01 : run244.r.part run244.make 0 26 = true :=
  Span.join run244_clear_0 run244_clear_1 rfl rfl
theorem run244_clear_02 : run244.r.part run244.make 0 39 = true :=
  Span.join run244_clear_01 run244_clear_2 rfl rfl
theorem run244_clear_03 : run244.r.part run244.make 0 52 = true :=
  Span.join run244_clear_02 run244_clear_3 rfl rfl
theorem run244_clear_04 : run244.r.part run244.make 0 65 = true :=
  Span.join run244_clear_03 run244_clear_4 rfl rfl
theorem run244_clear_05 : run244.r.part run244.make 0 78 = true :=
  Span.join run244_clear_04 run244_clear_5 rfl rfl
theorem run244_clear_06 : run244.r.part run244.make 0 91 = true :=
  Span.join run244_clear_05 run244_clear_6 rfl rfl
theorem run244_clear_07 : run244.r.part run244.make 0 104 = true :=
  Span.join run244_clear_06 run244_clear_7 rfl rfl
theorem run244_clear_08 : run244.r.part run244.make 0 117 = true :=
  Span.join run244_clear_07 run244_clear_8 rfl rfl
theorem run244_clear : run244.r.part run244.make 0 run244.r.count = true :=
  Span.join run244_clear_08 run244_clear_9 rfl rfl
theorem run245_clear_0 : run245.r.part run245.make 0 13 = true := by decide +kernel
theorem run245_clear_1 : run245.r.part run245.make 13 13 = true := by decide +kernel
theorem run245_clear_2 : run245.r.part run245.make 26 13 = true := by decide +kernel
theorem run245_clear_3 : run245.r.part run245.make 39 13 = true := by decide +kernel
theorem run245_clear_4 : run245.r.part run245.make 52 13 = true := by decide +kernel
theorem run245_clear_5 : run245.r.part run245.make 65 13 = true := by decide +kernel
theorem run245_clear_6 : run245.r.part run245.make 78 13 = true := by decide +kernel
theorem run245_clear_7 : run245.r.part run245.make 91 13 = true := by decide +kernel
theorem run245_clear_8 : run245.r.part run245.make 104 13 = true := by decide +kernel
theorem run245_clear_9 : run245.r.part run245.make 117 11 = true := by decide +kernel
theorem run245_clear_01 : run245.r.part run245.make 0 26 = true :=
  Span.join run245_clear_0 run245_clear_1 rfl rfl
theorem run245_clear_02 : run245.r.part run245.make 0 39 = true :=
  Span.join run245_clear_01 run245_clear_2 rfl rfl
theorem run245_clear_03 : run245.r.part run245.make 0 52 = true :=
  Span.join run245_clear_02 run245_clear_3 rfl rfl
theorem run245_clear_04 : run245.r.part run245.make 0 65 = true :=
  Span.join run245_clear_03 run245_clear_4 rfl rfl
theorem run245_clear_05 : run245.r.part run245.make 0 78 = true :=
  Span.join run245_clear_04 run245_clear_5 rfl rfl
theorem run245_clear_06 : run245.r.part run245.make 0 91 = true :=
  Span.join run245_clear_05 run245_clear_6 rfl rfl
theorem run245_clear_07 : run245.r.part run245.make 0 104 = true :=
  Span.join run245_clear_06 run245_clear_7 rfl rfl
theorem run245_clear_08 : run245.r.part run245.make 0 117 = true :=
  Span.join run245_clear_07 run245_clear_8 rfl rfl
theorem run245_clear : run245.r.part run245.make 0 run245.r.count = true :=
  Span.join run245_clear_08 run245_clear_9 rfl rfl

end AsIf.Log1pDiv
