import AsIf.MathCore.Log1pDivRuns

/-! The sweeps of the function, part 8. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run113_clear_0 : run113.r.part run113.make 0 13 = true := by decide +kernel
theorem run113_clear_1 : run113.r.part run113.make 13 13 = true := by decide +kernel
theorem run113_clear_2 : run113.r.part run113.make 26 13 = true := by decide +kernel
theorem run113_clear_3 : run113.r.part run113.make 39 13 = true := by decide +kernel
theorem run113_clear_4 : run113.r.part run113.make 52 13 = true := by decide +kernel
theorem run113_clear_5 : run113.r.part run113.make 65 13 = true := by decide +kernel
theorem run113_clear_6 : run113.r.part run113.make 78 13 = true := by decide +kernel
theorem run113_clear_7 : run113.r.part run113.make 91 13 = true := by decide +kernel
theorem run113_clear_8 : run113.r.part run113.make 104 13 = true := by decide +kernel
theorem run113_clear_9 : run113.r.part run113.make 117 11 = true := by decide +kernel
theorem run113_clear_01 : run113.r.part run113.make 0 26 = true :=
  Span.join run113_clear_0 run113_clear_1 rfl rfl
theorem run113_clear_02 : run113.r.part run113.make 0 39 = true :=
  Span.join run113_clear_01 run113_clear_2 rfl rfl
theorem run113_clear_03 : run113.r.part run113.make 0 52 = true :=
  Span.join run113_clear_02 run113_clear_3 rfl rfl
theorem run113_clear_04 : run113.r.part run113.make 0 65 = true :=
  Span.join run113_clear_03 run113_clear_4 rfl rfl
theorem run113_clear_05 : run113.r.part run113.make 0 78 = true :=
  Span.join run113_clear_04 run113_clear_5 rfl rfl
theorem run113_clear_06 : run113.r.part run113.make 0 91 = true :=
  Span.join run113_clear_05 run113_clear_6 rfl rfl
theorem run113_clear_07 : run113.r.part run113.make 0 104 = true :=
  Span.join run113_clear_06 run113_clear_7 rfl rfl
theorem run113_clear_08 : run113.r.part run113.make 0 117 = true :=
  Span.join run113_clear_07 run113_clear_8 rfl rfl
theorem run113_clear : run113.r.part run113.make 0 run113.r.count = true :=
  Span.join run113_clear_08 run113_clear_9 rfl rfl
theorem run114_clear_0 : run114.r.part run114.make 0 13 = true := by decide +kernel
theorem run114_clear_1 : run114.r.part run114.make 13 13 = true := by decide +kernel
theorem run114_clear_2 : run114.r.part run114.make 26 13 = true := by decide +kernel
theorem run114_clear_3 : run114.r.part run114.make 39 13 = true := by decide +kernel
theorem run114_clear_4 : run114.r.part run114.make 52 13 = true := by decide +kernel
theorem run114_clear_5 : run114.r.part run114.make 65 13 = true := by decide +kernel
theorem run114_clear_6 : run114.r.part run114.make 78 13 = true := by decide +kernel
theorem run114_clear_7 : run114.r.part run114.make 91 13 = true := by decide +kernel
theorem run114_clear_8 : run114.r.part run114.make 104 13 = true := by decide +kernel
theorem run114_clear_9 : run114.r.part run114.make 117 11 = true := by decide +kernel
theorem run114_clear_01 : run114.r.part run114.make 0 26 = true :=
  Span.join run114_clear_0 run114_clear_1 rfl rfl
theorem run114_clear_02 : run114.r.part run114.make 0 39 = true :=
  Span.join run114_clear_01 run114_clear_2 rfl rfl
theorem run114_clear_03 : run114.r.part run114.make 0 52 = true :=
  Span.join run114_clear_02 run114_clear_3 rfl rfl
theorem run114_clear_04 : run114.r.part run114.make 0 65 = true :=
  Span.join run114_clear_03 run114_clear_4 rfl rfl
theorem run114_clear_05 : run114.r.part run114.make 0 78 = true :=
  Span.join run114_clear_04 run114_clear_5 rfl rfl
theorem run114_clear_06 : run114.r.part run114.make 0 91 = true :=
  Span.join run114_clear_05 run114_clear_6 rfl rfl
theorem run114_clear_07 : run114.r.part run114.make 0 104 = true :=
  Span.join run114_clear_06 run114_clear_7 rfl rfl
theorem run114_clear_08 : run114.r.part run114.make 0 117 = true :=
  Span.join run114_clear_07 run114_clear_8 rfl rfl
theorem run114_clear : run114.r.part run114.make 0 run114.r.count = true :=
  Span.join run114_clear_08 run114_clear_9 rfl rfl
theorem run115_clear_0 : run115.r.part run115.make 0 13 = true := by decide +kernel
theorem run115_clear_1 : run115.r.part run115.make 13 13 = true := by decide +kernel
theorem run115_clear_2 : run115.r.part run115.make 26 13 = true := by decide +kernel
theorem run115_clear_3 : run115.r.part run115.make 39 13 = true := by decide +kernel
theorem run115_clear_4 : run115.r.part run115.make 52 13 = true := by decide +kernel
theorem run115_clear_5 : run115.r.part run115.make 65 13 = true := by decide +kernel
theorem run115_clear_6 : run115.r.part run115.make 78 13 = true := by decide +kernel
theorem run115_clear_7 : run115.r.part run115.make 91 13 = true := by decide +kernel
theorem run115_clear_8 : run115.r.part run115.make 104 13 = true := by decide +kernel
theorem run115_clear_9 : run115.r.part run115.make 117 11 = true := by decide +kernel
theorem run115_clear_01 : run115.r.part run115.make 0 26 = true :=
  Span.join run115_clear_0 run115_clear_1 rfl rfl
theorem run115_clear_02 : run115.r.part run115.make 0 39 = true :=
  Span.join run115_clear_01 run115_clear_2 rfl rfl
theorem run115_clear_03 : run115.r.part run115.make 0 52 = true :=
  Span.join run115_clear_02 run115_clear_3 rfl rfl
theorem run115_clear_04 : run115.r.part run115.make 0 65 = true :=
  Span.join run115_clear_03 run115_clear_4 rfl rfl
theorem run115_clear_05 : run115.r.part run115.make 0 78 = true :=
  Span.join run115_clear_04 run115_clear_5 rfl rfl
theorem run115_clear_06 : run115.r.part run115.make 0 91 = true :=
  Span.join run115_clear_05 run115_clear_6 rfl rfl
theorem run115_clear_07 : run115.r.part run115.make 0 104 = true :=
  Span.join run115_clear_06 run115_clear_7 rfl rfl
theorem run115_clear_08 : run115.r.part run115.make 0 117 = true :=
  Span.join run115_clear_07 run115_clear_8 rfl rfl
theorem run115_clear : run115.r.part run115.make 0 run115.r.count = true :=
  Span.join run115_clear_08 run115_clear_9 rfl rfl
theorem run116_clear_0 : run116.r.part run116.make 0 13 = true := by decide +kernel
theorem run116_clear_1 : run116.r.part run116.make 13 13 = true := by decide +kernel
theorem run116_clear_2 : run116.r.part run116.make 26 13 = true := by decide +kernel
theorem run116_clear_3 : run116.r.part run116.make 39 13 = true := by decide +kernel
theorem run116_clear_4 : run116.r.part run116.make 52 13 = true := by decide +kernel
theorem run116_clear_5 : run116.r.part run116.make 65 13 = true := by decide +kernel
theorem run116_clear_6 : run116.r.part run116.make 78 13 = true := by decide +kernel
theorem run116_clear_7 : run116.r.part run116.make 91 13 = true := by decide +kernel
theorem run116_clear_8 : run116.r.part run116.make 104 13 = true := by decide +kernel
theorem run116_clear_9 : run116.r.part run116.make 117 11 = true := by decide +kernel
theorem run116_clear_01 : run116.r.part run116.make 0 26 = true :=
  Span.join run116_clear_0 run116_clear_1 rfl rfl
theorem run116_clear_02 : run116.r.part run116.make 0 39 = true :=
  Span.join run116_clear_01 run116_clear_2 rfl rfl
theorem run116_clear_03 : run116.r.part run116.make 0 52 = true :=
  Span.join run116_clear_02 run116_clear_3 rfl rfl
theorem run116_clear_04 : run116.r.part run116.make 0 65 = true :=
  Span.join run116_clear_03 run116_clear_4 rfl rfl
theorem run116_clear_05 : run116.r.part run116.make 0 78 = true :=
  Span.join run116_clear_04 run116_clear_5 rfl rfl
theorem run116_clear_06 : run116.r.part run116.make 0 91 = true :=
  Span.join run116_clear_05 run116_clear_6 rfl rfl
theorem run116_clear_07 : run116.r.part run116.make 0 104 = true :=
  Span.join run116_clear_06 run116_clear_7 rfl rfl
theorem run116_clear_08 : run116.r.part run116.make 0 117 = true :=
  Span.join run116_clear_07 run116_clear_8 rfl rfl
theorem run116_clear : run116.r.part run116.make 0 run116.r.count = true :=
  Span.join run116_clear_08 run116_clear_9 rfl rfl

end AsIf.Log1pDiv
