import AsIf.MathCore.Log1pDivRuns

/-! The sweeps of the function, part 34. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run246_clear_0 : run246.r.part run246.make 0 13 = true := by decide +kernel
theorem run246_clear_1 : run246.r.part run246.make 13 13 = true := by decide +kernel
theorem run246_clear_2 : run246.r.part run246.make 26 13 = true := by decide +kernel
theorem run246_clear_3 : run246.r.part run246.make 39 13 = true := by decide +kernel
theorem run246_clear_4 : run246.r.part run246.make 52 13 = true := by decide +kernel
theorem run246_clear_5 : run246.r.part run246.make 65 13 = true := by decide +kernel
theorem run246_clear_6 : run246.r.part run246.make 78 13 = true := by decide +kernel
theorem run246_clear_7 : run246.r.part run246.make 91 13 = true := by decide +kernel
theorem run246_clear_8 : run246.r.part run246.make 104 13 = true := by decide +kernel
theorem run246_clear_9 : run246.r.part run246.make 117 11 = true := by decide +kernel
theorem run246_clear_01 : run246.r.part run246.make 0 26 = true :=
  Span.join run246_clear_0 run246_clear_1 rfl rfl
theorem run246_clear_02 : run246.r.part run246.make 0 39 = true :=
  Span.join run246_clear_01 run246_clear_2 rfl rfl
theorem run246_clear_03 : run246.r.part run246.make 0 52 = true :=
  Span.join run246_clear_02 run246_clear_3 rfl rfl
theorem run246_clear_04 : run246.r.part run246.make 0 65 = true :=
  Span.join run246_clear_03 run246_clear_4 rfl rfl
theorem run246_clear_05 : run246.r.part run246.make 0 78 = true :=
  Span.join run246_clear_04 run246_clear_5 rfl rfl
theorem run246_clear_06 : run246.r.part run246.make 0 91 = true :=
  Span.join run246_clear_05 run246_clear_6 rfl rfl
theorem run246_clear_07 : run246.r.part run246.make 0 104 = true :=
  Span.join run246_clear_06 run246_clear_7 rfl rfl
theorem run246_clear_08 : run246.r.part run246.make 0 117 = true :=
  Span.join run246_clear_07 run246_clear_8 rfl rfl
theorem run246_clear : run246.r.part run246.make 0 run246.r.count = true :=
  Span.join run246_clear_08 run246_clear_9 rfl rfl
theorem run247_clear_0 : run247.r.part run247.make 0 13 = true := by decide +kernel
theorem run247_clear_1 : run247.r.part run247.make 13 13 = true := by decide +kernel
theorem run247_clear_2 : run247.r.part run247.make 26 13 = true := by decide +kernel
theorem run247_clear_3 : run247.r.part run247.make 39 13 = true := by decide +kernel
theorem run247_clear_4 : run247.r.part run247.make 52 13 = true := by decide +kernel
theorem run247_clear_5 : run247.r.part run247.make 65 13 = true := by decide +kernel
theorem run247_clear_6 : run247.r.part run247.make 78 13 = true := by decide +kernel
theorem run247_clear_7 : run247.r.part run247.make 91 13 = true := by decide +kernel
theorem run247_clear_8 : run247.r.part run247.make 104 13 = true := by decide +kernel
theorem run247_clear_9 : run247.r.part run247.make 117 11 = true := by decide +kernel
theorem run247_clear_01 : run247.r.part run247.make 0 26 = true :=
  Span.join run247_clear_0 run247_clear_1 rfl rfl
theorem run247_clear_02 : run247.r.part run247.make 0 39 = true :=
  Span.join run247_clear_01 run247_clear_2 rfl rfl
theorem run247_clear_03 : run247.r.part run247.make 0 52 = true :=
  Span.join run247_clear_02 run247_clear_3 rfl rfl
theorem run247_clear_04 : run247.r.part run247.make 0 65 = true :=
  Span.join run247_clear_03 run247_clear_4 rfl rfl
theorem run247_clear_05 : run247.r.part run247.make 0 78 = true :=
  Span.join run247_clear_04 run247_clear_5 rfl rfl
theorem run247_clear_06 : run247.r.part run247.make 0 91 = true :=
  Span.join run247_clear_05 run247_clear_6 rfl rfl
theorem run247_clear_07 : run247.r.part run247.make 0 104 = true :=
  Span.join run247_clear_06 run247_clear_7 rfl rfl
theorem run247_clear_08 : run247.r.part run247.make 0 117 = true :=
  Span.join run247_clear_07 run247_clear_8 rfl rfl
theorem run247_clear : run247.r.part run247.make 0 run247.r.count = true :=
  Span.join run247_clear_08 run247_clear_9 rfl rfl
theorem run248_clear_0 : run248.r.part run248.make 0 12 = true := by decide +kernel
theorem run248_clear_1 : run248.r.part run248.make 12 12 = true := by decide +kernel
theorem run248_clear_2 : run248.r.part run248.make 24 12 = true := by decide +kernel
theorem run248_clear_3 : run248.r.part run248.make 36 9 = true := by decide +kernel
theorem run248_clear_01 : run248.r.part run248.make 0 24 = true :=
  Span.join run248_clear_0 run248_clear_1 rfl rfl
theorem run248_clear_02 : run248.r.part run248.make 0 36 = true :=
  Span.join run248_clear_01 run248_clear_2 rfl rfl
theorem run248_clear : run248.r.part run248.make 0 run248.r.count = true :=
  Span.join run248_clear_02 run248_clear_3 rfl rfl
theorem run249_clear : run249.r.part run249.make 0 run249.r.count = true := by decide +kernel
theorem run250_clear : run250.r.part run250.make 0 run250.r.count = true := by decide +kernel
theorem run251_clear_0 : run251.r.part run251.make 0 14 = true := by decide +kernel
theorem run251_clear_1 : run251.r.part run251.make 14 14 = true := by decide +kernel
theorem run251_clear_2 : run251.r.part run251.make 28 14 = true := by decide +kernel
theorem run251_clear_3 : run251.r.part run251.make 42 14 = true := by decide +kernel
theorem run251_clear_4 : run251.r.part run251.make 56 14 = true := by decide +kernel
theorem run251_clear_5 : run251.r.part run251.make 70 12 = true := by decide +kernel
theorem run251_clear_01 : run251.r.part run251.make 0 28 = true :=
  Span.join run251_clear_0 run251_clear_1 rfl rfl
theorem run251_clear_02 : run251.r.part run251.make 0 42 = true :=
  Span.join run251_clear_01 run251_clear_2 rfl rfl
theorem run251_clear_03 : run251.r.part run251.make 0 56 = true :=
  Span.join run251_clear_02 run251_clear_3 rfl rfl
theorem run251_clear_04 : run251.r.part run251.make 0 70 = true :=
  Span.join run251_clear_03 run251_clear_4 rfl rfl
theorem run251_clear : run251.r.part run251.make 0 run251.r.count = true :=
  Span.join run251_clear_04 run251_clear_5 rfl rfl
theorem run252_clear_0 : run252.r.part run252.make 0 13 = true := by decide +kernel
theorem run252_clear_1 : run252.r.part run252.make 13 13 = true := by decide +kernel
theorem run252_clear_2 : run252.r.part run252.make 26 13 = true := by decide +kernel
theorem run252_clear_3 : run252.r.part run252.make 39 13 = true := by decide +kernel
theorem run252_clear_4 : run252.r.part run252.make 52 13 = true := by decide +kernel
theorem run252_clear_5 : run252.r.part run252.make 65 13 = true := by decide +kernel
theorem run252_clear_6 : run252.r.part run252.make 78 13 = true := by decide +kernel
theorem run252_clear_7 : run252.r.part run252.make 91 13 = true := by decide +kernel
theorem run252_clear_8 : run252.r.part run252.make 104 13 = true := by decide +kernel
theorem run252_clear_9 : run252.r.part run252.make 117 11 = true := by decide +kernel
theorem run252_clear_01 : run252.r.part run252.make 0 26 = true :=
  Span.join run252_clear_0 run252_clear_1 rfl rfl
theorem run252_clear_02 : run252.r.part run252.make 0 39 = true :=
  Span.join run252_clear_01 run252_clear_2 rfl rfl
theorem run252_clear_03 : run252.r.part run252.make 0 52 = true :=
  Span.join run252_clear_02 run252_clear_3 rfl rfl
theorem run252_clear_04 : run252.r.part run252.make 0 65 = true :=
  Span.join run252_clear_03 run252_clear_4 rfl rfl
theorem run252_clear_05 : run252.r.part run252.make 0 78 = true :=
  Span.join run252_clear_04 run252_clear_5 rfl rfl
theorem run252_clear_06 : run252.r.part run252.make 0 91 = true :=
  Span.join run252_clear_05 run252_clear_6 rfl rfl
theorem run252_clear_07 : run252.r.part run252.make 0 104 = true :=
  Span.join run252_clear_06 run252_clear_7 rfl rfl
theorem run252_clear_08 : run252.r.part run252.make 0 117 = true :=
  Span.join run252_clear_07 run252_clear_8 rfl rfl
theorem run252_clear : run252.r.part run252.make 0 run252.r.count = true :=
  Span.join run252_clear_08 run252_clear_9 rfl rfl

end AsIf.Log1pDiv
