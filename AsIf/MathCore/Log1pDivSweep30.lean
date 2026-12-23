import AsIf.MathCore.Log1pDivRuns

/-! The sweeps of the function, part 30. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run217_clear_0 : run217.r.part run217.make 0 13 = true := by decide +kernel
theorem run217_clear_1 : run217.r.part run217.make 13 13 = true := by decide +kernel
theorem run217_clear_2 : run217.r.part run217.make 26 13 = true := by decide +kernel
theorem run217_clear_3 : run217.r.part run217.make 39 13 = true := by decide +kernel
theorem run217_clear_4 : run217.r.part run217.make 52 13 = true := by decide +kernel
theorem run217_clear_5 : run217.r.part run217.make 65 13 = true := by decide +kernel
theorem run217_clear_6 : run217.r.part run217.make 78 13 = true := by decide +kernel
theorem run217_clear_7 : run217.r.part run217.make 91 13 = true := by decide +kernel
theorem run217_clear_8 : run217.r.part run217.make 104 13 = true := by decide +kernel
theorem run217_clear_9 : run217.r.part run217.make 117 11 = true := by decide +kernel
theorem run217_clear_01 : run217.r.part run217.make 0 26 = true :=
  Span.join run217_clear_0 run217_clear_1 rfl rfl
theorem run217_clear_02 : run217.r.part run217.make 0 39 = true :=
  Span.join run217_clear_01 run217_clear_2 rfl rfl
theorem run217_clear_03 : run217.r.part run217.make 0 52 = true :=
  Span.join run217_clear_02 run217_clear_3 rfl rfl
theorem run217_clear_04 : run217.r.part run217.make 0 65 = true :=
  Span.join run217_clear_03 run217_clear_4 rfl rfl
theorem run217_clear_05 : run217.r.part run217.make 0 78 = true :=
  Span.join run217_clear_04 run217_clear_5 rfl rfl
theorem run217_clear_06 : run217.r.part run217.make 0 91 = true :=
  Span.join run217_clear_05 run217_clear_6 rfl rfl
theorem run217_clear_07 : run217.r.part run217.make 0 104 = true :=
  Span.join run217_clear_06 run217_clear_7 rfl rfl
theorem run217_clear_08 : run217.r.part run217.make 0 117 = true :=
  Span.join run217_clear_07 run217_clear_8 rfl rfl
theorem run217_clear : run217.r.part run217.make 0 run217.r.count = true :=
  Span.join run217_clear_08 run217_clear_9 rfl rfl
theorem run218_clear_0 : run218.r.part run218.make 0 13 = true := by decide +kernel
theorem run218_clear_1 : run218.r.part run218.make 13 13 = true := by decide +kernel
theorem run218_clear_2 : run218.r.part run218.make 26 13 = true := by decide +kernel
theorem run218_clear_3 : run218.r.part run218.make 39 13 = true := by decide +kernel
theorem run218_clear_4 : run218.r.part run218.make 52 13 = true := by decide +kernel
theorem run218_clear_5 : run218.r.part run218.make 65 13 = true := by decide +kernel
theorem run218_clear_6 : run218.r.part run218.make 78 13 = true := by decide +kernel
theorem run218_clear_7 : run218.r.part run218.make 91 13 = true := by decide +kernel
theorem run218_clear_8 : run218.r.part run218.make 104 13 = true := by decide +kernel
theorem run218_clear_9 : run218.r.part run218.make 117 11 = true := by decide +kernel
theorem run218_clear_01 : run218.r.part run218.make 0 26 = true :=
  Span.join run218_clear_0 run218_clear_1 rfl rfl
theorem run218_clear_02 : run218.r.part run218.make 0 39 = true :=
  Span.join run218_clear_01 run218_clear_2 rfl rfl
theorem run218_clear_03 : run218.r.part run218.make 0 52 = true :=
  Span.join run218_clear_02 run218_clear_3 rfl rfl
theorem run218_clear_04 : run218.r.part run218.make 0 65 = true :=
  Span.join run218_clear_03 run218_clear_4 rfl rfl
theorem run218_clear_05 : run218.r.part run218.make 0 78 = true :=
  Span.join run218_clear_04 run218_clear_5 rfl rfl
theorem run218_clear_06 : run218.r.part run218.make 0 91 = true :=
  Span.join run218_clear_05 run218_clear_6 rfl rfl
theorem run218_clear_07 : run218.r.part run218.make 0 104 = true :=
  Span.join run218_clear_06 run218_clear_7 rfl rfl
theorem run218_clear_08 : run218.r.part run218.make 0 117 = true :=
  Span.join run218_clear_07 run218_clear_8 rfl rfl
theorem run218_clear : run218.r.part run218.make 0 run218.r.count = true :=
  Span.join run218_clear_08 run218_clear_9 rfl rfl
theorem run219_clear_0 : run219.r.part run219.make 0 13 = true := by decide +kernel
theorem run219_clear_1 : run219.r.part run219.make 13 13 = true := by decide +kernel
theorem run219_clear_2 : run219.r.part run219.make 26 13 = true := by decide +kernel
theorem run219_clear_3 : run219.r.part run219.make 39 13 = true := by decide +kernel
theorem run219_clear_4 : run219.r.part run219.make 52 13 = true := by decide +kernel
theorem run219_clear_5 : run219.r.part run219.make 65 13 = true := by decide +kernel
theorem run219_clear_6 : run219.r.part run219.make 78 13 = true := by decide +kernel
theorem run219_clear_7 : run219.r.part run219.make 91 13 = true := by decide +kernel
theorem run219_clear_8 : run219.r.part run219.make 104 13 = true := by decide +kernel
theorem run219_clear_9 : run219.r.part run219.make 117 11 = true := by decide +kernel
theorem run219_clear_01 : run219.r.part run219.make 0 26 = true :=
  Span.join run219_clear_0 run219_clear_1 rfl rfl
theorem run219_clear_02 : run219.r.part run219.make 0 39 = true :=
  Span.join run219_clear_01 run219_clear_2 rfl rfl
theorem run219_clear_03 : run219.r.part run219.make 0 52 = true :=
  Span.join run219_clear_02 run219_clear_3 rfl rfl
theorem run219_clear_04 : run219.r.part run219.make 0 65 = true :=
  Span.join run219_clear_03 run219_clear_4 rfl rfl
theorem run219_clear_05 : run219.r.part run219.make 0 78 = true :=
  Span.join run219_clear_04 run219_clear_5 rfl rfl
theorem run219_clear_06 : run219.r.part run219.make 0 91 = true :=
  Span.join run219_clear_05 run219_clear_6 rfl rfl
theorem run219_clear_07 : run219.r.part run219.make 0 104 = true :=
  Span.join run219_clear_06 run219_clear_7 rfl rfl
theorem run219_clear_08 : run219.r.part run219.make 0 117 = true :=
  Span.join run219_clear_07 run219_clear_8 rfl rfl
theorem run219_clear : run219.r.part run219.make 0 run219.r.count = true :=
  Span.join run219_clear_08 run219_clear_9 rfl rfl
theorem run220_clear_0 : run220.r.part run220.make 0 12 = true := by decide +kernel
theorem run220_clear_1 : run220.r.part run220.make 12 12 = true := by decide +kernel
theorem run220_clear : run220.r.part run220.make 0 run220.r.count = true :=
  Span.join run220_clear_0 run220_clear_1 rfl rfl
theorem run221_clear : run221.r.part run221.make 0 run221.r.count = true := by decide +kernel
theorem run222_clear : run222.r.part run222.make 0 run222.r.count = true := by decide +kernel
theorem run223_clear_0 : run223.r.part run223.make 0 13 = true := by decide +kernel
theorem run223_clear_1 : run223.r.part run223.make 13 13 = true := by decide +kernel
theorem run223_clear_2 : run223.r.part run223.make 26 13 = true := by decide +kernel
theorem run223_clear_3 : run223.r.part run223.make 39 13 = true := by decide +kernel
theorem run223_clear_4 : run223.r.part run223.make 52 13 = true := by decide +kernel
theorem run223_clear_5 : run223.r.part run223.make 65 13 = true := by decide +kernel
theorem run223_clear_6 : run223.r.part run223.make 78 13 = true := by decide +kernel
theorem run223_clear_7 : run223.r.part run223.make 91 12 = true := by decide +kernel
theorem run223_clear_01 : run223.r.part run223.make 0 26 = true :=
  Span.join run223_clear_0 run223_clear_1 rfl rfl
theorem run223_clear_02 : run223.r.part run223.make 0 39 = true :=
  Span.join run223_clear_01 run223_clear_2 rfl rfl
theorem run223_clear_03 : run223.r.part run223.make 0 52 = true :=
  Span.join run223_clear_02 run223_clear_3 rfl rfl
theorem run223_clear_04 : run223.r.part run223.make 0 65 = true :=
  Span.join run223_clear_03 run223_clear_4 rfl rfl
theorem run223_clear_05 : run223.r.part run223.make 0 78 = true :=
  Span.join run223_clear_04 run223_clear_5 rfl rfl
theorem run223_clear_06 : run223.r.part run223.make 0 91 = true :=
  Span.join run223_clear_05 run223_clear_6 rfl rfl
theorem run223_clear : run223.r.part run223.make 0 run223.r.count = true :=
  Span.join run223_clear_06 run223_clear_7 rfl rfl

end AsIf.Log1pDiv
