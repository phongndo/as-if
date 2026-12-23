import AsIf.MathCore.Log1pDivRuns

/-! The sweeps of the function, part 24. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run193_clear_0 : run193.r.part run193.make 0 13 = true := by decide +kernel
theorem run193_clear_1 : run193.r.part run193.make 13 13 = true := by decide +kernel
theorem run193_clear_2 : run193.r.part run193.make 26 13 = true := by decide +kernel
theorem run193_clear_3 : run193.r.part run193.make 39 13 = true := by decide +kernel
theorem run193_clear_4 : run193.r.part run193.make 52 13 = true := by decide +kernel
theorem run193_clear_5 : run193.r.part run193.make 65 13 = true := by decide +kernel
theorem run193_clear_6 : run193.r.part run193.make 78 13 = true := by decide +kernel
theorem run193_clear_7 : run193.r.part run193.make 91 13 = true := by decide +kernel
theorem run193_clear_8 : run193.r.part run193.make 104 13 = true := by decide +kernel
theorem run193_clear_9 : run193.r.part run193.make 117 11 = true := by decide +kernel
theorem run193_clear_01 : run193.r.part run193.make 0 26 = true :=
  Span.join run193_clear_0 run193_clear_1 rfl rfl
theorem run193_clear_02 : run193.r.part run193.make 0 39 = true :=
  Span.join run193_clear_01 run193_clear_2 rfl rfl
theorem run193_clear_03 : run193.r.part run193.make 0 52 = true :=
  Span.join run193_clear_02 run193_clear_3 rfl rfl
theorem run193_clear_04 : run193.r.part run193.make 0 65 = true :=
  Span.join run193_clear_03 run193_clear_4 rfl rfl
theorem run193_clear_05 : run193.r.part run193.make 0 78 = true :=
  Span.join run193_clear_04 run193_clear_5 rfl rfl
theorem run193_clear_06 : run193.r.part run193.make 0 91 = true :=
  Span.join run193_clear_05 run193_clear_6 rfl rfl
theorem run193_clear_07 : run193.r.part run193.make 0 104 = true :=
  Span.join run193_clear_06 run193_clear_7 rfl rfl
theorem run193_clear_08 : run193.r.part run193.make 0 117 = true :=
  Span.join run193_clear_07 run193_clear_8 rfl rfl
theorem run193_clear : run193.r.part run193.make 0 run193.r.count = true :=
  Span.join run193_clear_08 run193_clear_9 rfl rfl
theorem run194_clear_0 : run194.r.part run194.make 0 13 = true := by decide +kernel
theorem run194_clear_1 : run194.r.part run194.make 13 13 = true := by decide +kernel
theorem run194_clear_2 : run194.r.part run194.make 26 13 = true := by decide +kernel
theorem run194_clear_3 : run194.r.part run194.make 39 13 = true := by decide +kernel
theorem run194_clear_4 : run194.r.part run194.make 52 13 = true := by decide +kernel
theorem run194_clear_5 : run194.r.part run194.make 65 13 = true := by decide +kernel
theorem run194_clear_6 : run194.r.part run194.make 78 13 = true := by decide +kernel
theorem run194_clear_7 : run194.r.part run194.make 91 13 = true := by decide +kernel
theorem run194_clear_8 : run194.r.part run194.make 104 13 = true := by decide +kernel
theorem run194_clear_9 : run194.r.part run194.make 117 11 = true := by decide +kernel
theorem run194_clear_01 : run194.r.part run194.make 0 26 = true :=
  Span.join run194_clear_0 run194_clear_1 rfl rfl
theorem run194_clear_02 : run194.r.part run194.make 0 39 = true :=
  Span.join run194_clear_01 run194_clear_2 rfl rfl
theorem run194_clear_03 : run194.r.part run194.make 0 52 = true :=
  Span.join run194_clear_02 run194_clear_3 rfl rfl
theorem run194_clear_04 : run194.r.part run194.make 0 65 = true :=
  Span.join run194_clear_03 run194_clear_4 rfl rfl
theorem run194_clear_05 : run194.r.part run194.make 0 78 = true :=
  Span.join run194_clear_04 run194_clear_5 rfl rfl
theorem run194_clear_06 : run194.r.part run194.make 0 91 = true :=
  Span.join run194_clear_05 run194_clear_6 rfl rfl
theorem run194_clear_07 : run194.r.part run194.make 0 104 = true :=
  Span.join run194_clear_06 run194_clear_7 rfl rfl
theorem run194_clear_08 : run194.r.part run194.make 0 117 = true :=
  Span.join run194_clear_07 run194_clear_8 rfl rfl
theorem run194_clear : run194.r.part run194.make 0 run194.r.count = true :=
  Span.join run194_clear_08 run194_clear_9 rfl rfl
theorem run195_clear_0 : run195.r.part run195.make 0 13 = true := by decide +kernel
theorem run195_clear_1 : run195.r.part run195.make 13 13 = true := by decide +kernel
theorem run195_clear_2 : run195.r.part run195.make 26 13 = true := by decide +kernel
theorem run195_clear_3 : run195.r.part run195.make 39 13 = true := by decide +kernel
theorem run195_clear_4 : run195.r.part run195.make 52 13 = true := by decide +kernel
theorem run195_clear_5 : run195.r.part run195.make 65 13 = true := by decide +kernel
theorem run195_clear_6 : run195.r.part run195.make 78 13 = true := by decide +kernel
theorem run195_clear_7 : run195.r.part run195.make 91 13 = true := by decide +kernel
theorem run195_clear_8 : run195.r.part run195.make 104 13 = true := by decide +kernel
theorem run195_clear_9 : run195.r.part run195.make 117 11 = true := by decide +kernel
theorem run195_clear_01 : run195.r.part run195.make 0 26 = true :=
  Span.join run195_clear_0 run195_clear_1 rfl rfl
theorem run195_clear_02 : run195.r.part run195.make 0 39 = true :=
  Span.join run195_clear_01 run195_clear_2 rfl rfl
theorem run195_clear_03 : run195.r.part run195.make 0 52 = true :=
  Span.join run195_clear_02 run195_clear_3 rfl rfl
theorem run195_clear_04 : run195.r.part run195.make 0 65 = true :=
  Span.join run195_clear_03 run195_clear_4 rfl rfl
theorem run195_clear_05 : run195.r.part run195.make 0 78 = true :=
  Span.join run195_clear_04 run195_clear_5 rfl rfl
theorem run195_clear_06 : run195.r.part run195.make 0 91 = true :=
  Span.join run195_clear_05 run195_clear_6 rfl rfl
theorem run195_clear_07 : run195.r.part run195.make 0 104 = true :=
  Span.join run195_clear_06 run195_clear_7 rfl rfl
theorem run195_clear_08 : run195.r.part run195.make 0 117 = true :=
  Span.join run195_clear_07 run195_clear_8 rfl rfl
theorem run195_clear : run195.r.part run195.make 0 run195.r.count = true :=
  Span.join run195_clear_08 run195_clear_9 rfl rfl
theorem run196_clear_0 : run196.r.part run196.make 0 13 = true := by decide +kernel
theorem run196_clear_1 : run196.r.part run196.make 13 13 = true := by decide +kernel
theorem run196_clear_2 : run196.r.part run196.make 26 13 = true := by decide +kernel
theorem run196_clear_3 : run196.r.part run196.make 39 13 = true := by decide +kernel
theorem run196_clear_4 : run196.r.part run196.make 52 13 = true := by decide +kernel
theorem run196_clear_5 : run196.r.part run196.make 65 13 = true := by decide +kernel
theorem run196_clear_6 : run196.r.part run196.make 78 13 = true := by decide +kernel
theorem run196_clear_7 : run196.r.part run196.make 91 13 = true := by decide +kernel
theorem run196_clear_8 : run196.r.part run196.make 104 13 = true := by decide +kernel
theorem run196_clear_9 : run196.r.part run196.make 117 11 = true := by decide +kernel
theorem run196_clear_01 : run196.r.part run196.make 0 26 = true :=
  Span.join run196_clear_0 run196_clear_1 rfl rfl
theorem run196_clear_02 : run196.r.part run196.make 0 39 = true :=
  Span.join run196_clear_01 run196_clear_2 rfl rfl
theorem run196_clear_03 : run196.r.part run196.make 0 52 = true :=
  Span.join run196_clear_02 run196_clear_3 rfl rfl
theorem run196_clear_04 : run196.r.part run196.make 0 65 = true :=
  Span.join run196_clear_03 run196_clear_4 rfl rfl
theorem run196_clear_05 : run196.r.part run196.make 0 78 = true :=
  Span.join run196_clear_04 run196_clear_5 rfl rfl
theorem run196_clear_06 : run196.r.part run196.make 0 91 = true :=
  Span.join run196_clear_05 run196_clear_6 rfl rfl
theorem run196_clear_07 : run196.r.part run196.make 0 104 = true :=
  Span.join run196_clear_06 run196_clear_7 rfl rfl
theorem run196_clear_08 : run196.r.part run196.make 0 117 = true :=
  Span.join run196_clear_07 run196_clear_8 rfl rfl
theorem run196_clear : run196.r.part run196.make 0 run196.r.count = true :=
  Span.join run196_clear_08 run196_clear_9 rfl rfl

end AsIf.Log1pDiv
