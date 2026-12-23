import AsIf.MathCore.Log1pDivRuns

/-! The sweeps of the function, part 5. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run98_clear_0 : run98.r.part run98.make 0 13 = true := by decide +kernel
theorem run98_clear_1 : run98.r.part run98.make 13 13 = true := by decide +kernel
theorem run98_clear_2 : run98.r.part run98.make 26 13 = true := by decide +kernel
theorem run98_clear_3 : run98.r.part run98.make 39 13 = true := by decide +kernel
theorem run98_clear_4 : run98.r.part run98.make 52 13 = true := by decide +kernel
theorem run98_clear_5 : run98.r.part run98.make 65 13 = true := by decide +kernel
theorem run98_clear_6 : run98.r.part run98.make 78 13 = true := by decide +kernel
theorem run98_clear_7 : run98.r.part run98.make 91 13 = true := by decide +kernel
theorem run98_clear_8 : run98.r.part run98.make 104 13 = true := by decide +kernel
theorem run98_clear_9 : run98.r.part run98.make 117 10 = true := by decide +kernel
theorem run98_clear_01 : run98.r.part run98.make 0 26 = true :=
  Span.join run98_clear_0 run98_clear_1 rfl rfl
theorem run98_clear_02 : run98.r.part run98.make 0 39 = true :=
  Span.join run98_clear_01 run98_clear_2 rfl rfl
theorem run98_clear_03 : run98.r.part run98.make 0 52 = true :=
  Span.join run98_clear_02 run98_clear_3 rfl rfl
theorem run98_clear_04 : run98.r.part run98.make 0 65 = true :=
  Span.join run98_clear_03 run98_clear_4 rfl rfl
theorem run98_clear_05 : run98.r.part run98.make 0 78 = true :=
  Span.join run98_clear_04 run98_clear_5 rfl rfl
theorem run98_clear_06 : run98.r.part run98.make 0 91 = true :=
  Span.join run98_clear_05 run98_clear_6 rfl rfl
theorem run98_clear_07 : run98.r.part run98.make 0 104 = true :=
  Span.join run98_clear_06 run98_clear_7 rfl rfl
theorem run98_clear_08 : run98.r.part run98.make 0 117 = true :=
  Span.join run98_clear_07 run98_clear_8 rfl rfl
theorem run98_clear : run98.r.part run98.make 0 run98.r.count = true :=
  Span.join run98_clear_08 run98_clear_9 rfl rfl
theorem run99_clear : run99.r.part run99.make 0 run99.r.count = true := by decide +kernel
theorem run100_clear_0 : run100.r.part run100.make 0 13 = true := by decide +kernel
theorem run100_clear_1 : run100.r.part run100.make 13 13 = true := by decide +kernel
theorem run100_clear_2 : run100.r.part run100.make 26 13 = true := by decide +kernel
theorem run100_clear_3 : run100.r.part run100.make 39 13 = true := by decide +kernel
theorem run100_clear_4 : run100.r.part run100.make 52 13 = true := by decide +kernel
theorem run100_clear_5 : run100.r.part run100.make 65 13 = true := by decide +kernel
theorem run100_clear_6 : run100.r.part run100.make 78 13 = true := by decide +kernel
theorem run100_clear_7 : run100.r.part run100.make 91 13 = true := by decide +kernel
theorem run100_clear_8 : run100.r.part run100.make 104 13 = true := by decide +kernel
theorem run100_clear_9 : run100.r.part run100.make 117 11 = true := by decide +kernel
theorem run100_clear_01 : run100.r.part run100.make 0 26 = true :=
  Span.join run100_clear_0 run100_clear_1 rfl rfl
theorem run100_clear_02 : run100.r.part run100.make 0 39 = true :=
  Span.join run100_clear_01 run100_clear_2 rfl rfl
theorem run100_clear_03 : run100.r.part run100.make 0 52 = true :=
  Span.join run100_clear_02 run100_clear_3 rfl rfl
theorem run100_clear_04 : run100.r.part run100.make 0 65 = true :=
  Span.join run100_clear_03 run100_clear_4 rfl rfl
theorem run100_clear_05 : run100.r.part run100.make 0 78 = true :=
  Span.join run100_clear_04 run100_clear_5 rfl rfl
theorem run100_clear_06 : run100.r.part run100.make 0 91 = true :=
  Span.join run100_clear_05 run100_clear_6 rfl rfl
theorem run100_clear_07 : run100.r.part run100.make 0 104 = true :=
  Span.join run100_clear_06 run100_clear_7 rfl rfl
theorem run100_clear_08 : run100.r.part run100.make 0 117 = true :=
  Span.join run100_clear_07 run100_clear_8 rfl rfl
theorem run100_clear : run100.r.part run100.make 0 run100.r.count = true :=
  Span.join run100_clear_08 run100_clear_9 rfl rfl
theorem run101_clear : run101.r.part run101.make 0 run101.r.count = true := by decide +kernel
theorem run102_clear_0 : run102.r.part run102.make 0 13 = true := by decide +kernel
theorem run102_clear_1 : run102.r.part run102.make 13 13 = true := by decide +kernel
theorem run102_clear_2 : run102.r.part run102.make 26 13 = true := by decide +kernel
theorem run102_clear_3 : run102.r.part run102.make 39 13 = true := by decide +kernel
theorem run102_clear_4 : run102.r.part run102.make 52 13 = true := by decide +kernel
theorem run102_clear_5 : run102.r.part run102.make 65 13 = true := by decide +kernel
theorem run102_clear_6 : run102.r.part run102.make 78 13 = true := by decide +kernel
theorem run102_clear_7 : run102.r.part run102.make 91 13 = true := by decide +kernel
theorem run102_clear_8 : run102.r.part run102.make 104 13 = true := by decide +kernel
theorem run102_clear_9 : run102.r.part run102.make 117 11 = true := by decide +kernel
theorem run102_clear_01 : run102.r.part run102.make 0 26 = true :=
  Span.join run102_clear_0 run102_clear_1 rfl rfl
theorem run102_clear_02 : run102.r.part run102.make 0 39 = true :=
  Span.join run102_clear_01 run102_clear_2 rfl rfl
theorem run102_clear_03 : run102.r.part run102.make 0 52 = true :=
  Span.join run102_clear_02 run102_clear_3 rfl rfl
theorem run102_clear_04 : run102.r.part run102.make 0 65 = true :=
  Span.join run102_clear_03 run102_clear_4 rfl rfl
theorem run102_clear_05 : run102.r.part run102.make 0 78 = true :=
  Span.join run102_clear_04 run102_clear_5 rfl rfl
theorem run102_clear_06 : run102.r.part run102.make 0 91 = true :=
  Span.join run102_clear_05 run102_clear_6 rfl rfl
theorem run102_clear_07 : run102.r.part run102.make 0 104 = true :=
  Span.join run102_clear_06 run102_clear_7 rfl rfl
theorem run102_clear_08 : run102.r.part run102.make 0 117 = true :=
  Span.join run102_clear_07 run102_clear_8 rfl rfl
theorem run102_clear : run102.r.part run102.make 0 run102.r.count = true :=
  Span.join run102_clear_08 run102_clear_9 rfl rfl
theorem run103_clear : run103.r.part run103.make 0 run103.r.count = true := by decide +kernel
theorem run104_clear_0 : run104.r.part run104.make 0 13 = true := by decide +kernel
theorem run104_clear_1 : run104.r.part run104.make 13 13 = true := by decide +kernel
theorem run104_clear_2 : run104.r.part run104.make 26 13 = true := by decide +kernel
theorem run104_clear_3 : run104.r.part run104.make 39 13 = true := by decide +kernel
theorem run104_clear_4 : run104.r.part run104.make 52 13 = true := by decide +kernel
theorem run104_clear_5 : run104.r.part run104.make 65 13 = true := by decide +kernel
theorem run104_clear_6 : run104.r.part run104.make 78 13 = true := by decide +kernel
theorem run104_clear_7 : run104.r.part run104.make 91 13 = true := by decide +kernel
theorem run104_clear_8 : run104.r.part run104.make 104 13 = true := by decide +kernel
theorem run104_clear_9 : run104.r.part run104.make 117 11 = true := by decide +kernel
theorem run104_clear_01 : run104.r.part run104.make 0 26 = true :=
  Span.join run104_clear_0 run104_clear_1 rfl rfl
theorem run104_clear_02 : run104.r.part run104.make 0 39 = true :=
  Span.join run104_clear_01 run104_clear_2 rfl rfl
theorem run104_clear_03 : run104.r.part run104.make 0 52 = true :=
  Span.join run104_clear_02 run104_clear_3 rfl rfl
theorem run104_clear_04 : run104.r.part run104.make 0 65 = true :=
  Span.join run104_clear_03 run104_clear_4 rfl rfl
theorem run104_clear_05 : run104.r.part run104.make 0 78 = true :=
  Span.join run104_clear_04 run104_clear_5 rfl rfl
theorem run104_clear_06 : run104.r.part run104.make 0 91 = true :=
  Span.join run104_clear_05 run104_clear_6 rfl rfl
theorem run104_clear_07 : run104.r.part run104.make 0 104 = true :=
  Span.join run104_clear_06 run104_clear_7 rfl rfl
theorem run104_clear_08 : run104.r.part run104.make 0 117 = true :=
  Span.join run104_clear_07 run104_clear_8 rfl rfl
theorem run104_clear : run104.r.part run104.make 0 run104.r.count = true :=
  Span.join run104_clear_08 run104_clear_9 rfl rfl

end AsIf.Log1pDiv
