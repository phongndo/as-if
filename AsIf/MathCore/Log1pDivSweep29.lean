import AsIf.MathCore.Log1pDivRuns

/-! The sweeps of the function, part 29. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run213_clear_0 : run213.r.part run213.make 0 13 = true := by decide +kernel
theorem run213_clear_1 : run213.r.part run213.make 13 13 = true := by decide +kernel
theorem run213_clear_2 : run213.r.part run213.make 26 13 = true := by decide +kernel
theorem run213_clear_3 : run213.r.part run213.make 39 13 = true := by decide +kernel
theorem run213_clear_4 : run213.r.part run213.make 52 13 = true := by decide +kernel
theorem run213_clear_5 : run213.r.part run213.make 65 13 = true := by decide +kernel
theorem run213_clear_6 : run213.r.part run213.make 78 13 = true := by decide +kernel
theorem run213_clear_7 : run213.r.part run213.make 91 13 = true := by decide +kernel
theorem run213_clear_8 : run213.r.part run213.make 104 13 = true := by decide +kernel
theorem run213_clear_9 : run213.r.part run213.make 117 11 = true := by decide +kernel
theorem run213_clear_01 : run213.r.part run213.make 0 26 = true :=
  Span.join run213_clear_0 run213_clear_1 rfl rfl
theorem run213_clear_02 : run213.r.part run213.make 0 39 = true :=
  Span.join run213_clear_01 run213_clear_2 rfl rfl
theorem run213_clear_03 : run213.r.part run213.make 0 52 = true :=
  Span.join run213_clear_02 run213_clear_3 rfl rfl
theorem run213_clear_04 : run213.r.part run213.make 0 65 = true :=
  Span.join run213_clear_03 run213_clear_4 rfl rfl
theorem run213_clear_05 : run213.r.part run213.make 0 78 = true :=
  Span.join run213_clear_04 run213_clear_5 rfl rfl
theorem run213_clear_06 : run213.r.part run213.make 0 91 = true :=
  Span.join run213_clear_05 run213_clear_6 rfl rfl
theorem run213_clear_07 : run213.r.part run213.make 0 104 = true :=
  Span.join run213_clear_06 run213_clear_7 rfl rfl
theorem run213_clear_08 : run213.r.part run213.make 0 117 = true :=
  Span.join run213_clear_07 run213_clear_8 rfl rfl
theorem run213_clear : run213.r.part run213.make 0 run213.r.count = true :=
  Span.join run213_clear_08 run213_clear_9 rfl rfl
theorem run214_clear_0 : run214.r.part run214.make 0 13 = true := by decide +kernel
theorem run214_clear_1 : run214.r.part run214.make 13 13 = true := by decide +kernel
theorem run214_clear_2 : run214.r.part run214.make 26 13 = true := by decide +kernel
theorem run214_clear_3 : run214.r.part run214.make 39 13 = true := by decide +kernel
theorem run214_clear_4 : run214.r.part run214.make 52 13 = true := by decide +kernel
theorem run214_clear_5 : run214.r.part run214.make 65 13 = true := by decide +kernel
theorem run214_clear_6 : run214.r.part run214.make 78 13 = true := by decide +kernel
theorem run214_clear_7 : run214.r.part run214.make 91 13 = true := by decide +kernel
theorem run214_clear_8 : run214.r.part run214.make 104 13 = true := by decide +kernel
theorem run214_clear_9 : run214.r.part run214.make 117 11 = true := by decide +kernel
theorem run214_clear_01 : run214.r.part run214.make 0 26 = true :=
  Span.join run214_clear_0 run214_clear_1 rfl rfl
theorem run214_clear_02 : run214.r.part run214.make 0 39 = true :=
  Span.join run214_clear_01 run214_clear_2 rfl rfl
theorem run214_clear_03 : run214.r.part run214.make 0 52 = true :=
  Span.join run214_clear_02 run214_clear_3 rfl rfl
theorem run214_clear_04 : run214.r.part run214.make 0 65 = true :=
  Span.join run214_clear_03 run214_clear_4 rfl rfl
theorem run214_clear_05 : run214.r.part run214.make 0 78 = true :=
  Span.join run214_clear_04 run214_clear_5 rfl rfl
theorem run214_clear_06 : run214.r.part run214.make 0 91 = true :=
  Span.join run214_clear_05 run214_clear_6 rfl rfl
theorem run214_clear_07 : run214.r.part run214.make 0 104 = true :=
  Span.join run214_clear_06 run214_clear_7 rfl rfl
theorem run214_clear_08 : run214.r.part run214.make 0 117 = true :=
  Span.join run214_clear_07 run214_clear_8 rfl rfl
theorem run214_clear : run214.r.part run214.make 0 run214.r.count = true :=
  Span.join run214_clear_08 run214_clear_9 rfl rfl
theorem run215_clear_0 : run215.r.part run215.make 0 13 = true := by decide +kernel
theorem run215_clear_1 : run215.r.part run215.make 13 13 = true := by decide +kernel
theorem run215_clear_2 : run215.r.part run215.make 26 13 = true := by decide +kernel
theorem run215_clear_3 : run215.r.part run215.make 39 13 = true := by decide +kernel
theorem run215_clear_4 : run215.r.part run215.make 52 13 = true := by decide +kernel
theorem run215_clear_5 : run215.r.part run215.make 65 13 = true := by decide +kernel
theorem run215_clear_6 : run215.r.part run215.make 78 13 = true := by decide +kernel
theorem run215_clear_7 : run215.r.part run215.make 91 13 = true := by decide +kernel
theorem run215_clear_8 : run215.r.part run215.make 104 13 = true := by decide +kernel
theorem run215_clear_9 : run215.r.part run215.make 117 11 = true := by decide +kernel
theorem run215_clear_01 : run215.r.part run215.make 0 26 = true :=
  Span.join run215_clear_0 run215_clear_1 rfl rfl
theorem run215_clear_02 : run215.r.part run215.make 0 39 = true :=
  Span.join run215_clear_01 run215_clear_2 rfl rfl
theorem run215_clear_03 : run215.r.part run215.make 0 52 = true :=
  Span.join run215_clear_02 run215_clear_3 rfl rfl
theorem run215_clear_04 : run215.r.part run215.make 0 65 = true :=
  Span.join run215_clear_03 run215_clear_4 rfl rfl
theorem run215_clear_05 : run215.r.part run215.make 0 78 = true :=
  Span.join run215_clear_04 run215_clear_5 rfl rfl
theorem run215_clear_06 : run215.r.part run215.make 0 91 = true :=
  Span.join run215_clear_05 run215_clear_6 rfl rfl
theorem run215_clear_07 : run215.r.part run215.make 0 104 = true :=
  Span.join run215_clear_06 run215_clear_7 rfl rfl
theorem run215_clear_08 : run215.r.part run215.make 0 117 = true :=
  Span.join run215_clear_07 run215_clear_8 rfl rfl
theorem run215_clear : run215.r.part run215.make 0 run215.r.count = true :=
  Span.join run215_clear_08 run215_clear_9 rfl rfl
theorem run216_clear_0 : run216.r.part run216.make 0 13 = true := by decide +kernel
theorem run216_clear_1 : run216.r.part run216.make 13 13 = true := by decide +kernel
theorem run216_clear_2 : run216.r.part run216.make 26 13 = true := by decide +kernel
theorem run216_clear_3 : run216.r.part run216.make 39 13 = true := by decide +kernel
theorem run216_clear_4 : run216.r.part run216.make 52 13 = true := by decide +kernel
theorem run216_clear_5 : run216.r.part run216.make 65 13 = true := by decide +kernel
theorem run216_clear_6 : run216.r.part run216.make 78 13 = true := by decide +kernel
theorem run216_clear_7 : run216.r.part run216.make 91 13 = true := by decide +kernel
theorem run216_clear_8 : run216.r.part run216.make 104 13 = true := by decide +kernel
theorem run216_clear_9 : run216.r.part run216.make 117 11 = true := by decide +kernel
theorem run216_clear_01 : run216.r.part run216.make 0 26 = true :=
  Span.join run216_clear_0 run216_clear_1 rfl rfl
theorem run216_clear_02 : run216.r.part run216.make 0 39 = true :=
  Span.join run216_clear_01 run216_clear_2 rfl rfl
theorem run216_clear_03 : run216.r.part run216.make 0 52 = true :=
  Span.join run216_clear_02 run216_clear_3 rfl rfl
theorem run216_clear_04 : run216.r.part run216.make 0 65 = true :=
  Span.join run216_clear_03 run216_clear_4 rfl rfl
theorem run216_clear_05 : run216.r.part run216.make 0 78 = true :=
  Span.join run216_clear_04 run216_clear_5 rfl rfl
theorem run216_clear_06 : run216.r.part run216.make 0 91 = true :=
  Span.join run216_clear_05 run216_clear_6 rfl rfl
theorem run216_clear_07 : run216.r.part run216.make 0 104 = true :=
  Span.join run216_clear_06 run216_clear_7 rfl rfl
theorem run216_clear_08 : run216.r.part run216.make 0 117 = true :=
  Span.join run216_clear_07 run216_clear_8 rfl rfl
theorem run216_clear : run216.r.part run216.make 0 run216.r.count = true :=
  Span.join run216_clear_08 run216_clear_9 rfl rfl

end AsIf.Log1pDiv
