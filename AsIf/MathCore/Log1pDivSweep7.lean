import AsIf.MathCore.Log1pDivRuns

/-! The sweeps of the function, part 7. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run109_clear_0 : run109.r.part run109.make 0 13 = true := by decide +kernel
theorem run109_clear_1 : run109.r.part run109.make 13 13 = true := by decide +kernel
theorem run109_clear_2 : run109.r.part run109.make 26 13 = true := by decide +kernel
theorem run109_clear_3 : run109.r.part run109.make 39 13 = true := by decide +kernel
theorem run109_clear_4 : run109.r.part run109.make 52 13 = true := by decide +kernel
theorem run109_clear_5 : run109.r.part run109.make 65 13 = true := by decide +kernel
theorem run109_clear_6 : run109.r.part run109.make 78 13 = true := by decide +kernel
theorem run109_clear_7 : run109.r.part run109.make 91 13 = true := by decide +kernel
theorem run109_clear_8 : run109.r.part run109.make 104 13 = true := by decide +kernel
theorem run109_clear_9 : run109.r.part run109.make 117 11 = true := by decide +kernel
theorem run109_clear_01 : run109.r.part run109.make 0 26 = true :=
  Span.join run109_clear_0 run109_clear_1 rfl rfl
theorem run109_clear_02 : run109.r.part run109.make 0 39 = true :=
  Span.join run109_clear_01 run109_clear_2 rfl rfl
theorem run109_clear_03 : run109.r.part run109.make 0 52 = true :=
  Span.join run109_clear_02 run109_clear_3 rfl rfl
theorem run109_clear_04 : run109.r.part run109.make 0 65 = true :=
  Span.join run109_clear_03 run109_clear_4 rfl rfl
theorem run109_clear_05 : run109.r.part run109.make 0 78 = true :=
  Span.join run109_clear_04 run109_clear_5 rfl rfl
theorem run109_clear_06 : run109.r.part run109.make 0 91 = true :=
  Span.join run109_clear_05 run109_clear_6 rfl rfl
theorem run109_clear_07 : run109.r.part run109.make 0 104 = true :=
  Span.join run109_clear_06 run109_clear_7 rfl rfl
theorem run109_clear_08 : run109.r.part run109.make 0 117 = true :=
  Span.join run109_clear_07 run109_clear_8 rfl rfl
theorem run109_clear : run109.r.part run109.make 0 run109.r.count = true :=
  Span.join run109_clear_08 run109_clear_9 rfl rfl
theorem run110_clear_0 : run110.r.part run110.make 0 13 = true := by decide +kernel
theorem run110_clear_1 : run110.r.part run110.make 13 13 = true := by decide +kernel
theorem run110_clear_2 : run110.r.part run110.make 26 13 = true := by decide +kernel
theorem run110_clear_3 : run110.r.part run110.make 39 13 = true := by decide +kernel
theorem run110_clear_4 : run110.r.part run110.make 52 13 = true := by decide +kernel
theorem run110_clear_5 : run110.r.part run110.make 65 13 = true := by decide +kernel
theorem run110_clear_6 : run110.r.part run110.make 78 13 = true := by decide +kernel
theorem run110_clear_7 : run110.r.part run110.make 91 13 = true := by decide +kernel
theorem run110_clear_8 : run110.r.part run110.make 104 13 = true := by decide +kernel
theorem run110_clear_9 : run110.r.part run110.make 117 11 = true := by decide +kernel
theorem run110_clear_01 : run110.r.part run110.make 0 26 = true :=
  Span.join run110_clear_0 run110_clear_1 rfl rfl
theorem run110_clear_02 : run110.r.part run110.make 0 39 = true :=
  Span.join run110_clear_01 run110_clear_2 rfl rfl
theorem run110_clear_03 : run110.r.part run110.make 0 52 = true :=
  Span.join run110_clear_02 run110_clear_3 rfl rfl
theorem run110_clear_04 : run110.r.part run110.make 0 65 = true :=
  Span.join run110_clear_03 run110_clear_4 rfl rfl
theorem run110_clear_05 : run110.r.part run110.make 0 78 = true :=
  Span.join run110_clear_04 run110_clear_5 rfl rfl
theorem run110_clear_06 : run110.r.part run110.make 0 91 = true :=
  Span.join run110_clear_05 run110_clear_6 rfl rfl
theorem run110_clear_07 : run110.r.part run110.make 0 104 = true :=
  Span.join run110_clear_06 run110_clear_7 rfl rfl
theorem run110_clear_08 : run110.r.part run110.make 0 117 = true :=
  Span.join run110_clear_07 run110_clear_8 rfl rfl
theorem run110_clear : run110.r.part run110.make 0 run110.r.count = true :=
  Span.join run110_clear_08 run110_clear_9 rfl rfl
theorem run111_clear_0 : run111.r.part run111.make 0 13 = true := by decide +kernel
theorem run111_clear_1 : run111.r.part run111.make 13 13 = true := by decide +kernel
theorem run111_clear_2 : run111.r.part run111.make 26 13 = true := by decide +kernel
theorem run111_clear_3 : run111.r.part run111.make 39 13 = true := by decide +kernel
theorem run111_clear_4 : run111.r.part run111.make 52 13 = true := by decide +kernel
theorem run111_clear_5 : run111.r.part run111.make 65 13 = true := by decide +kernel
theorem run111_clear_6 : run111.r.part run111.make 78 13 = true := by decide +kernel
theorem run111_clear_7 : run111.r.part run111.make 91 13 = true := by decide +kernel
theorem run111_clear_8 : run111.r.part run111.make 104 13 = true := by decide +kernel
theorem run111_clear_9 : run111.r.part run111.make 117 11 = true := by decide +kernel
theorem run111_clear_01 : run111.r.part run111.make 0 26 = true :=
  Span.join run111_clear_0 run111_clear_1 rfl rfl
theorem run111_clear_02 : run111.r.part run111.make 0 39 = true :=
  Span.join run111_clear_01 run111_clear_2 rfl rfl
theorem run111_clear_03 : run111.r.part run111.make 0 52 = true :=
  Span.join run111_clear_02 run111_clear_3 rfl rfl
theorem run111_clear_04 : run111.r.part run111.make 0 65 = true :=
  Span.join run111_clear_03 run111_clear_4 rfl rfl
theorem run111_clear_05 : run111.r.part run111.make 0 78 = true :=
  Span.join run111_clear_04 run111_clear_5 rfl rfl
theorem run111_clear_06 : run111.r.part run111.make 0 91 = true :=
  Span.join run111_clear_05 run111_clear_6 rfl rfl
theorem run111_clear_07 : run111.r.part run111.make 0 104 = true :=
  Span.join run111_clear_06 run111_clear_7 rfl rfl
theorem run111_clear_08 : run111.r.part run111.make 0 117 = true :=
  Span.join run111_clear_07 run111_clear_8 rfl rfl
theorem run111_clear : run111.r.part run111.make 0 run111.r.count = true :=
  Span.join run111_clear_08 run111_clear_9 rfl rfl
theorem run112_clear_0 : run112.r.part run112.make 0 13 = true := by decide +kernel
theorem run112_clear_1 : run112.r.part run112.make 13 13 = true := by decide +kernel
theorem run112_clear_2 : run112.r.part run112.make 26 13 = true := by decide +kernel
theorem run112_clear_3 : run112.r.part run112.make 39 13 = true := by decide +kernel
theorem run112_clear_4 : run112.r.part run112.make 52 13 = true := by decide +kernel
theorem run112_clear_5 : run112.r.part run112.make 65 13 = true := by decide +kernel
theorem run112_clear_6 : run112.r.part run112.make 78 13 = true := by decide +kernel
theorem run112_clear_7 : run112.r.part run112.make 91 13 = true := by decide +kernel
theorem run112_clear_8 : run112.r.part run112.make 104 13 = true := by decide +kernel
theorem run112_clear_9 : run112.r.part run112.make 117 11 = true := by decide +kernel
theorem run112_clear_01 : run112.r.part run112.make 0 26 = true :=
  Span.join run112_clear_0 run112_clear_1 rfl rfl
theorem run112_clear_02 : run112.r.part run112.make 0 39 = true :=
  Span.join run112_clear_01 run112_clear_2 rfl rfl
theorem run112_clear_03 : run112.r.part run112.make 0 52 = true :=
  Span.join run112_clear_02 run112_clear_3 rfl rfl
theorem run112_clear_04 : run112.r.part run112.make 0 65 = true :=
  Span.join run112_clear_03 run112_clear_4 rfl rfl
theorem run112_clear_05 : run112.r.part run112.make 0 78 = true :=
  Span.join run112_clear_04 run112_clear_5 rfl rfl
theorem run112_clear_06 : run112.r.part run112.make 0 91 = true :=
  Span.join run112_clear_05 run112_clear_6 rfl rfl
theorem run112_clear_07 : run112.r.part run112.make 0 104 = true :=
  Span.join run112_clear_06 run112_clear_7 rfl rfl
theorem run112_clear_08 : run112.r.part run112.make 0 117 = true :=
  Span.join run112_clear_07 run112_clear_8 rfl rfl
theorem run112_clear : run112.r.part run112.make 0 run112.r.count = true :=
  Span.join run112_clear_08 run112_clear_9 rfl rfl

end AsIf.Log1pDiv
