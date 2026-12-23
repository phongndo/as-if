import AsIf.MathCore.Log1pDivRuns

/-! The sweeps of the function, part 16. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run147_clear_0 : run147.r.part run147.make 0 13 = true := by decide +kernel
theorem run147_clear_1 : run147.r.part run147.make 13 13 = true := by decide +kernel
theorem run147_clear_2 : run147.r.part run147.make 26 13 = true := by decide +kernel
theorem run147_clear_3 : run147.r.part run147.make 39 13 = true := by decide +kernel
theorem run147_clear_4 : run147.r.part run147.make 52 13 = true := by decide +kernel
theorem run147_clear_5 : run147.r.part run147.make 65 13 = true := by decide +kernel
theorem run147_clear_6 : run147.r.part run147.make 78 13 = true := by decide +kernel
theorem run147_clear_7 : run147.r.part run147.make 91 13 = true := by decide +kernel
theorem run147_clear_8 : run147.r.part run147.make 104 13 = true := by decide +kernel
theorem run147_clear_9 : run147.r.part run147.make 117 11 = true := by decide +kernel
theorem run147_clear_01 : run147.r.part run147.make 0 26 = true :=
  Span.join run147_clear_0 run147_clear_1 rfl rfl
theorem run147_clear_02 : run147.r.part run147.make 0 39 = true :=
  Span.join run147_clear_01 run147_clear_2 rfl rfl
theorem run147_clear_03 : run147.r.part run147.make 0 52 = true :=
  Span.join run147_clear_02 run147_clear_3 rfl rfl
theorem run147_clear_04 : run147.r.part run147.make 0 65 = true :=
  Span.join run147_clear_03 run147_clear_4 rfl rfl
theorem run147_clear_05 : run147.r.part run147.make 0 78 = true :=
  Span.join run147_clear_04 run147_clear_5 rfl rfl
theorem run147_clear_06 : run147.r.part run147.make 0 91 = true :=
  Span.join run147_clear_05 run147_clear_6 rfl rfl
theorem run147_clear_07 : run147.r.part run147.make 0 104 = true :=
  Span.join run147_clear_06 run147_clear_7 rfl rfl
theorem run147_clear_08 : run147.r.part run147.make 0 117 = true :=
  Span.join run147_clear_07 run147_clear_8 rfl rfl
theorem run147_clear : run147.r.part run147.make 0 run147.r.count = true :=
  Span.join run147_clear_08 run147_clear_9 rfl rfl
theorem run148_clear_0 : run148.r.part run148.make 0 13 = true := by decide +kernel
theorem run148_clear_1 : run148.r.part run148.make 13 13 = true := by decide +kernel
theorem run148_clear_2 : run148.r.part run148.make 26 13 = true := by decide +kernel
theorem run148_clear_3 : run148.r.part run148.make 39 13 = true := by decide +kernel
theorem run148_clear_4 : run148.r.part run148.make 52 13 = true := by decide +kernel
theorem run148_clear_5 : run148.r.part run148.make 65 13 = true := by decide +kernel
theorem run148_clear_6 : run148.r.part run148.make 78 13 = true := by decide +kernel
theorem run148_clear_7 : run148.r.part run148.make 91 13 = true := by decide +kernel
theorem run148_clear_8 : run148.r.part run148.make 104 13 = true := by decide +kernel
theorem run148_clear_9 : run148.r.part run148.make 117 11 = true := by decide +kernel
theorem run148_clear_01 : run148.r.part run148.make 0 26 = true :=
  Span.join run148_clear_0 run148_clear_1 rfl rfl
theorem run148_clear_02 : run148.r.part run148.make 0 39 = true :=
  Span.join run148_clear_01 run148_clear_2 rfl rfl
theorem run148_clear_03 : run148.r.part run148.make 0 52 = true :=
  Span.join run148_clear_02 run148_clear_3 rfl rfl
theorem run148_clear_04 : run148.r.part run148.make 0 65 = true :=
  Span.join run148_clear_03 run148_clear_4 rfl rfl
theorem run148_clear_05 : run148.r.part run148.make 0 78 = true :=
  Span.join run148_clear_04 run148_clear_5 rfl rfl
theorem run148_clear_06 : run148.r.part run148.make 0 91 = true :=
  Span.join run148_clear_05 run148_clear_6 rfl rfl
theorem run148_clear_07 : run148.r.part run148.make 0 104 = true :=
  Span.join run148_clear_06 run148_clear_7 rfl rfl
theorem run148_clear_08 : run148.r.part run148.make 0 117 = true :=
  Span.join run148_clear_07 run148_clear_8 rfl rfl
theorem run148_clear : run148.r.part run148.make 0 run148.r.count = true :=
  Span.join run148_clear_08 run148_clear_9 rfl rfl
theorem run149_clear_0 : run149.r.part run149.make 0 13 = true := by decide +kernel
theorem run149_clear_1 : run149.r.part run149.make 13 13 = true := by decide +kernel
theorem run149_clear_2 : run149.r.part run149.make 26 13 = true := by decide +kernel
theorem run149_clear_3 : run149.r.part run149.make 39 13 = true := by decide +kernel
theorem run149_clear_4 : run149.r.part run149.make 52 13 = true := by decide +kernel
theorem run149_clear_5 : run149.r.part run149.make 65 13 = true := by decide +kernel
theorem run149_clear_6 : run149.r.part run149.make 78 13 = true := by decide +kernel
theorem run149_clear_7 : run149.r.part run149.make 91 13 = true := by decide +kernel
theorem run149_clear_8 : run149.r.part run149.make 104 13 = true := by decide +kernel
theorem run149_clear_9 : run149.r.part run149.make 117 11 = true := by decide +kernel
theorem run149_clear_01 : run149.r.part run149.make 0 26 = true :=
  Span.join run149_clear_0 run149_clear_1 rfl rfl
theorem run149_clear_02 : run149.r.part run149.make 0 39 = true :=
  Span.join run149_clear_01 run149_clear_2 rfl rfl
theorem run149_clear_03 : run149.r.part run149.make 0 52 = true :=
  Span.join run149_clear_02 run149_clear_3 rfl rfl
theorem run149_clear_04 : run149.r.part run149.make 0 65 = true :=
  Span.join run149_clear_03 run149_clear_4 rfl rfl
theorem run149_clear_05 : run149.r.part run149.make 0 78 = true :=
  Span.join run149_clear_04 run149_clear_5 rfl rfl
theorem run149_clear_06 : run149.r.part run149.make 0 91 = true :=
  Span.join run149_clear_05 run149_clear_6 rfl rfl
theorem run149_clear_07 : run149.r.part run149.make 0 104 = true :=
  Span.join run149_clear_06 run149_clear_7 rfl rfl
theorem run149_clear_08 : run149.r.part run149.make 0 117 = true :=
  Span.join run149_clear_07 run149_clear_8 rfl rfl
theorem run149_clear : run149.r.part run149.make 0 run149.r.count = true :=
  Span.join run149_clear_08 run149_clear_9 rfl rfl
theorem run150_clear_0 : run150.r.part run150.make 0 13 = true := by decide +kernel
theorem run150_clear_1 : run150.r.part run150.make 13 13 = true := by decide +kernel
theorem run150_clear_2 : run150.r.part run150.make 26 13 = true := by decide +kernel
theorem run150_clear_3 : run150.r.part run150.make 39 13 = true := by decide +kernel
theorem run150_clear_4 : run150.r.part run150.make 52 13 = true := by decide +kernel
theorem run150_clear_5 : run150.r.part run150.make 65 13 = true := by decide +kernel
theorem run150_clear_6 : run150.r.part run150.make 78 13 = true := by decide +kernel
theorem run150_clear_7 : run150.r.part run150.make 91 13 = true := by decide +kernel
theorem run150_clear_8 : run150.r.part run150.make 104 13 = true := by decide +kernel
theorem run150_clear_9 : run150.r.part run150.make 117 11 = true := by decide +kernel
theorem run150_clear_01 : run150.r.part run150.make 0 26 = true :=
  Span.join run150_clear_0 run150_clear_1 rfl rfl
theorem run150_clear_02 : run150.r.part run150.make 0 39 = true :=
  Span.join run150_clear_01 run150_clear_2 rfl rfl
theorem run150_clear_03 : run150.r.part run150.make 0 52 = true :=
  Span.join run150_clear_02 run150_clear_3 rfl rfl
theorem run150_clear_04 : run150.r.part run150.make 0 65 = true :=
  Span.join run150_clear_03 run150_clear_4 rfl rfl
theorem run150_clear_05 : run150.r.part run150.make 0 78 = true :=
  Span.join run150_clear_04 run150_clear_5 rfl rfl
theorem run150_clear_06 : run150.r.part run150.make 0 91 = true :=
  Span.join run150_clear_05 run150_clear_6 rfl rfl
theorem run150_clear_07 : run150.r.part run150.make 0 104 = true :=
  Span.join run150_clear_06 run150_clear_7 rfl rfl
theorem run150_clear_08 : run150.r.part run150.make 0 117 = true :=
  Span.join run150_clear_07 run150_clear_8 rfl rfl
theorem run150_clear : run150.r.part run150.make 0 run150.r.count = true :=
  Span.join run150_clear_08 run150_clear_9 rfl rfl

end AsIf.Log1pDiv
