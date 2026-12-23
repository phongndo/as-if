import AsIf.MathCore.Log1pDivRuns

/-! The sweeps of the function, part 19. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run173_clear_0 : run173.r.part run173.make 0 13 = true := by decide +kernel
theorem run173_clear_1 : run173.r.part run173.make 13 13 = true := by decide +kernel
theorem run173_clear_2 : run173.r.part run173.make 26 13 = true := by decide +kernel
theorem run173_clear_3 : run173.r.part run173.make 39 13 = true := by decide +kernel
theorem run173_clear_4 : run173.r.part run173.make 52 13 = true := by decide +kernel
theorem run173_clear_5 : run173.r.part run173.make 65 13 = true := by decide +kernel
theorem run173_clear_6 : run173.r.part run173.make 78 13 = true := by decide +kernel
theorem run173_clear_7 : run173.r.part run173.make 91 13 = true := by decide +kernel
theorem run173_clear_8 : run173.r.part run173.make 104 13 = true := by decide +kernel
theorem run173_clear_9 : run173.r.part run173.make 117 11 = true := by decide +kernel
theorem run173_clear_01 : run173.r.part run173.make 0 26 = true :=
  Span.join run173_clear_0 run173_clear_1 rfl rfl
theorem run173_clear_02 : run173.r.part run173.make 0 39 = true :=
  Span.join run173_clear_01 run173_clear_2 rfl rfl
theorem run173_clear_03 : run173.r.part run173.make 0 52 = true :=
  Span.join run173_clear_02 run173_clear_3 rfl rfl
theorem run173_clear_04 : run173.r.part run173.make 0 65 = true :=
  Span.join run173_clear_03 run173_clear_4 rfl rfl
theorem run173_clear_05 : run173.r.part run173.make 0 78 = true :=
  Span.join run173_clear_04 run173_clear_5 rfl rfl
theorem run173_clear_06 : run173.r.part run173.make 0 91 = true :=
  Span.join run173_clear_05 run173_clear_6 rfl rfl
theorem run173_clear_07 : run173.r.part run173.make 0 104 = true :=
  Span.join run173_clear_06 run173_clear_7 rfl rfl
theorem run173_clear_08 : run173.r.part run173.make 0 117 = true :=
  Span.join run173_clear_07 run173_clear_8 rfl rfl
theorem run173_clear : run173.r.part run173.make 0 run173.r.count = true :=
  Span.join run173_clear_08 run173_clear_9 rfl rfl
theorem run174_clear_0 : run174.r.part run174.make 0 13 = true := by decide +kernel
theorem run174_clear_1 : run174.r.part run174.make 13 13 = true := by decide +kernel
theorem run174_clear_2 : run174.r.part run174.make 26 13 = true := by decide +kernel
theorem run174_clear_3 : run174.r.part run174.make 39 13 = true := by decide +kernel
theorem run174_clear_4 : run174.r.part run174.make 52 13 = true := by decide +kernel
theorem run174_clear_5 : run174.r.part run174.make 65 13 = true := by decide +kernel
theorem run174_clear_6 : run174.r.part run174.make 78 13 = true := by decide +kernel
theorem run174_clear_7 : run174.r.part run174.make 91 13 = true := by decide +kernel
theorem run174_clear_8 : run174.r.part run174.make 104 13 = true := by decide +kernel
theorem run174_clear_9 : run174.r.part run174.make 117 11 = true := by decide +kernel
theorem run174_clear_01 : run174.r.part run174.make 0 26 = true :=
  Span.join run174_clear_0 run174_clear_1 rfl rfl
theorem run174_clear_02 : run174.r.part run174.make 0 39 = true :=
  Span.join run174_clear_01 run174_clear_2 rfl rfl
theorem run174_clear_03 : run174.r.part run174.make 0 52 = true :=
  Span.join run174_clear_02 run174_clear_3 rfl rfl
theorem run174_clear_04 : run174.r.part run174.make 0 65 = true :=
  Span.join run174_clear_03 run174_clear_4 rfl rfl
theorem run174_clear_05 : run174.r.part run174.make 0 78 = true :=
  Span.join run174_clear_04 run174_clear_5 rfl rfl
theorem run174_clear_06 : run174.r.part run174.make 0 91 = true :=
  Span.join run174_clear_05 run174_clear_6 rfl rfl
theorem run174_clear_07 : run174.r.part run174.make 0 104 = true :=
  Span.join run174_clear_06 run174_clear_7 rfl rfl
theorem run174_clear_08 : run174.r.part run174.make 0 117 = true :=
  Span.join run174_clear_07 run174_clear_8 rfl rfl
theorem run174_clear : run174.r.part run174.make 0 run174.r.count = true :=
  Span.join run174_clear_08 run174_clear_9 rfl rfl
theorem run175_clear_0 : run175.r.part run175.make 0 13 = true := by decide +kernel
theorem run175_clear_1 : run175.r.part run175.make 13 13 = true := by decide +kernel
theorem run175_clear_2 : run175.r.part run175.make 26 13 = true := by decide +kernel
theorem run175_clear_3 : run175.r.part run175.make 39 13 = true := by decide +kernel
theorem run175_clear_4 : run175.r.part run175.make 52 13 = true := by decide +kernel
theorem run175_clear_5 : run175.r.part run175.make 65 13 = true := by decide +kernel
theorem run175_clear_6 : run175.r.part run175.make 78 13 = true := by decide +kernel
theorem run175_clear_7 : run175.r.part run175.make 91 13 = true := by decide +kernel
theorem run175_clear_8 : run175.r.part run175.make 104 13 = true := by decide +kernel
theorem run175_clear_9 : run175.r.part run175.make 117 11 = true := by decide +kernel
theorem run175_clear_01 : run175.r.part run175.make 0 26 = true :=
  Span.join run175_clear_0 run175_clear_1 rfl rfl
theorem run175_clear_02 : run175.r.part run175.make 0 39 = true :=
  Span.join run175_clear_01 run175_clear_2 rfl rfl
theorem run175_clear_03 : run175.r.part run175.make 0 52 = true :=
  Span.join run175_clear_02 run175_clear_3 rfl rfl
theorem run175_clear_04 : run175.r.part run175.make 0 65 = true :=
  Span.join run175_clear_03 run175_clear_4 rfl rfl
theorem run175_clear_05 : run175.r.part run175.make 0 78 = true :=
  Span.join run175_clear_04 run175_clear_5 rfl rfl
theorem run175_clear_06 : run175.r.part run175.make 0 91 = true :=
  Span.join run175_clear_05 run175_clear_6 rfl rfl
theorem run175_clear_07 : run175.r.part run175.make 0 104 = true :=
  Span.join run175_clear_06 run175_clear_7 rfl rfl
theorem run175_clear_08 : run175.r.part run175.make 0 117 = true :=
  Span.join run175_clear_07 run175_clear_8 rfl rfl
theorem run175_clear : run175.r.part run175.make 0 run175.r.count = true :=
  Span.join run175_clear_08 run175_clear_9 rfl rfl
theorem run176_clear_0 : run176.r.part run176.make 0 13 = true := by decide +kernel
theorem run176_clear_1 : run176.r.part run176.make 13 13 = true := by decide +kernel
theorem run176_clear_2 : run176.r.part run176.make 26 13 = true := by decide +kernel
theorem run176_clear_3 : run176.r.part run176.make 39 13 = true := by decide +kernel
theorem run176_clear_4 : run176.r.part run176.make 52 13 = true := by decide +kernel
theorem run176_clear_5 : run176.r.part run176.make 65 13 = true := by decide +kernel
theorem run176_clear_6 : run176.r.part run176.make 78 13 = true := by decide +kernel
theorem run176_clear_7 : run176.r.part run176.make 91 13 = true := by decide +kernel
theorem run176_clear_8 : run176.r.part run176.make 104 13 = true := by decide +kernel
theorem run176_clear_9 : run176.r.part run176.make 117 11 = true := by decide +kernel
theorem run176_clear_01 : run176.r.part run176.make 0 26 = true :=
  Span.join run176_clear_0 run176_clear_1 rfl rfl
theorem run176_clear_02 : run176.r.part run176.make 0 39 = true :=
  Span.join run176_clear_01 run176_clear_2 rfl rfl
theorem run176_clear_03 : run176.r.part run176.make 0 52 = true :=
  Span.join run176_clear_02 run176_clear_3 rfl rfl
theorem run176_clear_04 : run176.r.part run176.make 0 65 = true :=
  Span.join run176_clear_03 run176_clear_4 rfl rfl
theorem run176_clear_05 : run176.r.part run176.make 0 78 = true :=
  Span.join run176_clear_04 run176_clear_5 rfl rfl
theorem run176_clear_06 : run176.r.part run176.make 0 91 = true :=
  Span.join run176_clear_05 run176_clear_6 rfl rfl
theorem run176_clear_07 : run176.r.part run176.make 0 104 = true :=
  Span.join run176_clear_06 run176_clear_7 rfl rfl
theorem run176_clear_08 : run176.r.part run176.make 0 117 = true :=
  Span.join run176_clear_07 run176_clear_8 rfl rfl
theorem run176_clear : run176.r.part run176.make 0 run176.r.count = true :=
  Span.join run176_clear_08 run176_clear_9 rfl rfl

end AsIf.Log1pDiv
