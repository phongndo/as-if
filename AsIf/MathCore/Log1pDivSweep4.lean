import AsIf.MathCore.Log1pDivRuns

/-! The sweeps of the function, part 4. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run86_clear_0 : run86.r.part run86.make 0 14 = true := by decide +kernel
theorem run86_clear_1 : run86.r.part run86.make 14 14 = true := by decide +kernel
theorem run86_clear_2 : run86.r.part run86.make 28 14 = true := by decide +kernel
theorem run86_clear_3 : run86.r.part run86.make 42 14 = true := by decide +kernel
theorem run86_clear_4 : run86.r.part run86.make 56 14 = true := by decide +kernel
theorem run86_clear_5 : run86.r.part run86.make 70 14 = true := by decide +kernel
theorem run86_clear_6 : run86.r.part run86.make 84 14 = true := by decide +kernel
theorem run86_clear_7 : run86.r.part run86.make 98 14 = true := by decide +kernel
theorem run86_clear_01 : run86.r.part run86.make 0 28 = true :=
  Span.join run86_clear_0 run86_clear_1 rfl rfl
theorem run86_clear_02 : run86.r.part run86.make 0 42 = true :=
  Span.join run86_clear_01 run86_clear_2 rfl rfl
theorem run86_clear_03 : run86.r.part run86.make 0 56 = true :=
  Span.join run86_clear_02 run86_clear_3 rfl rfl
theorem run86_clear_04 : run86.r.part run86.make 0 70 = true :=
  Span.join run86_clear_03 run86_clear_4 rfl rfl
theorem run86_clear_05 : run86.r.part run86.make 0 84 = true :=
  Span.join run86_clear_04 run86_clear_5 rfl rfl
theorem run86_clear_06 : run86.r.part run86.make 0 98 = true :=
  Span.join run86_clear_05 run86_clear_6 rfl rfl
theorem run86_clear : run86.r.part run86.make 0 run86.r.count = true :=
  Span.join run86_clear_06 run86_clear_7 rfl rfl
theorem run87_clear : run87.r.part run87.make 0 run87.r.count = true := by decide +kernel
theorem run88_clear_0 : run88.r.part run88.make 0 14 = true := by decide +kernel
theorem run88_clear_1 : run88.r.part run88.make 14 14 = true := by decide +kernel
theorem run88_clear_2 : run88.r.part run88.make 28 14 = true := by decide +kernel
theorem run88_clear_3 : run88.r.part run88.make 42 14 = true := by decide +kernel
theorem run88_clear_4 : run88.r.part run88.make 56 14 = true := by decide +kernel
theorem run88_clear_5 : run88.r.part run88.make 70 14 = true := by decide +kernel
theorem run88_clear_01 : run88.r.part run88.make 0 28 = true :=
  Span.join run88_clear_0 run88_clear_1 rfl rfl
theorem run88_clear_02 : run88.r.part run88.make 0 42 = true :=
  Span.join run88_clear_01 run88_clear_2 rfl rfl
theorem run88_clear_03 : run88.r.part run88.make 0 56 = true :=
  Span.join run88_clear_02 run88_clear_3 rfl rfl
theorem run88_clear_04 : run88.r.part run88.make 0 70 = true :=
  Span.join run88_clear_03 run88_clear_4 rfl rfl
theorem run88_clear : run88.r.part run88.make 0 run88.r.count = true :=
  Span.join run88_clear_04 run88_clear_5 rfl rfl
theorem run89_clear : run89.r.part run89.make 0 run89.r.count = true := by decide +kernel
theorem run90_clear : run90.r.part run90.make 0 run90.r.count = true := by decide +kernel
theorem run91_clear : run91.r.part run91.make 0 run91.r.count = true := by decide +kernel
theorem run92_clear_0 : run92.r.part run92.make 0 18 = true := by decide +kernel
theorem run92_clear_1 : run92.r.part run92.make 18 17 = true := by decide +kernel
theorem run92_clear : run92.r.part run92.make 0 run92.r.count = true :=
  Span.join run92_clear_0 run92_clear_1 rfl rfl
theorem run93_clear : run93.r.part run93.make 0 run93.r.count = true := by decide +kernel
theorem run94_clear_0 : run94.r.part run94.make 0 14 = true := by decide +kernel
theorem run94_clear_1 : run94.r.part run94.make 14 14 = true := by decide +kernel
theorem run94_clear_2 : run94.r.part run94.make 28 14 = true := by decide +kernel
theorem run94_clear_3 : run94.r.part run94.make 42 14 = true := by decide +kernel
theorem run94_clear_4 : run94.r.part run94.make 56 14 = true := by decide +kernel
theorem run94_clear_5 : run94.r.part run94.make 70 14 = true := by decide +kernel
theorem run94_clear_6 : run94.r.part run94.make 84 14 = true := by decide +kernel
theorem run94_clear_7 : run94.r.part run94.make 98 14 = true := by decide +kernel
theorem run94_clear_8 : run94.r.part run94.make 112 12 = true := by decide +kernel
theorem run94_clear_01 : run94.r.part run94.make 0 28 = true :=
  Span.join run94_clear_0 run94_clear_1 rfl rfl
theorem run94_clear_02 : run94.r.part run94.make 0 42 = true :=
  Span.join run94_clear_01 run94_clear_2 rfl rfl
theorem run94_clear_03 : run94.r.part run94.make 0 56 = true :=
  Span.join run94_clear_02 run94_clear_3 rfl rfl
theorem run94_clear_04 : run94.r.part run94.make 0 70 = true :=
  Span.join run94_clear_03 run94_clear_4 rfl rfl
theorem run94_clear_05 : run94.r.part run94.make 0 84 = true :=
  Span.join run94_clear_04 run94_clear_5 rfl rfl
theorem run94_clear_06 : run94.r.part run94.make 0 98 = true :=
  Span.join run94_clear_05 run94_clear_6 rfl rfl
theorem run94_clear_07 : run94.r.part run94.make 0 112 = true :=
  Span.join run94_clear_06 run94_clear_7 rfl rfl
theorem run94_clear : run94.r.part run94.make 0 run94.r.count = true :=
  Span.join run94_clear_07 run94_clear_8 rfl rfl
theorem run95_clear : run95.r.part run95.make 0 run95.r.count = true := by decide +kernel
theorem run96_clear_0 : run96.r.part run96.make 0 14 = true := by decide +kernel
theorem run96_clear_1 : run96.r.part run96.make 14 14 = true := by decide +kernel
theorem run96_clear_2 : run96.r.part run96.make 28 14 = true := by decide +kernel
theorem run96_clear_3 : run96.r.part run96.make 42 14 = true := by decide +kernel
theorem run96_clear_4 : run96.r.part run96.make 56 14 = true := by decide +kernel
theorem run96_clear_5 : run96.r.part run96.make 70 14 = true := by decide +kernel
theorem run96_clear_6 : run96.r.part run96.make 84 14 = true := by decide +kernel
theorem run96_clear_7 : run96.r.part run96.make 98 14 = true := by decide +kernel
theorem run96_clear_8 : run96.r.part run96.make 112 14 = true := by decide +kernel
theorem run96_clear_01 : run96.r.part run96.make 0 28 = true :=
  Span.join run96_clear_0 run96_clear_1 rfl rfl
theorem run96_clear_02 : run96.r.part run96.make 0 42 = true :=
  Span.join run96_clear_01 run96_clear_2 rfl rfl
theorem run96_clear_03 : run96.r.part run96.make 0 56 = true :=
  Span.join run96_clear_02 run96_clear_3 rfl rfl
theorem run96_clear_04 : run96.r.part run96.make 0 70 = true :=
  Span.join run96_clear_03 run96_clear_4 rfl rfl
theorem run96_clear_05 : run96.r.part run96.make 0 84 = true :=
  Span.join run96_clear_04 run96_clear_5 rfl rfl
theorem run96_clear_06 : run96.r.part run96.make 0 98 = true :=
  Span.join run96_clear_05 run96_clear_6 rfl rfl
theorem run96_clear_07 : run96.r.part run96.make 0 112 = true :=
  Span.join run96_clear_06 run96_clear_7 rfl rfl
theorem run96_clear : run96.r.part run96.make 0 run96.r.count = true :=
  Span.join run96_clear_07 run96_clear_8 rfl rfl
theorem run97_clear : run97.r.part run97.make 0 run97.r.count = true := by decide +kernel

end AsIf.Log1pDiv
