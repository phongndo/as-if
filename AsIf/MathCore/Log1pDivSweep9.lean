import AsIf.MathCore.Log1pDivRuns

/-! The sweeps of the function, part 9. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run117_clear_0 : run117.r.part run117.make 0 13 = true := by decide +kernel
theorem run117_clear_1 : run117.r.part run117.make 13 13 = true := by decide +kernel
theorem run117_clear_2 : run117.r.part run117.make 26 13 = true := by decide +kernel
theorem run117_clear_3 : run117.r.part run117.make 39 13 = true := by decide +kernel
theorem run117_clear_4 : run117.r.part run117.make 52 13 = true := by decide +kernel
theorem run117_clear_5 : run117.r.part run117.make 65 13 = true := by decide +kernel
theorem run117_clear_6 : run117.r.part run117.make 78 13 = true := by decide +kernel
theorem run117_clear_7 : run117.r.part run117.make 91 13 = true := by decide +kernel
theorem run117_clear_8 : run117.r.part run117.make 104 13 = true := by decide +kernel
theorem run117_clear_9 : run117.r.part run117.make 117 11 = true := by decide +kernel
theorem run117_clear_01 : run117.r.part run117.make 0 26 = true :=
  Span.join run117_clear_0 run117_clear_1 rfl rfl
theorem run117_clear_02 : run117.r.part run117.make 0 39 = true :=
  Span.join run117_clear_01 run117_clear_2 rfl rfl
theorem run117_clear_03 : run117.r.part run117.make 0 52 = true :=
  Span.join run117_clear_02 run117_clear_3 rfl rfl
theorem run117_clear_04 : run117.r.part run117.make 0 65 = true :=
  Span.join run117_clear_03 run117_clear_4 rfl rfl
theorem run117_clear_05 : run117.r.part run117.make 0 78 = true :=
  Span.join run117_clear_04 run117_clear_5 rfl rfl
theorem run117_clear_06 : run117.r.part run117.make 0 91 = true :=
  Span.join run117_clear_05 run117_clear_6 rfl rfl
theorem run117_clear_07 : run117.r.part run117.make 0 104 = true :=
  Span.join run117_clear_06 run117_clear_7 rfl rfl
theorem run117_clear_08 : run117.r.part run117.make 0 117 = true :=
  Span.join run117_clear_07 run117_clear_8 rfl rfl
theorem run117_clear : run117.r.part run117.make 0 run117.r.count = true :=
  Span.join run117_clear_08 run117_clear_9 rfl rfl
theorem run118_clear_0 : run118.r.part run118.make 0 13 = true := by decide +kernel
theorem run118_clear_1 : run118.r.part run118.make 13 13 = true := by decide +kernel
theorem run118_clear_2 : run118.r.part run118.make 26 13 = true := by decide +kernel
theorem run118_clear_3 : run118.r.part run118.make 39 13 = true := by decide +kernel
theorem run118_clear_4 : run118.r.part run118.make 52 13 = true := by decide +kernel
theorem run118_clear_5 : run118.r.part run118.make 65 13 = true := by decide +kernel
theorem run118_clear_6 : run118.r.part run118.make 78 13 = true := by decide +kernel
theorem run118_clear_7 : run118.r.part run118.make 91 13 = true := by decide +kernel
theorem run118_clear_8 : run118.r.part run118.make 104 13 = true := by decide +kernel
theorem run118_clear_9 : run118.r.part run118.make 117 11 = true := by decide +kernel
theorem run118_clear_01 : run118.r.part run118.make 0 26 = true :=
  Span.join run118_clear_0 run118_clear_1 rfl rfl
theorem run118_clear_02 : run118.r.part run118.make 0 39 = true :=
  Span.join run118_clear_01 run118_clear_2 rfl rfl
theorem run118_clear_03 : run118.r.part run118.make 0 52 = true :=
  Span.join run118_clear_02 run118_clear_3 rfl rfl
theorem run118_clear_04 : run118.r.part run118.make 0 65 = true :=
  Span.join run118_clear_03 run118_clear_4 rfl rfl
theorem run118_clear_05 : run118.r.part run118.make 0 78 = true :=
  Span.join run118_clear_04 run118_clear_5 rfl rfl
theorem run118_clear_06 : run118.r.part run118.make 0 91 = true :=
  Span.join run118_clear_05 run118_clear_6 rfl rfl
theorem run118_clear_07 : run118.r.part run118.make 0 104 = true :=
  Span.join run118_clear_06 run118_clear_7 rfl rfl
theorem run118_clear_08 : run118.r.part run118.make 0 117 = true :=
  Span.join run118_clear_07 run118_clear_8 rfl rfl
theorem run118_clear : run118.r.part run118.make 0 run118.r.count = true :=
  Span.join run118_clear_08 run118_clear_9 rfl rfl
theorem run119_clear_0 : run119.r.part run119.make 0 13 = true := by decide +kernel
theorem run119_clear_1 : run119.r.part run119.make 13 13 = true := by decide +kernel
theorem run119_clear_2 : run119.r.part run119.make 26 13 = true := by decide +kernel
theorem run119_clear_3 : run119.r.part run119.make 39 13 = true := by decide +kernel
theorem run119_clear_4 : run119.r.part run119.make 52 13 = true := by decide +kernel
theorem run119_clear_5 : run119.r.part run119.make 65 13 = true := by decide +kernel
theorem run119_clear_6 : run119.r.part run119.make 78 13 = true := by decide +kernel
theorem run119_clear_7 : run119.r.part run119.make 91 13 = true := by decide +kernel
theorem run119_clear_8 : run119.r.part run119.make 104 13 = true := by decide +kernel
theorem run119_clear_9 : run119.r.part run119.make 117 11 = true := by decide +kernel
theorem run119_clear_01 : run119.r.part run119.make 0 26 = true :=
  Span.join run119_clear_0 run119_clear_1 rfl rfl
theorem run119_clear_02 : run119.r.part run119.make 0 39 = true :=
  Span.join run119_clear_01 run119_clear_2 rfl rfl
theorem run119_clear_03 : run119.r.part run119.make 0 52 = true :=
  Span.join run119_clear_02 run119_clear_3 rfl rfl
theorem run119_clear_04 : run119.r.part run119.make 0 65 = true :=
  Span.join run119_clear_03 run119_clear_4 rfl rfl
theorem run119_clear_05 : run119.r.part run119.make 0 78 = true :=
  Span.join run119_clear_04 run119_clear_5 rfl rfl
theorem run119_clear_06 : run119.r.part run119.make 0 91 = true :=
  Span.join run119_clear_05 run119_clear_6 rfl rfl
theorem run119_clear_07 : run119.r.part run119.make 0 104 = true :=
  Span.join run119_clear_06 run119_clear_7 rfl rfl
theorem run119_clear_08 : run119.r.part run119.make 0 117 = true :=
  Span.join run119_clear_07 run119_clear_8 rfl rfl
theorem run119_clear : run119.r.part run119.make 0 run119.r.count = true :=
  Span.join run119_clear_08 run119_clear_9 rfl rfl
theorem run120_clear_0 : run120.r.part run120.make 0 13 = true := by decide +kernel
theorem run120_clear_1 : run120.r.part run120.make 13 13 = true := by decide +kernel
theorem run120_clear_2 : run120.r.part run120.make 26 13 = true := by decide +kernel
theorem run120_clear_3 : run120.r.part run120.make 39 13 = true := by decide +kernel
theorem run120_clear_4 : run120.r.part run120.make 52 13 = true := by decide +kernel
theorem run120_clear_5 : run120.r.part run120.make 65 13 = true := by decide +kernel
theorem run120_clear_6 : run120.r.part run120.make 78 13 = true := by decide +kernel
theorem run120_clear_7 : run120.r.part run120.make 91 13 = true := by decide +kernel
theorem run120_clear_8 : run120.r.part run120.make 104 13 = true := by decide +kernel
theorem run120_clear_9 : run120.r.part run120.make 117 11 = true := by decide +kernel
theorem run120_clear_01 : run120.r.part run120.make 0 26 = true :=
  Span.join run120_clear_0 run120_clear_1 rfl rfl
theorem run120_clear_02 : run120.r.part run120.make 0 39 = true :=
  Span.join run120_clear_01 run120_clear_2 rfl rfl
theorem run120_clear_03 : run120.r.part run120.make 0 52 = true :=
  Span.join run120_clear_02 run120_clear_3 rfl rfl
theorem run120_clear_04 : run120.r.part run120.make 0 65 = true :=
  Span.join run120_clear_03 run120_clear_4 rfl rfl
theorem run120_clear_05 : run120.r.part run120.make 0 78 = true :=
  Span.join run120_clear_04 run120_clear_5 rfl rfl
theorem run120_clear_06 : run120.r.part run120.make 0 91 = true :=
  Span.join run120_clear_05 run120_clear_6 rfl rfl
theorem run120_clear_07 : run120.r.part run120.make 0 104 = true :=
  Span.join run120_clear_06 run120_clear_7 rfl rfl
theorem run120_clear_08 : run120.r.part run120.make 0 117 = true :=
  Span.join run120_clear_07 run120_clear_8 rfl rfl
theorem run120_clear : run120.r.part run120.make 0 run120.r.count = true :=
  Span.join run120_clear_08 run120_clear_9 rfl rfl

end AsIf.Log1pDiv
