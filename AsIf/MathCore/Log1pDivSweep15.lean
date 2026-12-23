import AsIf.MathCore.Log1pDivRuns

/-! The sweeps of the function, part 15. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run143_clear_0 : run143.r.part run143.make 0 13 = true := by decide +kernel
theorem run143_clear_1 : run143.r.part run143.make 13 13 = true := by decide +kernel
theorem run143_clear_2 : run143.r.part run143.make 26 13 = true := by decide +kernel
theorem run143_clear_3 : run143.r.part run143.make 39 13 = true := by decide +kernel
theorem run143_clear_4 : run143.r.part run143.make 52 13 = true := by decide +kernel
theorem run143_clear_5 : run143.r.part run143.make 65 13 = true := by decide +kernel
theorem run143_clear_6 : run143.r.part run143.make 78 13 = true := by decide +kernel
theorem run143_clear_7 : run143.r.part run143.make 91 13 = true := by decide +kernel
theorem run143_clear_8 : run143.r.part run143.make 104 13 = true := by decide +kernel
theorem run143_clear_9 : run143.r.part run143.make 117 11 = true := by decide +kernel
theorem run143_clear_01 : run143.r.part run143.make 0 26 = true :=
  Span.join run143_clear_0 run143_clear_1 rfl rfl
theorem run143_clear_02 : run143.r.part run143.make 0 39 = true :=
  Span.join run143_clear_01 run143_clear_2 rfl rfl
theorem run143_clear_03 : run143.r.part run143.make 0 52 = true :=
  Span.join run143_clear_02 run143_clear_3 rfl rfl
theorem run143_clear_04 : run143.r.part run143.make 0 65 = true :=
  Span.join run143_clear_03 run143_clear_4 rfl rfl
theorem run143_clear_05 : run143.r.part run143.make 0 78 = true :=
  Span.join run143_clear_04 run143_clear_5 rfl rfl
theorem run143_clear_06 : run143.r.part run143.make 0 91 = true :=
  Span.join run143_clear_05 run143_clear_6 rfl rfl
theorem run143_clear_07 : run143.r.part run143.make 0 104 = true :=
  Span.join run143_clear_06 run143_clear_7 rfl rfl
theorem run143_clear_08 : run143.r.part run143.make 0 117 = true :=
  Span.join run143_clear_07 run143_clear_8 rfl rfl
theorem run143_clear : run143.r.part run143.make 0 run143.r.count = true :=
  Span.join run143_clear_08 run143_clear_9 rfl rfl
theorem run144_clear_0 : run144.r.part run144.make 0 13 = true := by decide +kernel
theorem run144_clear_1 : run144.r.part run144.make 13 13 = true := by decide +kernel
theorem run144_clear_2 : run144.r.part run144.make 26 13 = true := by decide +kernel
theorem run144_clear_3 : run144.r.part run144.make 39 13 = true := by decide +kernel
theorem run144_clear_4 : run144.r.part run144.make 52 13 = true := by decide +kernel
theorem run144_clear_5 : run144.r.part run144.make 65 13 = true := by decide +kernel
theorem run144_clear_6 : run144.r.part run144.make 78 13 = true := by decide +kernel
theorem run144_clear_7 : run144.r.part run144.make 91 13 = true := by decide +kernel
theorem run144_clear_8 : run144.r.part run144.make 104 13 = true := by decide +kernel
theorem run144_clear_9 : run144.r.part run144.make 117 11 = true := by decide +kernel
theorem run144_clear_01 : run144.r.part run144.make 0 26 = true :=
  Span.join run144_clear_0 run144_clear_1 rfl rfl
theorem run144_clear_02 : run144.r.part run144.make 0 39 = true :=
  Span.join run144_clear_01 run144_clear_2 rfl rfl
theorem run144_clear_03 : run144.r.part run144.make 0 52 = true :=
  Span.join run144_clear_02 run144_clear_3 rfl rfl
theorem run144_clear_04 : run144.r.part run144.make 0 65 = true :=
  Span.join run144_clear_03 run144_clear_4 rfl rfl
theorem run144_clear_05 : run144.r.part run144.make 0 78 = true :=
  Span.join run144_clear_04 run144_clear_5 rfl rfl
theorem run144_clear_06 : run144.r.part run144.make 0 91 = true :=
  Span.join run144_clear_05 run144_clear_6 rfl rfl
theorem run144_clear_07 : run144.r.part run144.make 0 104 = true :=
  Span.join run144_clear_06 run144_clear_7 rfl rfl
theorem run144_clear_08 : run144.r.part run144.make 0 117 = true :=
  Span.join run144_clear_07 run144_clear_8 rfl rfl
theorem run144_clear : run144.r.part run144.make 0 run144.r.count = true :=
  Span.join run144_clear_08 run144_clear_9 rfl rfl
theorem run145_clear_0 : run145.r.part run145.make 0 13 = true := by decide +kernel
theorem run145_clear_1 : run145.r.part run145.make 13 13 = true := by decide +kernel
theorem run145_clear_2 : run145.r.part run145.make 26 13 = true := by decide +kernel
theorem run145_clear_3 : run145.r.part run145.make 39 13 = true := by decide +kernel
theorem run145_clear_4 : run145.r.part run145.make 52 13 = true := by decide +kernel
theorem run145_clear_5 : run145.r.part run145.make 65 13 = true := by decide +kernel
theorem run145_clear_6 : run145.r.part run145.make 78 13 = true := by decide +kernel
theorem run145_clear_7 : run145.r.part run145.make 91 13 = true := by decide +kernel
theorem run145_clear_8 : run145.r.part run145.make 104 13 = true := by decide +kernel
theorem run145_clear_9 : run145.r.part run145.make 117 11 = true := by decide +kernel
theorem run145_clear_01 : run145.r.part run145.make 0 26 = true :=
  Span.join run145_clear_0 run145_clear_1 rfl rfl
theorem run145_clear_02 : run145.r.part run145.make 0 39 = true :=
  Span.join run145_clear_01 run145_clear_2 rfl rfl
theorem run145_clear_03 : run145.r.part run145.make 0 52 = true :=
  Span.join run145_clear_02 run145_clear_3 rfl rfl
theorem run145_clear_04 : run145.r.part run145.make 0 65 = true :=
  Span.join run145_clear_03 run145_clear_4 rfl rfl
theorem run145_clear_05 : run145.r.part run145.make 0 78 = true :=
  Span.join run145_clear_04 run145_clear_5 rfl rfl
theorem run145_clear_06 : run145.r.part run145.make 0 91 = true :=
  Span.join run145_clear_05 run145_clear_6 rfl rfl
theorem run145_clear_07 : run145.r.part run145.make 0 104 = true :=
  Span.join run145_clear_06 run145_clear_7 rfl rfl
theorem run145_clear_08 : run145.r.part run145.make 0 117 = true :=
  Span.join run145_clear_07 run145_clear_8 rfl rfl
theorem run145_clear : run145.r.part run145.make 0 run145.r.count = true :=
  Span.join run145_clear_08 run145_clear_9 rfl rfl
theorem run146_clear_0 : run146.r.part run146.make 0 13 = true := by decide +kernel
theorem run146_clear_1 : run146.r.part run146.make 13 13 = true := by decide +kernel
theorem run146_clear_2 : run146.r.part run146.make 26 13 = true := by decide +kernel
theorem run146_clear_3 : run146.r.part run146.make 39 13 = true := by decide +kernel
theorem run146_clear_4 : run146.r.part run146.make 52 13 = true := by decide +kernel
theorem run146_clear_5 : run146.r.part run146.make 65 13 = true := by decide +kernel
theorem run146_clear_6 : run146.r.part run146.make 78 13 = true := by decide +kernel
theorem run146_clear_7 : run146.r.part run146.make 91 13 = true := by decide +kernel
theorem run146_clear_8 : run146.r.part run146.make 104 13 = true := by decide +kernel
theorem run146_clear_9 : run146.r.part run146.make 117 11 = true := by decide +kernel
theorem run146_clear_01 : run146.r.part run146.make 0 26 = true :=
  Span.join run146_clear_0 run146_clear_1 rfl rfl
theorem run146_clear_02 : run146.r.part run146.make 0 39 = true :=
  Span.join run146_clear_01 run146_clear_2 rfl rfl
theorem run146_clear_03 : run146.r.part run146.make 0 52 = true :=
  Span.join run146_clear_02 run146_clear_3 rfl rfl
theorem run146_clear_04 : run146.r.part run146.make 0 65 = true :=
  Span.join run146_clear_03 run146_clear_4 rfl rfl
theorem run146_clear_05 : run146.r.part run146.make 0 78 = true :=
  Span.join run146_clear_04 run146_clear_5 rfl rfl
theorem run146_clear_06 : run146.r.part run146.make 0 91 = true :=
  Span.join run146_clear_05 run146_clear_6 rfl rfl
theorem run146_clear_07 : run146.r.part run146.make 0 104 = true :=
  Span.join run146_clear_06 run146_clear_7 rfl rfl
theorem run146_clear_08 : run146.r.part run146.make 0 117 = true :=
  Span.join run146_clear_07 run146_clear_8 rfl rfl
theorem run146_clear : run146.r.part run146.make 0 run146.r.count = true :=
  Span.join run146_clear_08 run146_clear_9 rfl rfl

end AsIf.Log1pDiv
