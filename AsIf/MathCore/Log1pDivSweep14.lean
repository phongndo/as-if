import AsIf.MathCore.Log1pDivRuns

/-! The sweeps of the function, part 14. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run137_clear_0 : run137.r.part run137.make 0 13 = true := by decide +kernel
theorem run137_clear_1 : run137.r.part run137.make 13 13 = true := by decide +kernel
theorem run137_clear_2 : run137.r.part run137.make 26 13 = true := by decide +kernel
theorem run137_clear_3 : run137.r.part run137.make 39 13 = true := by decide +kernel
theorem run137_clear_4 : run137.r.part run137.make 52 13 = true := by decide +kernel
theorem run137_clear_5 : run137.r.part run137.make 65 13 = true := by decide +kernel
theorem run137_clear_6 : run137.r.part run137.make 78 13 = true := by decide +kernel
theorem run137_clear_7 : run137.r.part run137.make 91 13 = true := by decide +kernel
theorem run137_clear_8 : run137.r.part run137.make 104 13 = true := by decide +kernel
theorem run137_clear_9 : run137.r.part run137.make 117 11 = true := by decide +kernel
theorem run137_clear_01 : run137.r.part run137.make 0 26 = true :=
  Span.join run137_clear_0 run137_clear_1 rfl rfl
theorem run137_clear_02 : run137.r.part run137.make 0 39 = true :=
  Span.join run137_clear_01 run137_clear_2 rfl rfl
theorem run137_clear_03 : run137.r.part run137.make 0 52 = true :=
  Span.join run137_clear_02 run137_clear_3 rfl rfl
theorem run137_clear_04 : run137.r.part run137.make 0 65 = true :=
  Span.join run137_clear_03 run137_clear_4 rfl rfl
theorem run137_clear_05 : run137.r.part run137.make 0 78 = true :=
  Span.join run137_clear_04 run137_clear_5 rfl rfl
theorem run137_clear_06 : run137.r.part run137.make 0 91 = true :=
  Span.join run137_clear_05 run137_clear_6 rfl rfl
theorem run137_clear_07 : run137.r.part run137.make 0 104 = true :=
  Span.join run137_clear_06 run137_clear_7 rfl rfl
theorem run137_clear_08 : run137.r.part run137.make 0 117 = true :=
  Span.join run137_clear_07 run137_clear_8 rfl rfl
theorem run137_clear : run137.r.part run137.make 0 run137.r.count = true :=
  Span.join run137_clear_08 run137_clear_9 rfl rfl
theorem run138_clear_0 : run138.r.part run138.make 0 13 = true := by decide +kernel
theorem run138_clear_1 : run138.r.part run138.make 13 13 = true := by decide +kernel
theorem run138_clear_2 : run138.r.part run138.make 26 13 = true := by decide +kernel
theorem run138_clear_3 : run138.r.part run138.make 39 13 = true := by decide +kernel
theorem run138_clear_4 : run138.r.part run138.make 52 13 = true := by decide +kernel
theorem run138_clear_5 : run138.r.part run138.make 65 13 = true := by decide +kernel
theorem run138_clear_6 : run138.r.part run138.make 78 13 = true := by decide +kernel
theorem run138_clear_7 : run138.r.part run138.make 91 13 = true := by decide +kernel
theorem run138_clear_8 : run138.r.part run138.make 104 13 = true := by decide +kernel
theorem run138_clear_9 : run138.r.part run138.make 117 11 = true := by decide +kernel
theorem run138_clear_01 : run138.r.part run138.make 0 26 = true :=
  Span.join run138_clear_0 run138_clear_1 rfl rfl
theorem run138_clear_02 : run138.r.part run138.make 0 39 = true :=
  Span.join run138_clear_01 run138_clear_2 rfl rfl
theorem run138_clear_03 : run138.r.part run138.make 0 52 = true :=
  Span.join run138_clear_02 run138_clear_3 rfl rfl
theorem run138_clear_04 : run138.r.part run138.make 0 65 = true :=
  Span.join run138_clear_03 run138_clear_4 rfl rfl
theorem run138_clear_05 : run138.r.part run138.make 0 78 = true :=
  Span.join run138_clear_04 run138_clear_5 rfl rfl
theorem run138_clear_06 : run138.r.part run138.make 0 91 = true :=
  Span.join run138_clear_05 run138_clear_6 rfl rfl
theorem run138_clear_07 : run138.r.part run138.make 0 104 = true :=
  Span.join run138_clear_06 run138_clear_7 rfl rfl
theorem run138_clear_08 : run138.r.part run138.make 0 117 = true :=
  Span.join run138_clear_07 run138_clear_8 rfl rfl
theorem run138_clear : run138.r.part run138.make 0 run138.r.count = true :=
  Span.join run138_clear_08 run138_clear_9 rfl rfl
theorem run139_clear_0 : run139.r.part run139.make 0 13 = true := by decide +kernel
theorem run139_clear_1 : run139.r.part run139.make 13 13 = true := by decide +kernel
theorem run139_clear_2 : run139.r.part run139.make 26 13 = true := by decide +kernel
theorem run139_clear_3 : run139.r.part run139.make 39 13 = true := by decide +kernel
theorem run139_clear_4 : run139.r.part run139.make 52 13 = true := by decide +kernel
theorem run139_clear_5 : run139.r.part run139.make 65 13 = true := by decide +kernel
theorem run139_clear_6 : run139.r.part run139.make 78 13 = true := by decide +kernel
theorem run139_clear_7 : run139.r.part run139.make 91 13 = true := by decide +kernel
theorem run139_clear_8 : run139.r.part run139.make 104 13 = true := by decide +kernel
theorem run139_clear_9 : run139.r.part run139.make 117 10 = true := by decide +kernel
theorem run139_clear_01 : run139.r.part run139.make 0 26 = true :=
  Span.join run139_clear_0 run139_clear_1 rfl rfl
theorem run139_clear_02 : run139.r.part run139.make 0 39 = true :=
  Span.join run139_clear_01 run139_clear_2 rfl rfl
theorem run139_clear_03 : run139.r.part run139.make 0 52 = true :=
  Span.join run139_clear_02 run139_clear_3 rfl rfl
theorem run139_clear_04 : run139.r.part run139.make 0 65 = true :=
  Span.join run139_clear_03 run139_clear_4 rfl rfl
theorem run139_clear_05 : run139.r.part run139.make 0 78 = true :=
  Span.join run139_clear_04 run139_clear_5 rfl rfl
theorem run139_clear_06 : run139.r.part run139.make 0 91 = true :=
  Span.join run139_clear_05 run139_clear_6 rfl rfl
theorem run139_clear_07 : run139.r.part run139.make 0 104 = true :=
  Span.join run139_clear_06 run139_clear_7 rfl rfl
theorem run139_clear_08 : run139.r.part run139.make 0 117 = true :=
  Span.join run139_clear_07 run139_clear_8 rfl rfl
theorem run139_clear : run139.r.part run139.make 0 run139.r.count = true :=
  Span.join run139_clear_08 run139_clear_9 rfl rfl
theorem run140_clear : run140.r.part run140.make 0 run140.r.count = true := by decide +kernel
theorem run141_clear : run141.r.part run141.make 0 run141.r.count = true := by decide +kernel
theorem run142_clear_0 : run142.r.part run142.make 0 13 = true := by decide +kernel
theorem run142_clear_1 : run142.r.part run142.make 13 13 = true := by decide +kernel
theorem run142_clear_2 : run142.r.part run142.make 26 13 = true := by decide +kernel
theorem run142_clear_3 : run142.r.part run142.make 39 13 = true := by decide +kernel
theorem run142_clear_4 : run142.r.part run142.make 52 13 = true := by decide +kernel
theorem run142_clear_5 : run142.r.part run142.make 65 13 = true := by decide +kernel
theorem run142_clear_6 : run142.r.part run142.make 78 13 = true := by decide +kernel
theorem run142_clear_7 : run142.r.part run142.make 91 13 = true := by decide +kernel
theorem run142_clear_8 : run142.r.part run142.make 104 13 = true := by decide +kernel
theorem run142_clear_9 : run142.r.part run142.make 117 11 = true := by decide +kernel
theorem run142_clear_01 : run142.r.part run142.make 0 26 = true :=
  Span.join run142_clear_0 run142_clear_1 rfl rfl
theorem run142_clear_02 : run142.r.part run142.make 0 39 = true :=
  Span.join run142_clear_01 run142_clear_2 rfl rfl
theorem run142_clear_03 : run142.r.part run142.make 0 52 = true :=
  Span.join run142_clear_02 run142_clear_3 rfl rfl
theorem run142_clear_04 : run142.r.part run142.make 0 65 = true :=
  Span.join run142_clear_03 run142_clear_4 rfl rfl
theorem run142_clear_05 : run142.r.part run142.make 0 78 = true :=
  Span.join run142_clear_04 run142_clear_5 rfl rfl
theorem run142_clear_06 : run142.r.part run142.make 0 91 = true :=
  Span.join run142_clear_05 run142_clear_6 rfl rfl
theorem run142_clear_07 : run142.r.part run142.make 0 104 = true :=
  Span.join run142_clear_06 run142_clear_7 rfl rfl
theorem run142_clear_08 : run142.r.part run142.make 0 117 = true :=
  Span.join run142_clear_07 run142_clear_8 rfl rfl
theorem run142_clear : run142.r.part run142.make 0 run142.r.count = true :=
  Span.join run142_clear_08 run142_clear_9 rfl rfl

end AsIf.Log1pDiv
