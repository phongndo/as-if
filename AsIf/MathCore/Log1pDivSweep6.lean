import AsIf.MathCore.Log1pDivRuns

/-! The sweeps of the function, part 6. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run105_clear_0 : run105.r.part run105.make 0 13 = true := by decide +kernel
theorem run105_clear_1 : run105.r.part run105.make 13 13 = true := by decide +kernel
theorem run105_clear_2 : run105.r.part run105.make 26 13 = true := by decide +kernel
theorem run105_clear_3 : run105.r.part run105.make 39 13 = true := by decide +kernel
theorem run105_clear_4 : run105.r.part run105.make 52 13 = true := by decide +kernel
theorem run105_clear_5 : run105.r.part run105.make 65 13 = true := by decide +kernel
theorem run105_clear_6 : run105.r.part run105.make 78 13 = true := by decide +kernel
theorem run105_clear_7 : run105.r.part run105.make 91 13 = true := by decide +kernel
theorem run105_clear_8 : run105.r.part run105.make 104 13 = true := by decide +kernel
theorem run105_clear_9 : run105.r.part run105.make 117 11 = true := by decide +kernel
theorem run105_clear_01 : run105.r.part run105.make 0 26 = true :=
  Span.join run105_clear_0 run105_clear_1 rfl rfl
theorem run105_clear_02 : run105.r.part run105.make 0 39 = true :=
  Span.join run105_clear_01 run105_clear_2 rfl rfl
theorem run105_clear_03 : run105.r.part run105.make 0 52 = true :=
  Span.join run105_clear_02 run105_clear_3 rfl rfl
theorem run105_clear_04 : run105.r.part run105.make 0 65 = true :=
  Span.join run105_clear_03 run105_clear_4 rfl rfl
theorem run105_clear_05 : run105.r.part run105.make 0 78 = true :=
  Span.join run105_clear_04 run105_clear_5 rfl rfl
theorem run105_clear_06 : run105.r.part run105.make 0 91 = true :=
  Span.join run105_clear_05 run105_clear_6 rfl rfl
theorem run105_clear_07 : run105.r.part run105.make 0 104 = true :=
  Span.join run105_clear_06 run105_clear_7 rfl rfl
theorem run105_clear_08 : run105.r.part run105.make 0 117 = true :=
  Span.join run105_clear_07 run105_clear_8 rfl rfl
theorem run105_clear : run105.r.part run105.make 0 run105.r.count = true :=
  Span.join run105_clear_08 run105_clear_9 rfl rfl
theorem run106_clear_0 : run106.r.part run106.make 0 13 = true := by decide +kernel
theorem run106_clear_1 : run106.r.part run106.make 13 13 = true := by decide +kernel
theorem run106_clear_2 : run106.r.part run106.make 26 13 = true := by decide +kernel
theorem run106_clear_3 : run106.r.part run106.make 39 13 = true := by decide +kernel
theorem run106_clear_4 : run106.r.part run106.make 52 13 = true := by decide +kernel
theorem run106_clear_5 : run106.r.part run106.make 65 13 = true := by decide +kernel
theorem run106_clear_6 : run106.r.part run106.make 78 13 = true := by decide +kernel
theorem run106_clear_7 : run106.r.part run106.make 91 13 = true := by decide +kernel
theorem run106_clear_8 : run106.r.part run106.make 104 13 = true := by decide +kernel
theorem run106_clear_9 : run106.r.part run106.make 117 11 = true := by decide +kernel
theorem run106_clear_01 : run106.r.part run106.make 0 26 = true :=
  Span.join run106_clear_0 run106_clear_1 rfl rfl
theorem run106_clear_02 : run106.r.part run106.make 0 39 = true :=
  Span.join run106_clear_01 run106_clear_2 rfl rfl
theorem run106_clear_03 : run106.r.part run106.make 0 52 = true :=
  Span.join run106_clear_02 run106_clear_3 rfl rfl
theorem run106_clear_04 : run106.r.part run106.make 0 65 = true :=
  Span.join run106_clear_03 run106_clear_4 rfl rfl
theorem run106_clear_05 : run106.r.part run106.make 0 78 = true :=
  Span.join run106_clear_04 run106_clear_5 rfl rfl
theorem run106_clear_06 : run106.r.part run106.make 0 91 = true :=
  Span.join run106_clear_05 run106_clear_6 rfl rfl
theorem run106_clear_07 : run106.r.part run106.make 0 104 = true :=
  Span.join run106_clear_06 run106_clear_7 rfl rfl
theorem run106_clear_08 : run106.r.part run106.make 0 117 = true :=
  Span.join run106_clear_07 run106_clear_8 rfl rfl
theorem run106_clear : run106.r.part run106.make 0 run106.r.count = true :=
  Span.join run106_clear_08 run106_clear_9 rfl rfl
theorem run107_clear_0 : run107.r.part run107.make 0 13 = true := by decide +kernel
theorem run107_clear_1 : run107.r.part run107.make 13 13 = true := by decide +kernel
theorem run107_clear_2 : run107.r.part run107.make 26 13 = true := by decide +kernel
theorem run107_clear_3 : run107.r.part run107.make 39 13 = true := by decide +kernel
theorem run107_clear_4 : run107.r.part run107.make 52 13 = true := by decide +kernel
theorem run107_clear_5 : run107.r.part run107.make 65 13 = true := by decide +kernel
theorem run107_clear_6 : run107.r.part run107.make 78 13 = true := by decide +kernel
theorem run107_clear_7 : run107.r.part run107.make 91 13 = true := by decide +kernel
theorem run107_clear_8 : run107.r.part run107.make 104 13 = true := by decide +kernel
theorem run107_clear_9 : run107.r.part run107.make 117 11 = true := by decide +kernel
theorem run107_clear_01 : run107.r.part run107.make 0 26 = true :=
  Span.join run107_clear_0 run107_clear_1 rfl rfl
theorem run107_clear_02 : run107.r.part run107.make 0 39 = true :=
  Span.join run107_clear_01 run107_clear_2 rfl rfl
theorem run107_clear_03 : run107.r.part run107.make 0 52 = true :=
  Span.join run107_clear_02 run107_clear_3 rfl rfl
theorem run107_clear_04 : run107.r.part run107.make 0 65 = true :=
  Span.join run107_clear_03 run107_clear_4 rfl rfl
theorem run107_clear_05 : run107.r.part run107.make 0 78 = true :=
  Span.join run107_clear_04 run107_clear_5 rfl rfl
theorem run107_clear_06 : run107.r.part run107.make 0 91 = true :=
  Span.join run107_clear_05 run107_clear_6 rfl rfl
theorem run107_clear_07 : run107.r.part run107.make 0 104 = true :=
  Span.join run107_clear_06 run107_clear_7 rfl rfl
theorem run107_clear_08 : run107.r.part run107.make 0 117 = true :=
  Span.join run107_clear_07 run107_clear_8 rfl rfl
theorem run107_clear : run107.r.part run107.make 0 run107.r.count = true :=
  Span.join run107_clear_08 run107_clear_9 rfl rfl
theorem run108_clear_0 : run108.r.part run108.make 0 13 = true := by decide +kernel
theorem run108_clear_1 : run108.r.part run108.make 13 13 = true := by decide +kernel
theorem run108_clear_2 : run108.r.part run108.make 26 13 = true := by decide +kernel
theorem run108_clear_3 : run108.r.part run108.make 39 13 = true := by decide +kernel
theorem run108_clear_4 : run108.r.part run108.make 52 13 = true := by decide +kernel
theorem run108_clear_5 : run108.r.part run108.make 65 13 = true := by decide +kernel
theorem run108_clear_6 : run108.r.part run108.make 78 13 = true := by decide +kernel
theorem run108_clear_7 : run108.r.part run108.make 91 13 = true := by decide +kernel
theorem run108_clear_8 : run108.r.part run108.make 104 13 = true := by decide +kernel
theorem run108_clear_9 : run108.r.part run108.make 117 11 = true := by decide +kernel
theorem run108_clear_01 : run108.r.part run108.make 0 26 = true :=
  Span.join run108_clear_0 run108_clear_1 rfl rfl
theorem run108_clear_02 : run108.r.part run108.make 0 39 = true :=
  Span.join run108_clear_01 run108_clear_2 rfl rfl
theorem run108_clear_03 : run108.r.part run108.make 0 52 = true :=
  Span.join run108_clear_02 run108_clear_3 rfl rfl
theorem run108_clear_04 : run108.r.part run108.make 0 65 = true :=
  Span.join run108_clear_03 run108_clear_4 rfl rfl
theorem run108_clear_05 : run108.r.part run108.make 0 78 = true :=
  Span.join run108_clear_04 run108_clear_5 rfl rfl
theorem run108_clear_06 : run108.r.part run108.make 0 91 = true :=
  Span.join run108_clear_05 run108_clear_6 rfl rfl
theorem run108_clear_07 : run108.r.part run108.make 0 104 = true :=
  Span.join run108_clear_06 run108_clear_7 rfl rfl
theorem run108_clear_08 : run108.r.part run108.make 0 117 = true :=
  Span.join run108_clear_07 run108_clear_8 rfl rfl
theorem run108_clear : run108.r.part run108.make 0 run108.r.count = true :=
  Span.join run108_clear_08 run108_clear_9 rfl rfl

end AsIf.Log1pDiv
