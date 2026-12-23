import AsIf.MathCore.Log1pDivRuns

/-! The sweeps of the function, part 22. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run185_clear_0 : run185.r.part run185.make 0 13 = true := by decide +kernel
theorem run185_clear_1 : run185.r.part run185.make 13 13 = true := by decide +kernel
theorem run185_clear_2 : run185.r.part run185.make 26 13 = true := by decide +kernel
theorem run185_clear_3 : run185.r.part run185.make 39 13 = true := by decide +kernel
theorem run185_clear_4 : run185.r.part run185.make 52 13 = true := by decide +kernel
theorem run185_clear_5 : run185.r.part run185.make 65 13 = true := by decide +kernel
theorem run185_clear_6 : run185.r.part run185.make 78 13 = true := by decide +kernel
theorem run185_clear_7 : run185.r.part run185.make 91 13 = true := by decide +kernel
theorem run185_clear_8 : run185.r.part run185.make 104 13 = true := by decide +kernel
theorem run185_clear_9 : run185.r.part run185.make 117 11 = true := by decide +kernel
theorem run185_clear_01 : run185.r.part run185.make 0 26 = true :=
  Span.join run185_clear_0 run185_clear_1 rfl rfl
theorem run185_clear_02 : run185.r.part run185.make 0 39 = true :=
  Span.join run185_clear_01 run185_clear_2 rfl rfl
theorem run185_clear_03 : run185.r.part run185.make 0 52 = true :=
  Span.join run185_clear_02 run185_clear_3 rfl rfl
theorem run185_clear_04 : run185.r.part run185.make 0 65 = true :=
  Span.join run185_clear_03 run185_clear_4 rfl rfl
theorem run185_clear_05 : run185.r.part run185.make 0 78 = true :=
  Span.join run185_clear_04 run185_clear_5 rfl rfl
theorem run185_clear_06 : run185.r.part run185.make 0 91 = true :=
  Span.join run185_clear_05 run185_clear_6 rfl rfl
theorem run185_clear_07 : run185.r.part run185.make 0 104 = true :=
  Span.join run185_clear_06 run185_clear_7 rfl rfl
theorem run185_clear_08 : run185.r.part run185.make 0 117 = true :=
  Span.join run185_clear_07 run185_clear_8 rfl rfl
theorem run185_clear : run185.r.part run185.make 0 run185.r.count = true :=
  Span.join run185_clear_08 run185_clear_9 rfl rfl
theorem run186_clear_0 : run186.r.part run186.make 0 13 = true := by decide +kernel
theorem run186_clear_1 : run186.r.part run186.make 13 13 = true := by decide +kernel
theorem run186_clear_2 : run186.r.part run186.make 26 13 = true := by decide +kernel
theorem run186_clear_3 : run186.r.part run186.make 39 13 = true := by decide +kernel
theorem run186_clear_4 : run186.r.part run186.make 52 13 = true := by decide +kernel
theorem run186_clear_5 : run186.r.part run186.make 65 13 = true := by decide +kernel
theorem run186_clear_6 : run186.r.part run186.make 78 13 = true := by decide +kernel
theorem run186_clear_7 : run186.r.part run186.make 91 13 = true := by decide +kernel
theorem run186_clear_8 : run186.r.part run186.make 104 13 = true := by decide +kernel
theorem run186_clear_9 : run186.r.part run186.make 117 11 = true := by decide +kernel
theorem run186_clear_01 : run186.r.part run186.make 0 26 = true :=
  Span.join run186_clear_0 run186_clear_1 rfl rfl
theorem run186_clear_02 : run186.r.part run186.make 0 39 = true :=
  Span.join run186_clear_01 run186_clear_2 rfl rfl
theorem run186_clear_03 : run186.r.part run186.make 0 52 = true :=
  Span.join run186_clear_02 run186_clear_3 rfl rfl
theorem run186_clear_04 : run186.r.part run186.make 0 65 = true :=
  Span.join run186_clear_03 run186_clear_4 rfl rfl
theorem run186_clear_05 : run186.r.part run186.make 0 78 = true :=
  Span.join run186_clear_04 run186_clear_5 rfl rfl
theorem run186_clear_06 : run186.r.part run186.make 0 91 = true :=
  Span.join run186_clear_05 run186_clear_6 rfl rfl
theorem run186_clear_07 : run186.r.part run186.make 0 104 = true :=
  Span.join run186_clear_06 run186_clear_7 rfl rfl
theorem run186_clear_08 : run186.r.part run186.make 0 117 = true :=
  Span.join run186_clear_07 run186_clear_8 rfl rfl
theorem run186_clear : run186.r.part run186.make 0 run186.r.count = true :=
  Span.join run186_clear_08 run186_clear_9 rfl rfl
theorem run187_clear_0 : run187.r.part run187.make 0 13 = true := by decide +kernel
theorem run187_clear_1 : run187.r.part run187.make 13 13 = true := by decide +kernel
theorem run187_clear_2 : run187.r.part run187.make 26 13 = true := by decide +kernel
theorem run187_clear_3 : run187.r.part run187.make 39 13 = true := by decide +kernel
theorem run187_clear_4 : run187.r.part run187.make 52 13 = true := by decide +kernel
theorem run187_clear_5 : run187.r.part run187.make 65 13 = true := by decide +kernel
theorem run187_clear_6 : run187.r.part run187.make 78 13 = true := by decide +kernel
theorem run187_clear_7 : run187.r.part run187.make 91 13 = true := by decide +kernel
theorem run187_clear_8 : run187.r.part run187.make 104 13 = true := by decide +kernel
theorem run187_clear_9 : run187.r.part run187.make 117 11 = true := by decide +kernel
theorem run187_clear_01 : run187.r.part run187.make 0 26 = true :=
  Span.join run187_clear_0 run187_clear_1 rfl rfl
theorem run187_clear_02 : run187.r.part run187.make 0 39 = true :=
  Span.join run187_clear_01 run187_clear_2 rfl rfl
theorem run187_clear_03 : run187.r.part run187.make 0 52 = true :=
  Span.join run187_clear_02 run187_clear_3 rfl rfl
theorem run187_clear_04 : run187.r.part run187.make 0 65 = true :=
  Span.join run187_clear_03 run187_clear_4 rfl rfl
theorem run187_clear_05 : run187.r.part run187.make 0 78 = true :=
  Span.join run187_clear_04 run187_clear_5 rfl rfl
theorem run187_clear_06 : run187.r.part run187.make 0 91 = true :=
  Span.join run187_clear_05 run187_clear_6 rfl rfl
theorem run187_clear_07 : run187.r.part run187.make 0 104 = true :=
  Span.join run187_clear_06 run187_clear_7 rfl rfl
theorem run187_clear_08 : run187.r.part run187.make 0 117 = true :=
  Span.join run187_clear_07 run187_clear_8 rfl rfl
theorem run187_clear : run187.r.part run187.make 0 run187.r.count = true :=
  Span.join run187_clear_08 run187_clear_9 rfl rfl
theorem run188_clear_0 : run188.r.part run188.make 0 13 = true := by decide +kernel
theorem run188_clear_1 : run188.r.part run188.make 13 13 = true := by decide +kernel
theorem run188_clear_2 : run188.r.part run188.make 26 13 = true := by decide +kernel
theorem run188_clear_3 : run188.r.part run188.make 39 13 = true := by decide +kernel
theorem run188_clear_4 : run188.r.part run188.make 52 13 = true := by decide +kernel
theorem run188_clear_5 : run188.r.part run188.make 65 13 = true := by decide +kernel
theorem run188_clear_6 : run188.r.part run188.make 78 13 = true := by decide +kernel
theorem run188_clear_7 : run188.r.part run188.make 91 13 = true := by decide +kernel
theorem run188_clear_8 : run188.r.part run188.make 104 13 = true := by decide +kernel
theorem run188_clear_9 : run188.r.part run188.make 117 11 = true := by decide +kernel
theorem run188_clear_01 : run188.r.part run188.make 0 26 = true :=
  Span.join run188_clear_0 run188_clear_1 rfl rfl
theorem run188_clear_02 : run188.r.part run188.make 0 39 = true :=
  Span.join run188_clear_01 run188_clear_2 rfl rfl
theorem run188_clear_03 : run188.r.part run188.make 0 52 = true :=
  Span.join run188_clear_02 run188_clear_3 rfl rfl
theorem run188_clear_04 : run188.r.part run188.make 0 65 = true :=
  Span.join run188_clear_03 run188_clear_4 rfl rfl
theorem run188_clear_05 : run188.r.part run188.make 0 78 = true :=
  Span.join run188_clear_04 run188_clear_5 rfl rfl
theorem run188_clear_06 : run188.r.part run188.make 0 91 = true :=
  Span.join run188_clear_05 run188_clear_6 rfl rfl
theorem run188_clear_07 : run188.r.part run188.make 0 104 = true :=
  Span.join run188_clear_06 run188_clear_7 rfl rfl
theorem run188_clear_08 : run188.r.part run188.make 0 117 = true :=
  Span.join run188_clear_07 run188_clear_8 rfl rfl
theorem run188_clear : run188.r.part run188.make 0 run188.r.count = true :=
  Span.join run188_clear_08 run188_clear_9 rfl rfl

end AsIf.Log1pDiv
