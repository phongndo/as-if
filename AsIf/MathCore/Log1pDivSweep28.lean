import AsIf.MathCore.Log1pDivRuns

/-! The sweeps of the function, part 28. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run209_clear_0 : run209.r.part run209.make 0 13 = true := by decide +kernel
theorem run209_clear_1 : run209.r.part run209.make 13 13 = true := by decide +kernel
theorem run209_clear_2 : run209.r.part run209.make 26 13 = true := by decide +kernel
theorem run209_clear_3 : run209.r.part run209.make 39 13 = true := by decide +kernel
theorem run209_clear_4 : run209.r.part run209.make 52 13 = true := by decide +kernel
theorem run209_clear_5 : run209.r.part run209.make 65 13 = true := by decide +kernel
theorem run209_clear_6 : run209.r.part run209.make 78 13 = true := by decide +kernel
theorem run209_clear_7 : run209.r.part run209.make 91 13 = true := by decide +kernel
theorem run209_clear_8 : run209.r.part run209.make 104 13 = true := by decide +kernel
theorem run209_clear_9 : run209.r.part run209.make 117 11 = true := by decide +kernel
theorem run209_clear_01 : run209.r.part run209.make 0 26 = true :=
  Span.join run209_clear_0 run209_clear_1 rfl rfl
theorem run209_clear_02 : run209.r.part run209.make 0 39 = true :=
  Span.join run209_clear_01 run209_clear_2 rfl rfl
theorem run209_clear_03 : run209.r.part run209.make 0 52 = true :=
  Span.join run209_clear_02 run209_clear_3 rfl rfl
theorem run209_clear_04 : run209.r.part run209.make 0 65 = true :=
  Span.join run209_clear_03 run209_clear_4 rfl rfl
theorem run209_clear_05 : run209.r.part run209.make 0 78 = true :=
  Span.join run209_clear_04 run209_clear_5 rfl rfl
theorem run209_clear_06 : run209.r.part run209.make 0 91 = true :=
  Span.join run209_clear_05 run209_clear_6 rfl rfl
theorem run209_clear_07 : run209.r.part run209.make 0 104 = true :=
  Span.join run209_clear_06 run209_clear_7 rfl rfl
theorem run209_clear_08 : run209.r.part run209.make 0 117 = true :=
  Span.join run209_clear_07 run209_clear_8 rfl rfl
theorem run209_clear : run209.r.part run209.make 0 run209.r.count = true :=
  Span.join run209_clear_08 run209_clear_9 rfl rfl
theorem run210_clear_0 : run210.r.part run210.make 0 13 = true := by decide +kernel
theorem run210_clear_1 : run210.r.part run210.make 13 13 = true := by decide +kernel
theorem run210_clear_2 : run210.r.part run210.make 26 13 = true := by decide +kernel
theorem run210_clear_3 : run210.r.part run210.make 39 13 = true := by decide +kernel
theorem run210_clear_4 : run210.r.part run210.make 52 13 = true := by decide +kernel
theorem run210_clear_5 : run210.r.part run210.make 65 13 = true := by decide +kernel
theorem run210_clear_6 : run210.r.part run210.make 78 13 = true := by decide +kernel
theorem run210_clear_7 : run210.r.part run210.make 91 13 = true := by decide +kernel
theorem run210_clear_8 : run210.r.part run210.make 104 13 = true := by decide +kernel
theorem run210_clear_9 : run210.r.part run210.make 117 11 = true := by decide +kernel
theorem run210_clear_01 : run210.r.part run210.make 0 26 = true :=
  Span.join run210_clear_0 run210_clear_1 rfl rfl
theorem run210_clear_02 : run210.r.part run210.make 0 39 = true :=
  Span.join run210_clear_01 run210_clear_2 rfl rfl
theorem run210_clear_03 : run210.r.part run210.make 0 52 = true :=
  Span.join run210_clear_02 run210_clear_3 rfl rfl
theorem run210_clear_04 : run210.r.part run210.make 0 65 = true :=
  Span.join run210_clear_03 run210_clear_4 rfl rfl
theorem run210_clear_05 : run210.r.part run210.make 0 78 = true :=
  Span.join run210_clear_04 run210_clear_5 rfl rfl
theorem run210_clear_06 : run210.r.part run210.make 0 91 = true :=
  Span.join run210_clear_05 run210_clear_6 rfl rfl
theorem run210_clear_07 : run210.r.part run210.make 0 104 = true :=
  Span.join run210_clear_06 run210_clear_7 rfl rfl
theorem run210_clear_08 : run210.r.part run210.make 0 117 = true :=
  Span.join run210_clear_07 run210_clear_8 rfl rfl
theorem run210_clear : run210.r.part run210.make 0 run210.r.count = true :=
  Span.join run210_clear_08 run210_clear_9 rfl rfl
theorem run211_clear_0 : run211.r.part run211.make 0 13 = true := by decide +kernel
theorem run211_clear_1 : run211.r.part run211.make 13 13 = true := by decide +kernel
theorem run211_clear_2 : run211.r.part run211.make 26 13 = true := by decide +kernel
theorem run211_clear_3 : run211.r.part run211.make 39 13 = true := by decide +kernel
theorem run211_clear_4 : run211.r.part run211.make 52 13 = true := by decide +kernel
theorem run211_clear_5 : run211.r.part run211.make 65 13 = true := by decide +kernel
theorem run211_clear_6 : run211.r.part run211.make 78 13 = true := by decide +kernel
theorem run211_clear_7 : run211.r.part run211.make 91 13 = true := by decide +kernel
theorem run211_clear_8 : run211.r.part run211.make 104 13 = true := by decide +kernel
theorem run211_clear_9 : run211.r.part run211.make 117 11 = true := by decide +kernel
theorem run211_clear_01 : run211.r.part run211.make 0 26 = true :=
  Span.join run211_clear_0 run211_clear_1 rfl rfl
theorem run211_clear_02 : run211.r.part run211.make 0 39 = true :=
  Span.join run211_clear_01 run211_clear_2 rfl rfl
theorem run211_clear_03 : run211.r.part run211.make 0 52 = true :=
  Span.join run211_clear_02 run211_clear_3 rfl rfl
theorem run211_clear_04 : run211.r.part run211.make 0 65 = true :=
  Span.join run211_clear_03 run211_clear_4 rfl rfl
theorem run211_clear_05 : run211.r.part run211.make 0 78 = true :=
  Span.join run211_clear_04 run211_clear_5 rfl rfl
theorem run211_clear_06 : run211.r.part run211.make 0 91 = true :=
  Span.join run211_clear_05 run211_clear_6 rfl rfl
theorem run211_clear_07 : run211.r.part run211.make 0 104 = true :=
  Span.join run211_clear_06 run211_clear_7 rfl rfl
theorem run211_clear_08 : run211.r.part run211.make 0 117 = true :=
  Span.join run211_clear_07 run211_clear_8 rfl rfl
theorem run211_clear : run211.r.part run211.make 0 run211.r.count = true :=
  Span.join run211_clear_08 run211_clear_9 rfl rfl
theorem run212_clear_0 : run212.r.part run212.make 0 13 = true := by decide +kernel
theorem run212_clear_1 : run212.r.part run212.make 13 13 = true := by decide +kernel
theorem run212_clear_2 : run212.r.part run212.make 26 13 = true := by decide +kernel
theorem run212_clear_3 : run212.r.part run212.make 39 13 = true := by decide +kernel
theorem run212_clear_4 : run212.r.part run212.make 52 13 = true := by decide +kernel
theorem run212_clear_5 : run212.r.part run212.make 65 13 = true := by decide +kernel
theorem run212_clear_6 : run212.r.part run212.make 78 13 = true := by decide +kernel
theorem run212_clear_7 : run212.r.part run212.make 91 13 = true := by decide +kernel
theorem run212_clear_8 : run212.r.part run212.make 104 13 = true := by decide +kernel
theorem run212_clear_9 : run212.r.part run212.make 117 11 = true := by decide +kernel
theorem run212_clear_01 : run212.r.part run212.make 0 26 = true :=
  Span.join run212_clear_0 run212_clear_1 rfl rfl
theorem run212_clear_02 : run212.r.part run212.make 0 39 = true :=
  Span.join run212_clear_01 run212_clear_2 rfl rfl
theorem run212_clear_03 : run212.r.part run212.make 0 52 = true :=
  Span.join run212_clear_02 run212_clear_3 rfl rfl
theorem run212_clear_04 : run212.r.part run212.make 0 65 = true :=
  Span.join run212_clear_03 run212_clear_4 rfl rfl
theorem run212_clear_05 : run212.r.part run212.make 0 78 = true :=
  Span.join run212_clear_04 run212_clear_5 rfl rfl
theorem run212_clear_06 : run212.r.part run212.make 0 91 = true :=
  Span.join run212_clear_05 run212_clear_6 rfl rfl
theorem run212_clear_07 : run212.r.part run212.make 0 104 = true :=
  Span.join run212_clear_06 run212_clear_7 rfl rfl
theorem run212_clear_08 : run212.r.part run212.make 0 117 = true :=
  Span.join run212_clear_07 run212_clear_8 rfl rfl
theorem run212_clear : run212.r.part run212.make 0 run212.r.count = true :=
  Span.join run212_clear_08 run212_clear_9 rfl rfl

end AsIf.Log1pDiv
