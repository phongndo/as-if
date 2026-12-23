import AsIf.MathCore.Log1pDivRuns

/-! The sweeps of the function, part 13. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run133_clear_0 : run133.r.part run133.make 0 13 = true := by decide +kernel
theorem run133_clear_1 : run133.r.part run133.make 13 13 = true := by decide +kernel
theorem run133_clear_2 : run133.r.part run133.make 26 13 = true := by decide +kernel
theorem run133_clear_3 : run133.r.part run133.make 39 13 = true := by decide +kernel
theorem run133_clear_4 : run133.r.part run133.make 52 13 = true := by decide +kernel
theorem run133_clear_5 : run133.r.part run133.make 65 13 = true := by decide +kernel
theorem run133_clear_6 : run133.r.part run133.make 78 13 = true := by decide +kernel
theorem run133_clear_7 : run133.r.part run133.make 91 13 = true := by decide +kernel
theorem run133_clear_8 : run133.r.part run133.make 104 13 = true := by decide +kernel
theorem run133_clear_9 : run133.r.part run133.make 117 11 = true := by decide +kernel
theorem run133_clear_01 : run133.r.part run133.make 0 26 = true :=
  Span.join run133_clear_0 run133_clear_1 rfl rfl
theorem run133_clear_02 : run133.r.part run133.make 0 39 = true :=
  Span.join run133_clear_01 run133_clear_2 rfl rfl
theorem run133_clear_03 : run133.r.part run133.make 0 52 = true :=
  Span.join run133_clear_02 run133_clear_3 rfl rfl
theorem run133_clear_04 : run133.r.part run133.make 0 65 = true :=
  Span.join run133_clear_03 run133_clear_4 rfl rfl
theorem run133_clear_05 : run133.r.part run133.make 0 78 = true :=
  Span.join run133_clear_04 run133_clear_5 rfl rfl
theorem run133_clear_06 : run133.r.part run133.make 0 91 = true :=
  Span.join run133_clear_05 run133_clear_6 rfl rfl
theorem run133_clear_07 : run133.r.part run133.make 0 104 = true :=
  Span.join run133_clear_06 run133_clear_7 rfl rfl
theorem run133_clear_08 : run133.r.part run133.make 0 117 = true :=
  Span.join run133_clear_07 run133_clear_8 rfl rfl
theorem run133_clear : run133.r.part run133.make 0 run133.r.count = true :=
  Span.join run133_clear_08 run133_clear_9 rfl rfl
theorem run134_clear_0 : run134.r.part run134.make 0 13 = true := by decide +kernel
theorem run134_clear_1 : run134.r.part run134.make 13 13 = true := by decide +kernel
theorem run134_clear_2 : run134.r.part run134.make 26 13 = true := by decide +kernel
theorem run134_clear_3 : run134.r.part run134.make 39 13 = true := by decide +kernel
theorem run134_clear_4 : run134.r.part run134.make 52 13 = true := by decide +kernel
theorem run134_clear_5 : run134.r.part run134.make 65 13 = true := by decide +kernel
theorem run134_clear_6 : run134.r.part run134.make 78 13 = true := by decide +kernel
theorem run134_clear_7 : run134.r.part run134.make 91 13 = true := by decide +kernel
theorem run134_clear_8 : run134.r.part run134.make 104 13 = true := by decide +kernel
theorem run134_clear_9 : run134.r.part run134.make 117 11 = true := by decide +kernel
theorem run134_clear_01 : run134.r.part run134.make 0 26 = true :=
  Span.join run134_clear_0 run134_clear_1 rfl rfl
theorem run134_clear_02 : run134.r.part run134.make 0 39 = true :=
  Span.join run134_clear_01 run134_clear_2 rfl rfl
theorem run134_clear_03 : run134.r.part run134.make 0 52 = true :=
  Span.join run134_clear_02 run134_clear_3 rfl rfl
theorem run134_clear_04 : run134.r.part run134.make 0 65 = true :=
  Span.join run134_clear_03 run134_clear_4 rfl rfl
theorem run134_clear_05 : run134.r.part run134.make 0 78 = true :=
  Span.join run134_clear_04 run134_clear_5 rfl rfl
theorem run134_clear_06 : run134.r.part run134.make 0 91 = true :=
  Span.join run134_clear_05 run134_clear_6 rfl rfl
theorem run134_clear_07 : run134.r.part run134.make 0 104 = true :=
  Span.join run134_clear_06 run134_clear_7 rfl rfl
theorem run134_clear_08 : run134.r.part run134.make 0 117 = true :=
  Span.join run134_clear_07 run134_clear_8 rfl rfl
theorem run134_clear : run134.r.part run134.make 0 run134.r.count = true :=
  Span.join run134_clear_08 run134_clear_9 rfl rfl
theorem run135_clear_0 : run135.r.part run135.make 0 13 = true := by decide +kernel
theorem run135_clear_1 : run135.r.part run135.make 13 13 = true := by decide +kernel
theorem run135_clear_2 : run135.r.part run135.make 26 13 = true := by decide +kernel
theorem run135_clear_3 : run135.r.part run135.make 39 13 = true := by decide +kernel
theorem run135_clear_4 : run135.r.part run135.make 52 13 = true := by decide +kernel
theorem run135_clear_5 : run135.r.part run135.make 65 13 = true := by decide +kernel
theorem run135_clear_6 : run135.r.part run135.make 78 13 = true := by decide +kernel
theorem run135_clear_7 : run135.r.part run135.make 91 13 = true := by decide +kernel
theorem run135_clear_8 : run135.r.part run135.make 104 13 = true := by decide +kernel
theorem run135_clear_9 : run135.r.part run135.make 117 11 = true := by decide +kernel
theorem run135_clear_01 : run135.r.part run135.make 0 26 = true :=
  Span.join run135_clear_0 run135_clear_1 rfl rfl
theorem run135_clear_02 : run135.r.part run135.make 0 39 = true :=
  Span.join run135_clear_01 run135_clear_2 rfl rfl
theorem run135_clear_03 : run135.r.part run135.make 0 52 = true :=
  Span.join run135_clear_02 run135_clear_3 rfl rfl
theorem run135_clear_04 : run135.r.part run135.make 0 65 = true :=
  Span.join run135_clear_03 run135_clear_4 rfl rfl
theorem run135_clear_05 : run135.r.part run135.make 0 78 = true :=
  Span.join run135_clear_04 run135_clear_5 rfl rfl
theorem run135_clear_06 : run135.r.part run135.make 0 91 = true :=
  Span.join run135_clear_05 run135_clear_6 rfl rfl
theorem run135_clear_07 : run135.r.part run135.make 0 104 = true :=
  Span.join run135_clear_06 run135_clear_7 rfl rfl
theorem run135_clear_08 : run135.r.part run135.make 0 117 = true :=
  Span.join run135_clear_07 run135_clear_8 rfl rfl
theorem run135_clear : run135.r.part run135.make 0 run135.r.count = true :=
  Span.join run135_clear_08 run135_clear_9 rfl rfl
theorem run136_clear_0 : run136.r.part run136.make 0 13 = true := by decide +kernel
theorem run136_clear_1 : run136.r.part run136.make 13 13 = true := by decide +kernel
theorem run136_clear_2 : run136.r.part run136.make 26 13 = true := by decide +kernel
theorem run136_clear_3 : run136.r.part run136.make 39 13 = true := by decide +kernel
theorem run136_clear_4 : run136.r.part run136.make 52 13 = true := by decide +kernel
theorem run136_clear_5 : run136.r.part run136.make 65 13 = true := by decide +kernel
theorem run136_clear_6 : run136.r.part run136.make 78 13 = true := by decide +kernel
theorem run136_clear_7 : run136.r.part run136.make 91 13 = true := by decide +kernel
theorem run136_clear_8 : run136.r.part run136.make 104 13 = true := by decide +kernel
theorem run136_clear_9 : run136.r.part run136.make 117 11 = true := by decide +kernel
theorem run136_clear_01 : run136.r.part run136.make 0 26 = true :=
  Span.join run136_clear_0 run136_clear_1 rfl rfl
theorem run136_clear_02 : run136.r.part run136.make 0 39 = true :=
  Span.join run136_clear_01 run136_clear_2 rfl rfl
theorem run136_clear_03 : run136.r.part run136.make 0 52 = true :=
  Span.join run136_clear_02 run136_clear_3 rfl rfl
theorem run136_clear_04 : run136.r.part run136.make 0 65 = true :=
  Span.join run136_clear_03 run136_clear_4 rfl rfl
theorem run136_clear_05 : run136.r.part run136.make 0 78 = true :=
  Span.join run136_clear_04 run136_clear_5 rfl rfl
theorem run136_clear_06 : run136.r.part run136.make 0 91 = true :=
  Span.join run136_clear_05 run136_clear_6 rfl rfl
theorem run136_clear_07 : run136.r.part run136.make 0 104 = true :=
  Span.join run136_clear_06 run136_clear_7 rfl rfl
theorem run136_clear_08 : run136.r.part run136.make 0 117 = true :=
  Span.join run136_clear_07 run136_clear_8 rfl rfl
theorem run136_clear : run136.r.part run136.make 0 run136.r.count = true :=
  Span.join run136_clear_08 run136_clear_9 rfl rfl

end AsIf.Log1pDiv
