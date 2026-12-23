import AsIf.MathCore.Log1pDivRuns

/-! The sweeps of the function, part 25. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run197_clear_0 : run197.r.part run197.make 0 13 = true := by decide +kernel
theorem run197_clear_1 : run197.r.part run197.make 13 13 = true := by decide +kernel
theorem run197_clear_2 : run197.r.part run197.make 26 13 = true := by decide +kernel
theorem run197_clear_3 : run197.r.part run197.make 39 13 = true := by decide +kernel
theorem run197_clear_4 : run197.r.part run197.make 52 13 = true := by decide +kernel
theorem run197_clear_5 : run197.r.part run197.make 65 13 = true := by decide +kernel
theorem run197_clear_6 : run197.r.part run197.make 78 13 = true := by decide +kernel
theorem run197_clear_7 : run197.r.part run197.make 91 13 = true := by decide +kernel
theorem run197_clear_8 : run197.r.part run197.make 104 13 = true := by decide +kernel
theorem run197_clear_9 : run197.r.part run197.make 117 11 = true := by decide +kernel
theorem run197_clear_01 : run197.r.part run197.make 0 26 = true :=
  Span.join run197_clear_0 run197_clear_1 rfl rfl
theorem run197_clear_02 : run197.r.part run197.make 0 39 = true :=
  Span.join run197_clear_01 run197_clear_2 rfl rfl
theorem run197_clear_03 : run197.r.part run197.make 0 52 = true :=
  Span.join run197_clear_02 run197_clear_3 rfl rfl
theorem run197_clear_04 : run197.r.part run197.make 0 65 = true :=
  Span.join run197_clear_03 run197_clear_4 rfl rfl
theorem run197_clear_05 : run197.r.part run197.make 0 78 = true :=
  Span.join run197_clear_04 run197_clear_5 rfl rfl
theorem run197_clear_06 : run197.r.part run197.make 0 91 = true :=
  Span.join run197_clear_05 run197_clear_6 rfl rfl
theorem run197_clear_07 : run197.r.part run197.make 0 104 = true :=
  Span.join run197_clear_06 run197_clear_7 rfl rfl
theorem run197_clear_08 : run197.r.part run197.make 0 117 = true :=
  Span.join run197_clear_07 run197_clear_8 rfl rfl
theorem run197_clear : run197.r.part run197.make 0 run197.r.count = true :=
  Span.join run197_clear_08 run197_clear_9 rfl rfl
theorem run198_clear_0 : run198.r.part run198.make 0 13 = true := by decide +kernel
theorem run198_clear_1 : run198.r.part run198.make 13 13 = true := by decide +kernel
theorem run198_clear_2 : run198.r.part run198.make 26 13 = true := by decide +kernel
theorem run198_clear_3 : run198.r.part run198.make 39 13 = true := by decide +kernel
theorem run198_clear_4 : run198.r.part run198.make 52 13 = true := by decide +kernel
theorem run198_clear_5 : run198.r.part run198.make 65 13 = true := by decide +kernel
theorem run198_clear_6 : run198.r.part run198.make 78 13 = true := by decide +kernel
theorem run198_clear_7 : run198.r.part run198.make 91 13 = true := by decide +kernel
theorem run198_clear_8 : run198.r.part run198.make 104 13 = true := by decide +kernel
theorem run198_clear_9 : run198.r.part run198.make 117 11 = true := by decide +kernel
theorem run198_clear_01 : run198.r.part run198.make 0 26 = true :=
  Span.join run198_clear_0 run198_clear_1 rfl rfl
theorem run198_clear_02 : run198.r.part run198.make 0 39 = true :=
  Span.join run198_clear_01 run198_clear_2 rfl rfl
theorem run198_clear_03 : run198.r.part run198.make 0 52 = true :=
  Span.join run198_clear_02 run198_clear_3 rfl rfl
theorem run198_clear_04 : run198.r.part run198.make 0 65 = true :=
  Span.join run198_clear_03 run198_clear_4 rfl rfl
theorem run198_clear_05 : run198.r.part run198.make 0 78 = true :=
  Span.join run198_clear_04 run198_clear_5 rfl rfl
theorem run198_clear_06 : run198.r.part run198.make 0 91 = true :=
  Span.join run198_clear_05 run198_clear_6 rfl rfl
theorem run198_clear_07 : run198.r.part run198.make 0 104 = true :=
  Span.join run198_clear_06 run198_clear_7 rfl rfl
theorem run198_clear_08 : run198.r.part run198.make 0 117 = true :=
  Span.join run198_clear_07 run198_clear_8 rfl rfl
theorem run198_clear : run198.r.part run198.make 0 run198.r.count = true :=
  Span.join run198_clear_08 run198_clear_9 rfl rfl
theorem run199_clear_0 : run199.r.part run199.make 0 13 = true := by decide +kernel
theorem run199_clear_1 : run199.r.part run199.make 13 13 = true := by decide +kernel
theorem run199_clear_2 : run199.r.part run199.make 26 13 = true := by decide +kernel
theorem run199_clear_3 : run199.r.part run199.make 39 13 = true := by decide +kernel
theorem run199_clear_4 : run199.r.part run199.make 52 13 = true := by decide +kernel
theorem run199_clear_5 : run199.r.part run199.make 65 13 = true := by decide +kernel
theorem run199_clear_6 : run199.r.part run199.make 78 13 = true := by decide +kernel
theorem run199_clear_7 : run199.r.part run199.make 91 13 = true := by decide +kernel
theorem run199_clear_8 : run199.r.part run199.make 104 13 = true := by decide +kernel
theorem run199_clear_9 : run199.r.part run199.make 117 11 = true := by decide +kernel
theorem run199_clear_01 : run199.r.part run199.make 0 26 = true :=
  Span.join run199_clear_0 run199_clear_1 rfl rfl
theorem run199_clear_02 : run199.r.part run199.make 0 39 = true :=
  Span.join run199_clear_01 run199_clear_2 rfl rfl
theorem run199_clear_03 : run199.r.part run199.make 0 52 = true :=
  Span.join run199_clear_02 run199_clear_3 rfl rfl
theorem run199_clear_04 : run199.r.part run199.make 0 65 = true :=
  Span.join run199_clear_03 run199_clear_4 rfl rfl
theorem run199_clear_05 : run199.r.part run199.make 0 78 = true :=
  Span.join run199_clear_04 run199_clear_5 rfl rfl
theorem run199_clear_06 : run199.r.part run199.make 0 91 = true :=
  Span.join run199_clear_05 run199_clear_6 rfl rfl
theorem run199_clear_07 : run199.r.part run199.make 0 104 = true :=
  Span.join run199_clear_06 run199_clear_7 rfl rfl
theorem run199_clear_08 : run199.r.part run199.make 0 117 = true :=
  Span.join run199_clear_07 run199_clear_8 rfl rfl
theorem run199_clear : run199.r.part run199.make 0 run199.r.count = true :=
  Span.join run199_clear_08 run199_clear_9 rfl rfl
theorem run200_clear_0 : run200.r.part run200.make 0 13 = true := by decide +kernel
theorem run200_clear_1 : run200.r.part run200.make 13 13 = true := by decide +kernel
theorem run200_clear_2 : run200.r.part run200.make 26 13 = true := by decide +kernel
theorem run200_clear_3 : run200.r.part run200.make 39 13 = true := by decide +kernel
theorem run200_clear_4 : run200.r.part run200.make 52 13 = true := by decide +kernel
theorem run200_clear_5 : run200.r.part run200.make 65 13 = true := by decide +kernel
theorem run200_clear_6 : run200.r.part run200.make 78 13 = true := by decide +kernel
theorem run200_clear_7 : run200.r.part run200.make 91 13 = true := by decide +kernel
theorem run200_clear_8 : run200.r.part run200.make 104 13 = true := by decide +kernel
theorem run200_clear_9 : run200.r.part run200.make 117 11 = true := by decide +kernel
theorem run200_clear_01 : run200.r.part run200.make 0 26 = true :=
  Span.join run200_clear_0 run200_clear_1 rfl rfl
theorem run200_clear_02 : run200.r.part run200.make 0 39 = true :=
  Span.join run200_clear_01 run200_clear_2 rfl rfl
theorem run200_clear_03 : run200.r.part run200.make 0 52 = true :=
  Span.join run200_clear_02 run200_clear_3 rfl rfl
theorem run200_clear_04 : run200.r.part run200.make 0 65 = true :=
  Span.join run200_clear_03 run200_clear_4 rfl rfl
theorem run200_clear_05 : run200.r.part run200.make 0 78 = true :=
  Span.join run200_clear_04 run200_clear_5 rfl rfl
theorem run200_clear_06 : run200.r.part run200.make 0 91 = true :=
  Span.join run200_clear_05 run200_clear_6 rfl rfl
theorem run200_clear_07 : run200.r.part run200.make 0 104 = true :=
  Span.join run200_clear_06 run200_clear_7 rfl rfl
theorem run200_clear_08 : run200.r.part run200.make 0 117 = true :=
  Span.join run200_clear_07 run200_clear_8 rfl rfl
theorem run200_clear : run200.r.part run200.make 0 run200.r.count = true :=
  Span.join run200_clear_08 run200_clear_9 rfl rfl

end AsIf.Log1pDiv
