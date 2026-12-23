import AsIf.MathCore.Log1pDivRuns

/-! The sweeps of the function, part 21. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run181_clear_0 : run181.r.part run181.make 0 13 = true := by decide +kernel
theorem run181_clear_1 : run181.r.part run181.make 13 13 = true := by decide +kernel
theorem run181_clear_2 : run181.r.part run181.make 26 13 = true := by decide +kernel
theorem run181_clear_3 : run181.r.part run181.make 39 13 = true := by decide +kernel
theorem run181_clear_4 : run181.r.part run181.make 52 13 = true := by decide +kernel
theorem run181_clear_5 : run181.r.part run181.make 65 13 = true := by decide +kernel
theorem run181_clear_6 : run181.r.part run181.make 78 13 = true := by decide +kernel
theorem run181_clear_7 : run181.r.part run181.make 91 13 = true := by decide +kernel
theorem run181_clear_8 : run181.r.part run181.make 104 13 = true := by decide +kernel
theorem run181_clear_9 : run181.r.part run181.make 117 11 = true := by decide +kernel
theorem run181_clear_01 : run181.r.part run181.make 0 26 = true :=
  Span.join run181_clear_0 run181_clear_1 rfl rfl
theorem run181_clear_02 : run181.r.part run181.make 0 39 = true :=
  Span.join run181_clear_01 run181_clear_2 rfl rfl
theorem run181_clear_03 : run181.r.part run181.make 0 52 = true :=
  Span.join run181_clear_02 run181_clear_3 rfl rfl
theorem run181_clear_04 : run181.r.part run181.make 0 65 = true :=
  Span.join run181_clear_03 run181_clear_4 rfl rfl
theorem run181_clear_05 : run181.r.part run181.make 0 78 = true :=
  Span.join run181_clear_04 run181_clear_5 rfl rfl
theorem run181_clear_06 : run181.r.part run181.make 0 91 = true :=
  Span.join run181_clear_05 run181_clear_6 rfl rfl
theorem run181_clear_07 : run181.r.part run181.make 0 104 = true :=
  Span.join run181_clear_06 run181_clear_7 rfl rfl
theorem run181_clear_08 : run181.r.part run181.make 0 117 = true :=
  Span.join run181_clear_07 run181_clear_8 rfl rfl
theorem run181_clear : run181.r.part run181.make 0 run181.r.count = true :=
  Span.join run181_clear_08 run181_clear_9 rfl rfl
theorem run182_clear_0 : run182.r.part run182.make 0 13 = true := by decide +kernel
theorem run182_clear_1 : run182.r.part run182.make 13 13 = true := by decide +kernel
theorem run182_clear_2 : run182.r.part run182.make 26 13 = true := by decide +kernel
theorem run182_clear_3 : run182.r.part run182.make 39 13 = true := by decide +kernel
theorem run182_clear_4 : run182.r.part run182.make 52 13 = true := by decide +kernel
theorem run182_clear_5 : run182.r.part run182.make 65 13 = true := by decide +kernel
theorem run182_clear_6 : run182.r.part run182.make 78 13 = true := by decide +kernel
theorem run182_clear_7 : run182.r.part run182.make 91 13 = true := by decide +kernel
theorem run182_clear_8 : run182.r.part run182.make 104 13 = true := by decide +kernel
theorem run182_clear_9 : run182.r.part run182.make 117 11 = true := by decide +kernel
theorem run182_clear_01 : run182.r.part run182.make 0 26 = true :=
  Span.join run182_clear_0 run182_clear_1 rfl rfl
theorem run182_clear_02 : run182.r.part run182.make 0 39 = true :=
  Span.join run182_clear_01 run182_clear_2 rfl rfl
theorem run182_clear_03 : run182.r.part run182.make 0 52 = true :=
  Span.join run182_clear_02 run182_clear_3 rfl rfl
theorem run182_clear_04 : run182.r.part run182.make 0 65 = true :=
  Span.join run182_clear_03 run182_clear_4 rfl rfl
theorem run182_clear_05 : run182.r.part run182.make 0 78 = true :=
  Span.join run182_clear_04 run182_clear_5 rfl rfl
theorem run182_clear_06 : run182.r.part run182.make 0 91 = true :=
  Span.join run182_clear_05 run182_clear_6 rfl rfl
theorem run182_clear_07 : run182.r.part run182.make 0 104 = true :=
  Span.join run182_clear_06 run182_clear_7 rfl rfl
theorem run182_clear_08 : run182.r.part run182.make 0 117 = true :=
  Span.join run182_clear_07 run182_clear_8 rfl rfl
theorem run182_clear : run182.r.part run182.make 0 run182.r.count = true :=
  Span.join run182_clear_08 run182_clear_9 rfl rfl
theorem run183_clear_0 : run183.r.part run183.make 0 13 = true := by decide +kernel
theorem run183_clear_1 : run183.r.part run183.make 13 13 = true := by decide +kernel
theorem run183_clear_2 : run183.r.part run183.make 26 13 = true := by decide +kernel
theorem run183_clear_3 : run183.r.part run183.make 39 13 = true := by decide +kernel
theorem run183_clear_4 : run183.r.part run183.make 52 13 = true := by decide +kernel
theorem run183_clear_5 : run183.r.part run183.make 65 13 = true := by decide +kernel
theorem run183_clear_6 : run183.r.part run183.make 78 13 = true := by decide +kernel
theorem run183_clear_7 : run183.r.part run183.make 91 13 = true := by decide +kernel
theorem run183_clear_8 : run183.r.part run183.make 104 13 = true := by decide +kernel
theorem run183_clear_9 : run183.r.part run183.make 117 11 = true := by decide +kernel
theorem run183_clear_01 : run183.r.part run183.make 0 26 = true :=
  Span.join run183_clear_0 run183_clear_1 rfl rfl
theorem run183_clear_02 : run183.r.part run183.make 0 39 = true :=
  Span.join run183_clear_01 run183_clear_2 rfl rfl
theorem run183_clear_03 : run183.r.part run183.make 0 52 = true :=
  Span.join run183_clear_02 run183_clear_3 rfl rfl
theorem run183_clear_04 : run183.r.part run183.make 0 65 = true :=
  Span.join run183_clear_03 run183_clear_4 rfl rfl
theorem run183_clear_05 : run183.r.part run183.make 0 78 = true :=
  Span.join run183_clear_04 run183_clear_5 rfl rfl
theorem run183_clear_06 : run183.r.part run183.make 0 91 = true :=
  Span.join run183_clear_05 run183_clear_6 rfl rfl
theorem run183_clear_07 : run183.r.part run183.make 0 104 = true :=
  Span.join run183_clear_06 run183_clear_7 rfl rfl
theorem run183_clear_08 : run183.r.part run183.make 0 117 = true :=
  Span.join run183_clear_07 run183_clear_8 rfl rfl
theorem run183_clear : run183.r.part run183.make 0 run183.r.count = true :=
  Span.join run183_clear_08 run183_clear_9 rfl rfl
theorem run184_clear_0 : run184.r.part run184.make 0 13 = true := by decide +kernel
theorem run184_clear_1 : run184.r.part run184.make 13 13 = true := by decide +kernel
theorem run184_clear_2 : run184.r.part run184.make 26 13 = true := by decide +kernel
theorem run184_clear_3 : run184.r.part run184.make 39 13 = true := by decide +kernel
theorem run184_clear_4 : run184.r.part run184.make 52 13 = true := by decide +kernel
theorem run184_clear_5 : run184.r.part run184.make 65 13 = true := by decide +kernel
theorem run184_clear_6 : run184.r.part run184.make 78 13 = true := by decide +kernel
theorem run184_clear_7 : run184.r.part run184.make 91 13 = true := by decide +kernel
theorem run184_clear_8 : run184.r.part run184.make 104 13 = true := by decide +kernel
theorem run184_clear_9 : run184.r.part run184.make 117 11 = true := by decide +kernel
theorem run184_clear_01 : run184.r.part run184.make 0 26 = true :=
  Span.join run184_clear_0 run184_clear_1 rfl rfl
theorem run184_clear_02 : run184.r.part run184.make 0 39 = true :=
  Span.join run184_clear_01 run184_clear_2 rfl rfl
theorem run184_clear_03 : run184.r.part run184.make 0 52 = true :=
  Span.join run184_clear_02 run184_clear_3 rfl rfl
theorem run184_clear_04 : run184.r.part run184.make 0 65 = true :=
  Span.join run184_clear_03 run184_clear_4 rfl rfl
theorem run184_clear_05 : run184.r.part run184.make 0 78 = true :=
  Span.join run184_clear_04 run184_clear_5 rfl rfl
theorem run184_clear_06 : run184.r.part run184.make 0 91 = true :=
  Span.join run184_clear_05 run184_clear_6 rfl rfl
theorem run184_clear_07 : run184.r.part run184.make 0 104 = true :=
  Span.join run184_clear_06 run184_clear_7 rfl rfl
theorem run184_clear_08 : run184.r.part run184.make 0 117 = true :=
  Span.join run184_clear_07 run184_clear_8 rfl rfl
theorem run184_clear : run184.r.part run184.make 0 run184.r.count = true :=
  Span.join run184_clear_08 run184_clear_9 rfl rfl

end AsIf.Log1pDiv
