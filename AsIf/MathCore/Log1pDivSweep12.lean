import AsIf.MathCore.Log1pDivRuns

/-! The sweeps of the function, part 12. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run129_clear_0 : run129.r.part run129.make 0 13 = true := by decide +kernel
theorem run129_clear_1 : run129.r.part run129.make 13 13 = true := by decide +kernel
theorem run129_clear_2 : run129.r.part run129.make 26 13 = true := by decide +kernel
theorem run129_clear_3 : run129.r.part run129.make 39 13 = true := by decide +kernel
theorem run129_clear_4 : run129.r.part run129.make 52 13 = true := by decide +kernel
theorem run129_clear_5 : run129.r.part run129.make 65 13 = true := by decide +kernel
theorem run129_clear_6 : run129.r.part run129.make 78 13 = true := by decide +kernel
theorem run129_clear_7 : run129.r.part run129.make 91 13 = true := by decide +kernel
theorem run129_clear_8 : run129.r.part run129.make 104 13 = true := by decide +kernel
theorem run129_clear_9 : run129.r.part run129.make 117 11 = true := by decide +kernel
theorem run129_clear_01 : run129.r.part run129.make 0 26 = true :=
  Span.join run129_clear_0 run129_clear_1 rfl rfl
theorem run129_clear_02 : run129.r.part run129.make 0 39 = true :=
  Span.join run129_clear_01 run129_clear_2 rfl rfl
theorem run129_clear_03 : run129.r.part run129.make 0 52 = true :=
  Span.join run129_clear_02 run129_clear_3 rfl rfl
theorem run129_clear_04 : run129.r.part run129.make 0 65 = true :=
  Span.join run129_clear_03 run129_clear_4 rfl rfl
theorem run129_clear_05 : run129.r.part run129.make 0 78 = true :=
  Span.join run129_clear_04 run129_clear_5 rfl rfl
theorem run129_clear_06 : run129.r.part run129.make 0 91 = true :=
  Span.join run129_clear_05 run129_clear_6 rfl rfl
theorem run129_clear_07 : run129.r.part run129.make 0 104 = true :=
  Span.join run129_clear_06 run129_clear_7 rfl rfl
theorem run129_clear_08 : run129.r.part run129.make 0 117 = true :=
  Span.join run129_clear_07 run129_clear_8 rfl rfl
theorem run129_clear : run129.r.part run129.make 0 run129.r.count = true :=
  Span.join run129_clear_08 run129_clear_9 rfl rfl
theorem run130_clear_0 : run130.r.part run130.make 0 13 = true := by decide +kernel
theorem run130_clear_1 : run130.r.part run130.make 13 13 = true := by decide +kernel
theorem run130_clear_2 : run130.r.part run130.make 26 13 = true := by decide +kernel
theorem run130_clear_3 : run130.r.part run130.make 39 13 = true := by decide +kernel
theorem run130_clear_4 : run130.r.part run130.make 52 13 = true := by decide +kernel
theorem run130_clear_5 : run130.r.part run130.make 65 13 = true := by decide +kernel
theorem run130_clear_6 : run130.r.part run130.make 78 13 = true := by decide +kernel
theorem run130_clear_7 : run130.r.part run130.make 91 13 = true := by decide +kernel
theorem run130_clear_8 : run130.r.part run130.make 104 13 = true := by decide +kernel
theorem run130_clear_9 : run130.r.part run130.make 117 11 = true := by decide +kernel
theorem run130_clear_01 : run130.r.part run130.make 0 26 = true :=
  Span.join run130_clear_0 run130_clear_1 rfl rfl
theorem run130_clear_02 : run130.r.part run130.make 0 39 = true :=
  Span.join run130_clear_01 run130_clear_2 rfl rfl
theorem run130_clear_03 : run130.r.part run130.make 0 52 = true :=
  Span.join run130_clear_02 run130_clear_3 rfl rfl
theorem run130_clear_04 : run130.r.part run130.make 0 65 = true :=
  Span.join run130_clear_03 run130_clear_4 rfl rfl
theorem run130_clear_05 : run130.r.part run130.make 0 78 = true :=
  Span.join run130_clear_04 run130_clear_5 rfl rfl
theorem run130_clear_06 : run130.r.part run130.make 0 91 = true :=
  Span.join run130_clear_05 run130_clear_6 rfl rfl
theorem run130_clear_07 : run130.r.part run130.make 0 104 = true :=
  Span.join run130_clear_06 run130_clear_7 rfl rfl
theorem run130_clear_08 : run130.r.part run130.make 0 117 = true :=
  Span.join run130_clear_07 run130_clear_8 rfl rfl
theorem run130_clear : run130.r.part run130.make 0 run130.r.count = true :=
  Span.join run130_clear_08 run130_clear_9 rfl rfl
theorem run131_clear_0 : run131.r.part run131.make 0 13 = true := by decide +kernel
theorem run131_clear_1 : run131.r.part run131.make 13 13 = true := by decide +kernel
theorem run131_clear_2 : run131.r.part run131.make 26 13 = true := by decide +kernel
theorem run131_clear_3 : run131.r.part run131.make 39 13 = true := by decide +kernel
theorem run131_clear_4 : run131.r.part run131.make 52 13 = true := by decide +kernel
theorem run131_clear_5 : run131.r.part run131.make 65 13 = true := by decide +kernel
theorem run131_clear_6 : run131.r.part run131.make 78 13 = true := by decide +kernel
theorem run131_clear_7 : run131.r.part run131.make 91 13 = true := by decide +kernel
theorem run131_clear_8 : run131.r.part run131.make 104 13 = true := by decide +kernel
theorem run131_clear_9 : run131.r.part run131.make 117 11 = true := by decide +kernel
theorem run131_clear_01 : run131.r.part run131.make 0 26 = true :=
  Span.join run131_clear_0 run131_clear_1 rfl rfl
theorem run131_clear_02 : run131.r.part run131.make 0 39 = true :=
  Span.join run131_clear_01 run131_clear_2 rfl rfl
theorem run131_clear_03 : run131.r.part run131.make 0 52 = true :=
  Span.join run131_clear_02 run131_clear_3 rfl rfl
theorem run131_clear_04 : run131.r.part run131.make 0 65 = true :=
  Span.join run131_clear_03 run131_clear_4 rfl rfl
theorem run131_clear_05 : run131.r.part run131.make 0 78 = true :=
  Span.join run131_clear_04 run131_clear_5 rfl rfl
theorem run131_clear_06 : run131.r.part run131.make 0 91 = true :=
  Span.join run131_clear_05 run131_clear_6 rfl rfl
theorem run131_clear_07 : run131.r.part run131.make 0 104 = true :=
  Span.join run131_clear_06 run131_clear_7 rfl rfl
theorem run131_clear_08 : run131.r.part run131.make 0 117 = true :=
  Span.join run131_clear_07 run131_clear_8 rfl rfl
theorem run131_clear : run131.r.part run131.make 0 run131.r.count = true :=
  Span.join run131_clear_08 run131_clear_9 rfl rfl
theorem run132_clear_0 : run132.r.part run132.make 0 13 = true := by decide +kernel
theorem run132_clear_1 : run132.r.part run132.make 13 13 = true := by decide +kernel
theorem run132_clear_2 : run132.r.part run132.make 26 13 = true := by decide +kernel
theorem run132_clear_3 : run132.r.part run132.make 39 13 = true := by decide +kernel
theorem run132_clear_4 : run132.r.part run132.make 52 13 = true := by decide +kernel
theorem run132_clear_5 : run132.r.part run132.make 65 13 = true := by decide +kernel
theorem run132_clear_6 : run132.r.part run132.make 78 13 = true := by decide +kernel
theorem run132_clear_7 : run132.r.part run132.make 91 13 = true := by decide +kernel
theorem run132_clear_8 : run132.r.part run132.make 104 13 = true := by decide +kernel
theorem run132_clear_9 : run132.r.part run132.make 117 11 = true := by decide +kernel
theorem run132_clear_01 : run132.r.part run132.make 0 26 = true :=
  Span.join run132_clear_0 run132_clear_1 rfl rfl
theorem run132_clear_02 : run132.r.part run132.make 0 39 = true :=
  Span.join run132_clear_01 run132_clear_2 rfl rfl
theorem run132_clear_03 : run132.r.part run132.make 0 52 = true :=
  Span.join run132_clear_02 run132_clear_3 rfl rfl
theorem run132_clear_04 : run132.r.part run132.make 0 65 = true :=
  Span.join run132_clear_03 run132_clear_4 rfl rfl
theorem run132_clear_05 : run132.r.part run132.make 0 78 = true :=
  Span.join run132_clear_04 run132_clear_5 rfl rfl
theorem run132_clear_06 : run132.r.part run132.make 0 91 = true :=
  Span.join run132_clear_05 run132_clear_6 rfl rfl
theorem run132_clear_07 : run132.r.part run132.make 0 104 = true :=
  Span.join run132_clear_06 run132_clear_7 rfl rfl
theorem run132_clear_08 : run132.r.part run132.make 0 117 = true :=
  Span.join run132_clear_07 run132_clear_8 rfl rfl
theorem run132_clear : run132.r.part run132.make 0 run132.r.count = true :=
  Span.join run132_clear_08 run132_clear_9 rfl rfl

end AsIf.Log1pDiv
