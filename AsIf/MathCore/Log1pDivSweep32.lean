import AsIf.MathCore.Log1pDivRuns

/-! The sweeps of the function, part 32. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run235_clear_0 : run235.r.part run235.make 0 14 = true := by decide +kernel
theorem run235_clear_1 : run235.r.part run235.make 14 14 = true := by decide +kernel
theorem run235_clear_2 : run235.r.part run235.make 28 14 = true := by decide +kernel
theorem run235_clear_3 : run235.r.part run235.make 42 14 = true := by decide +kernel
theorem run235_clear_4 : run235.r.part run235.make 56 14 = true := by decide +kernel
theorem run235_clear_5 : run235.r.part run235.make 70 14 = true := by decide +kernel
theorem run235_clear_6 : run235.r.part run235.make 84 12 = true := by decide +kernel
theorem run235_clear_01 : run235.r.part run235.make 0 28 = true :=
  Span.join run235_clear_0 run235_clear_1 rfl rfl
theorem run235_clear_02 : run235.r.part run235.make 0 42 = true :=
  Span.join run235_clear_01 run235_clear_2 rfl rfl
theorem run235_clear_03 : run235.r.part run235.make 0 56 = true :=
  Span.join run235_clear_02 run235_clear_3 rfl rfl
theorem run235_clear_04 : run235.r.part run235.make 0 70 = true :=
  Span.join run235_clear_03 run235_clear_4 rfl rfl
theorem run235_clear_05 : run235.r.part run235.make 0 84 = true :=
  Span.join run235_clear_04 run235_clear_5 rfl rfl
theorem run235_clear : run235.r.part run235.make 0 run235.r.count = true :=
  Span.join run235_clear_05 run235_clear_6 rfl rfl
theorem run236_clear_0 : run236.r.part run236.make 0 13 = true := by decide +kernel
theorem run236_clear_1 : run236.r.part run236.make 13 13 = true := by decide +kernel
theorem run236_clear_2 : run236.r.part run236.make 26 13 = true := by decide +kernel
theorem run236_clear_3 : run236.r.part run236.make 39 13 = true := by decide +kernel
theorem run236_clear_4 : run236.r.part run236.make 52 13 = true := by decide +kernel
theorem run236_clear_5 : run236.r.part run236.make 65 13 = true := by decide +kernel
theorem run236_clear_6 : run236.r.part run236.make 78 13 = true := by decide +kernel
theorem run236_clear_7 : run236.r.part run236.make 91 13 = true := by decide +kernel
theorem run236_clear_8 : run236.r.part run236.make 104 13 = true := by decide +kernel
theorem run236_clear_9 : run236.r.part run236.make 117 11 = true := by decide +kernel
theorem run236_clear_01 : run236.r.part run236.make 0 26 = true :=
  Span.join run236_clear_0 run236_clear_1 rfl rfl
theorem run236_clear_02 : run236.r.part run236.make 0 39 = true :=
  Span.join run236_clear_01 run236_clear_2 rfl rfl
theorem run236_clear_03 : run236.r.part run236.make 0 52 = true :=
  Span.join run236_clear_02 run236_clear_3 rfl rfl
theorem run236_clear_04 : run236.r.part run236.make 0 65 = true :=
  Span.join run236_clear_03 run236_clear_4 rfl rfl
theorem run236_clear_05 : run236.r.part run236.make 0 78 = true :=
  Span.join run236_clear_04 run236_clear_5 rfl rfl
theorem run236_clear_06 : run236.r.part run236.make 0 91 = true :=
  Span.join run236_clear_05 run236_clear_6 rfl rfl
theorem run236_clear_07 : run236.r.part run236.make 0 104 = true :=
  Span.join run236_clear_06 run236_clear_7 rfl rfl
theorem run236_clear_08 : run236.r.part run236.make 0 117 = true :=
  Span.join run236_clear_07 run236_clear_8 rfl rfl
theorem run236_clear : run236.r.part run236.make 0 run236.r.count = true :=
  Span.join run236_clear_08 run236_clear_9 rfl rfl
theorem run237_clear_0 : run237.r.part run237.make 0 13 = true := by decide +kernel
theorem run237_clear_1 : run237.r.part run237.make 13 13 = true := by decide +kernel
theorem run237_clear_2 : run237.r.part run237.make 26 13 = true := by decide +kernel
theorem run237_clear_3 : run237.r.part run237.make 39 13 = true := by decide +kernel
theorem run237_clear_4 : run237.r.part run237.make 52 13 = true := by decide +kernel
theorem run237_clear_5 : run237.r.part run237.make 65 13 = true := by decide +kernel
theorem run237_clear_6 : run237.r.part run237.make 78 13 = true := by decide +kernel
theorem run237_clear_7 : run237.r.part run237.make 91 13 = true := by decide +kernel
theorem run237_clear_8 : run237.r.part run237.make 104 13 = true := by decide +kernel
theorem run237_clear_9 : run237.r.part run237.make 117 11 = true := by decide +kernel
theorem run237_clear_01 : run237.r.part run237.make 0 26 = true :=
  Span.join run237_clear_0 run237_clear_1 rfl rfl
theorem run237_clear_02 : run237.r.part run237.make 0 39 = true :=
  Span.join run237_clear_01 run237_clear_2 rfl rfl
theorem run237_clear_03 : run237.r.part run237.make 0 52 = true :=
  Span.join run237_clear_02 run237_clear_3 rfl rfl
theorem run237_clear_04 : run237.r.part run237.make 0 65 = true :=
  Span.join run237_clear_03 run237_clear_4 rfl rfl
theorem run237_clear_05 : run237.r.part run237.make 0 78 = true :=
  Span.join run237_clear_04 run237_clear_5 rfl rfl
theorem run237_clear_06 : run237.r.part run237.make 0 91 = true :=
  Span.join run237_clear_05 run237_clear_6 rfl rfl
theorem run237_clear_07 : run237.r.part run237.make 0 104 = true :=
  Span.join run237_clear_06 run237_clear_7 rfl rfl
theorem run237_clear_08 : run237.r.part run237.make 0 117 = true :=
  Span.join run237_clear_07 run237_clear_8 rfl rfl
theorem run237_clear : run237.r.part run237.make 0 run237.r.count = true :=
  Span.join run237_clear_08 run237_clear_9 rfl rfl
theorem run238_clear_0 : run238.r.part run238.make 0 12 = true := by decide +kernel
theorem run238_clear_1 : run238.r.part run238.make 12 12 = true := by decide +kernel
theorem run238_clear_2 : run238.r.part run238.make 24 12 = true := by decide +kernel
theorem run238_clear_01 : run238.r.part run238.make 0 24 = true :=
  Span.join run238_clear_0 run238_clear_1 rfl rfl
theorem run238_clear : run238.r.part run238.make 0 run238.r.count = true :=
  Span.join run238_clear_01 run238_clear_2 rfl rfl
theorem run239_clear : run239.r.part run239.make 0 run239.r.count = true := by decide +kernel
theorem run240_clear : run240.r.part run240.make 0 run240.r.count = true := by decide +kernel
theorem run241_clear_0 : run241.r.part run241.make 0 13 = true := by decide +kernel
theorem run241_clear_1 : run241.r.part run241.make 13 13 = true := by decide +kernel
theorem run241_clear_2 : run241.r.part run241.make 26 13 = true := by decide +kernel
theorem run241_clear_3 : run241.r.part run241.make 39 13 = true := by decide +kernel
theorem run241_clear_4 : run241.r.part run241.make 52 13 = true := by decide +kernel
theorem run241_clear_5 : run241.r.part run241.make 65 13 = true := by decide +kernel
theorem run241_clear_6 : run241.r.part run241.make 78 13 = true := by decide +kernel
theorem run241_clear_01 : run241.r.part run241.make 0 26 = true :=
  Span.join run241_clear_0 run241_clear_1 rfl rfl
theorem run241_clear_02 : run241.r.part run241.make 0 39 = true :=
  Span.join run241_clear_01 run241_clear_2 rfl rfl
theorem run241_clear_03 : run241.r.part run241.make 0 52 = true :=
  Span.join run241_clear_02 run241_clear_3 rfl rfl
theorem run241_clear_04 : run241.r.part run241.make 0 65 = true :=
  Span.join run241_clear_03 run241_clear_4 rfl rfl
theorem run241_clear_05 : run241.r.part run241.make 0 78 = true :=
  Span.join run241_clear_04 run241_clear_5 rfl rfl
theorem run241_clear : run241.r.part run241.make 0 run241.r.count = true :=
  Span.join run241_clear_05 run241_clear_6 rfl rfl

end AsIf.Log1pDiv
