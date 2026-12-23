import AsIf.MathCore.Log1pDivRuns

/-! The sweeps of the function, part 20. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run177_clear_0 : run177.r.part run177.make 0 13 = true := by decide +kernel
theorem run177_clear_1 : run177.r.part run177.make 13 13 = true := by decide +kernel
theorem run177_clear_2 : run177.r.part run177.make 26 13 = true := by decide +kernel
theorem run177_clear_3 : run177.r.part run177.make 39 13 = true := by decide +kernel
theorem run177_clear_4 : run177.r.part run177.make 52 13 = true := by decide +kernel
theorem run177_clear_5 : run177.r.part run177.make 65 13 = true := by decide +kernel
theorem run177_clear_6 : run177.r.part run177.make 78 13 = true := by decide +kernel
theorem run177_clear_7 : run177.r.part run177.make 91 13 = true := by decide +kernel
theorem run177_clear_8 : run177.r.part run177.make 104 13 = true := by decide +kernel
theorem run177_clear_9 : run177.r.part run177.make 117 11 = true := by decide +kernel
theorem run177_clear_01 : run177.r.part run177.make 0 26 = true :=
  Span.join run177_clear_0 run177_clear_1 rfl rfl
theorem run177_clear_02 : run177.r.part run177.make 0 39 = true :=
  Span.join run177_clear_01 run177_clear_2 rfl rfl
theorem run177_clear_03 : run177.r.part run177.make 0 52 = true :=
  Span.join run177_clear_02 run177_clear_3 rfl rfl
theorem run177_clear_04 : run177.r.part run177.make 0 65 = true :=
  Span.join run177_clear_03 run177_clear_4 rfl rfl
theorem run177_clear_05 : run177.r.part run177.make 0 78 = true :=
  Span.join run177_clear_04 run177_clear_5 rfl rfl
theorem run177_clear_06 : run177.r.part run177.make 0 91 = true :=
  Span.join run177_clear_05 run177_clear_6 rfl rfl
theorem run177_clear_07 : run177.r.part run177.make 0 104 = true :=
  Span.join run177_clear_06 run177_clear_7 rfl rfl
theorem run177_clear_08 : run177.r.part run177.make 0 117 = true :=
  Span.join run177_clear_07 run177_clear_8 rfl rfl
theorem run177_clear : run177.r.part run177.make 0 run177.r.count = true :=
  Span.join run177_clear_08 run177_clear_9 rfl rfl
theorem run178_clear_0 : run178.r.part run178.make 0 13 = true := by decide +kernel
theorem run178_clear_1 : run178.r.part run178.make 13 13 = true := by decide +kernel
theorem run178_clear_2 : run178.r.part run178.make 26 13 = true := by decide +kernel
theorem run178_clear_3 : run178.r.part run178.make 39 13 = true := by decide +kernel
theorem run178_clear_4 : run178.r.part run178.make 52 13 = true := by decide +kernel
theorem run178_clear_5 : run178.r.part run178.make 65 13 = true := by decide +kernel
theorem run178_clear_6 : run178.r.part run178.make 78 13 = true := by decide +kernel
theorem run178_clear_7 : run178.r.part run178.make 91 13 = true := by decide +kernel
theorem run178_clear_8 : run178.r.part run178.make 104 13 = true := by decide +kernel
theorem run178_clear_9 : run178.r.part run178.make 117 11 = true := by decide +kernel
theorem run178_clear_01 : run178.r.part run178.make 0 26 = true :=
  Span.join run178_clear_0 run178_clear_1 rfl rfl
theorem run178_clear_02 : run178.r.part run178.make 0 39 = true :=
  Span.join run178_clear_01 run178_clear_2 rfl rfl
theorem run178_clear_03 : run178.r.part run178.make 0 52 = true :=
  Span.join run178_clear_02 run178_clear_3 rfl rfl
theorem run178_clear_04 : run178.r.part run178.make 0 65 = true :=
  Span.join run178_clear_03 run178_clear_4 rfl rfl
theorem run178_clear_05 : run178.r.part run178.make 0 78 = true :=
  Span.join run178_clear_04 run178_clear_5 rfl rfl
theorem run178_clear_06 : run178.r.part run178.make 0 91 = true :=
  Span.join run178_clear_05 run178_clear_6 rfl rfl
theorem run178_clear_07 : run178.r.part run178.make 0 104 = true :=
  Span.join run178_clear_06 run178_clear_7 rfl rfl
theorem run178_clear_08 : run178.r.part run178.make 0 117 = true :=
  Span.join run178_clear_07 run178_clear_8 rfl rfl
theorem run178_clear : run178.r.part run178.make 0 run178.r.count = true :=
  Span.join run178_clear_08 run178_clear_9 rfl rfl
theorem run179_clear_0 : run179.r.part run179.make 0 13 = true := by decide +kernel
theorem run179_clear_1 : run179.r.part run179.make 13 13 = true := by decide +kernel
theorem run179_clear_2 : run179.r.part run179.make 26 13 = true := by decide +kernel
theorem run179_clear_3 : run179.r.part run179.make 39 13 = true := by decide +kernel
theorem run179_clear_4 : run179.r.part run179.make 52 13 = true := by decide +kernel
theorem run179_clear_5 : run179.r.part run179.make 65 13 = true := by decide +kernel
theorem run179_clear_6 : run179.r.part run179.make 78 13 = true := by decide +kernel
theorem run179_clear_7 : run179.r.part run179.make 91 13 = true := by decide +kernel
theorem run179_clear_8 : run179.r.part run179.make 104 13 = true := by decide +kernel
theorem run179_clear_9 : run179.r.part run179.make 117 11 = true := by decide +kernel
theorem run179_clear_01 : run179.r.part run179.make 0 26 = true :=
  Span.join run179_clear_0 run179_clear_1 rfl rfl
theorem run179_clear_02 : run179.r.part run179.make 0 39 = true :=
  Span.join run179_clear_01 run179_clear_2 rfl rfl
theorem run179_clear_03 : run179.r.part run179.make 0 52 = true :=
  Span.join run179_clear_02 run179_clear_3 rfl rfl
theorem run179_clear_04 : run179.r.part run179.make 0 65 = true :=
  Span.join run179_clear_03 run179_clear_4 rfl rfl
theorem run179_clear_05 : run179.r.part run179.make 0 78 = true :=
  Span.join run179_clear_04 run179_clear_5 rfl rfl
theorem run179_clear_06 : run179.r.part run179.make 0 91 = true :=
  Span.join run179_clear_05 run179_clear_6 rfl rfl
theorem run179_clear_07 : run179.r.part run179.make 0 104 = true :=
  Span.join run179_clear_06 run179_clear_7 rfl rfl
theorem run179_clear_08 : run179.r.part run179.make 0 117 = true :=
  Span.join run179_clear_07 run179_clear_8 rfl rfl
theorem run179_clear : run179.r.part run179.make 0 run179.r.count = true :=
  Span.join run179_clear_08 run179_clear_9 rfl rfl
theorem run180_clear_0 : run180.r.part run180.make 0 13 = true := by decide +kernel
theorem run180_clear_1 : run180.r.part run180.make 13 13 = true := by decide +kernel
theorem run180_clear_2 : run180.r.part run180.make 26 13 = true := by decide +kernel
theorem run180_clear_3 : run180.r.part run180.make 39 13 = true := by decide +kernel
theorem run180_clear_4 : run180.r.part run180.make 52 13 = true := by decide +kernel
theorem run180_clear_5 : run180.r.part run180.make 65 13 = true := by decide +kernel
theorem run180_clear_6 : run180.r.part run180.make 78 13 = true := by decide +kernel
theorem run180_clear_7 : run180.r.part run180.make 91 13 = true := by decide +kernel
theorem run180_clear_8 : run180.r.part run180.make 104 13 = true := by decide +kernel
theorem run180_clear_9 : run180.r.part run180.make 117 11 = true := by decide +kernel
theorem run180_clear_01 : run180.r.part run180.make 0 26 = true :=
  Span.join run180_clear_0 run180_clear_1 rfl rfl
theorem run180_clear_02 : run180.r.part run180.make 0 39 = true :=
  Span.join run180_clear_01 run180_clear_2 rfl rfl
theorem run180_clear_03 : run180.r.part run180.make 0 52 = true :=
  Span.join run180_clear_02 run180_clear_3 rfl rfl
theorem run180_clear_04 : run180.r.part run180.make 0 65 = true :=
  Span.join run180_clear_03 run180_clear_4 rfl rfl
theorem run180_clear_05 : run180.r.part run180.make 0 78 = true :=
  Span.join run180_clear_04 run180_clear_5 rfl rfl
theorem run180_clear_06 : run180.r.part run180.make 0 91 = true :=
  Span.join run180_clear_05 run180_clear_6 rfl rfl
theorem run180_clear_07 : run180.r.part run180.make 0 104 = true :=
  Span.join run180_clear_06 run180_clear_7 rfl rfl
theorem run180_clear_08 : run180.r.part run180.make 0 117 = true :=
  Span.join run180_clear_07 run180_clear_8 rfl rfl
theorem run180_clear : run180.r.part run180.make 0 run180.r.count = true :=
  Span.join run180_clear_08 run180_clear_9 rfl rfl

end AsIf.Log1pDiv
