import AsIf.MathCore.Log1pDivRuns

/-! The sweeps of the function, part 26. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run201_clear_0 : run201.r.part run201.make 0 13 = true := by decide +kernel
theorem run201_clear_1 : run201.r.part run201.make 13 13 = true := by decide +kernel
theorem run201_clear_2 : run201.r.part run201.make 26 13 = true := by decide +kernel
theorem run201_clear_3 : run201.r.part run201.make 39 13 = true := by decide +kernel
theorem run201_clear_4 : run201.r.part run201.make 52 13 = true := by decide +kernel
theorem run201_clear_5 : run201.r.part run201.make 65 13 = true := by decide +kernel
theorem run201_clear_6 : run201.r.part run201.make 78 13 = true := by decide +kernel
theorem run201_clear_7 : run201.r.part run201.make 91 13 = true := by decide +kernel
theorem run201_clear_8 : run201.r.part run201.make 104 13 = true := by decide +kernel
theorem run201_clear_9 : run201.r.part run201.make 117 11 = true := by decide +kernel
theorem run201_clear_01 : run201.r.part run201.make 0 26 = true :=
  Span.join run201_clear_0 run201_clear_1 rfl rfl
theorem run201_clear_02 : run201.r.part run201.make 0 39 = true :=
  Span.join run201_clear_01 run201_clear_2 rfl rfl
theorem run201_clear_03 : run201.r.part run201.make 0 52 = true :=
  Span.join run201_clear_02 run201_clear_3 rfl rfl
theorem run201_clear_04 : run201.r.part run201.make 0 65 = true :=
  Span.join run201_clear_03 run201_clear_4 rfl rfl
theorem run201_clear_05 : run201.r.part run201.make 0 78 = true :=
  Span.join run201_clear_04 run201_clear_5 rfl rfl
theorem run201_clear_06 : run201.r.part run201.make 0 91 = true :=
  Span.join run201_clear_05 run201_clear_6 rfl rfl
theorem run201_clear_07 : run201.r.part run201.make 0 104 = true :=
  Span.join run201_clear_06 run201_clear_7 rfl rfl
theorem run201_clear_08 : run201.r.part run201.make 0 117 = true :=
  Span.join run201_clear_07 run201_clear_8 rfl rfl
theorem run201_clear : run201.r.part run201.make 0 run201.r.count = true :=
  Span.join run201_clear_08 run201_clear_9 rfl rfl
theorem run202_clear_0 : run202.r.part run202.make 0 13 = true := by decide +kernel
theorem run202_clear_1 : run202.r.part run202.make 13 13 = true := by decide +kernel
theorem run202_clear_2 : run202.r.part run202.make 26 13 = true := by decide +kernel
theorem run202_clear_3 : run202.r.part run202.make 39 13 = true := by decide +kernel
theorem run202_clear_4 : run202.r.part run202.make 52 13 = true := by decide +kernel
theorem run202_clear_5 : run202.r.part run202.make 65 13 = true := by decide +kernel
theorem run202_clear_6 : run202.r.part run202.make 78 13 = true := by decide +kernel
theorem run202_clear_7 : run202.r.part run202.make 91 13 = true := by decide +kernel
theorem run202_clear_8 : run202.r.part run202.make 104 13 = true := by decide +kernel
theorem run202_clear_9 : run202.r.part run202.make 117 11 = true := by decide +kernel
theorem run202_clear_01 : run202.r.part run202.make 0 26 = true :=
  Span.join run202_clear_0 run202_clear_1 rfl rfl
theorem run202_clear_02 : run202.r.part run202.make 0 39 = true :=
  Span.join run202_clear_01 run202_clear_2 rfl rfl
theorem run202_clear_03 : run202.r.part run202.make 0 52 = true :=
  Span.join run202_clear_02 run202_clear_3 rfl rfl
theorem run202_clear_04 : run202.r.part run202.make 0 65 = true :=
  Span.join run202_clear_03 run202_clear_4 rfl rfl
theorem run202_clear_05 : run202.r.part run202.make 0 78 = true :=
  Span.join run202_clear_04 run202_clear_5 rfl rfl
theorem run202_clear_06 : run202.r.part run202.make 0 91 = true :=
  Span.join run202_clear_05 run202_clear_6 rfl rfl
theorem run202_clear_07 : run202.r.part run202.make 0 104 = true :=
  Span.join run202_clear_06 run202_clear_7 rfl rfl
theorem run202_clear_08 : run202.r.part run202.make 0 117 = true :=
  Span.join run202_clear_07 run202_clear_8 rfl rfl
theorem run202_clear : run202.r.part run202.make 0 run202.r.count = true :=
  Span.join run202_clear_08 run202_clear_9 rfl rfl
theorem run203_clear_0 : run203.r.part run203.make 0 13 = true := by decide +kernel
theorem run203_clear_1 : run203.r.part run203.make 13 13 = true := by decide +kernel
theorem run203_clear_2 : run203.r.part run203.make 26 13 = true := by decide +kernel
theorem run203_clear_3 : run203.r.part run203.make 39 13 = true := by decide +kernel
theorem run203_clear_4 : run203.r.part run203.make 52 13 = true := by decide +kernel
theorem run203_clear_5 : run203.r.part run203.make 65 13 = true := by decide +kernel
theorem run203_clear_6 : run203.r.part run203.make 78 13 = true := by decide +kernel
theorem run203_clear_7 : run203.r.part run203.make 91 13 = true := by decide +kernel
theorem run203_clear_8 : run203.r.part run203.make 104 13 = true := by decide +kernel
theorem run203_clear_9 : run203.r.part run203.make 117 11 = true := by decide +kernel
theorem run203_clear_01 : run203.r.part run203.make 0 26 = true :=
  Span.join run203_clear_0 run203_clear_1 rfl rfl
theorem run203_clear_02 : run203.r.part run203.make 0 39 = true :=
  Span.join run203_clear_01 run203_clear_2 rfl rfl
theorem run203_clear_03 : run203.r.part run203.make 0 52 = true :=
  Span.join run203_clear_02 run203_clear_3 rfl rfl
theorem run203_clear_04 : run203.r.part run203.make 0 65 = true :=
  Span.join run203_clear_03 run203_clear_4 rfl rfl
theorem run203_clear_05 : run203.r.part run203.make 0 78 = true :=
  Span.join run203_clear_04 run203_clear_5 rfl rfl
theorem run203_clear_06 : run203.r.part run203.make 0 91 = true :=
  Span.join run203_clear_05 run203_clear_6 rfl rfl
theorem run203_clear_07 : run203.r.part run203.make 0 104 = true :=
  Span.join run203_clear_06 run203_clear_7 rfl rfl
theorem run203_clear_08 : run203.r.part run203.make 0 117 = true :=
  Span.join run203_clear_07 run203_clear_8 rfl rfl
theorem run203_clear : run203.r.part run203.make 0 run203.r.count = true :=
  Span.join run203_clear_08 run203_clear_9 rfl rfl
theorem run204_clear_0 : run204.r.part run204.make 0 13 = true := by decide +kernel
theorem run204_clear_1 : run204.r.part run204.make 13 13 = true := by decide +kernel
theorem run204_clear_2 : run204.r.part run204.make 26 13 = true := by decide +kernel
theorem run204_clear_3 : run204.r.part run204.make 39 13 = true := by decide +kernel
theorem run204_clear_4 : run204.r.part run204.make 52 13 = true := by decide +kernel
theorem run204_clear_5 : run204.r.part run204.make 65 13 = true := by decide +kernel
theorem run204_clear_6 : run204.r.part run204.make 78 13 = true := by decide +kernel
theorem run204_clear_7 : run204.r.part run204.make 91 13 = true := by decide +kernel
theorem run204_clear_8 : run204.r.part run204.make 104 13 = true := by decide +kernel
theorem run204_clear_9 : run204.r.part run204.make 117 11 = true := by decide +kernel
theorem run204_clear_01 : run204.r.part run204.make 0 26 = true :=
  Span.join run204_clear_0 run204_clear_1 rfl rfl
theorem run204_clear_02 : run204.r.part run204.make 0 39 = true :=
  Span.join run204_clear_01 run204_clear_2 rfl rfl
theorem run204_clear_03 : run204.r.part run204.make 0 52 = true :=
  Span.join run204_clear_02 run204_clear_3 rfl rfl
theorem run204_clear_04 : run204.r.part run204.make 0 65 = true :=
  Span.join run204_clear_03 run204_clear_4 rfl rfl
theorem run204_clear_05 : run204.r.part run204.make 0 78 = true :=
  Span.join run204_clear_04 run204_clear_5 rfl rfl
theorem run204_clear_06 : run204.r.part run204.make 0 91 = true :=
  Span.join run204_clear_05 run204_clear_6 rfl rfl
theorem run204_clear_07 : run204.r.part run204.make 0 104 = true :=
  Span.join run204_clear_06 run204_clear_7 rfl rfl
theorem run204_clear_08 : run204.r.part run204.make 0 117 = true :=
  Span.join run204_clear_07 run204_clear_8 rfl rfl
theorem run204_clear : run204.r.part run204.make 0 run204.r.count = true :=
  Span.join run204_clear_08 run204_clear_9 rfl rfl

end AsIf.Log1pDiv
