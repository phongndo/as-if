import AsIf.MathCore.Log1pDivRuns

/-! The sweeps of the function, part 18. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run162_clear_0 : run162.r.part run162.make 0 13 = true := by decide +kernel
theorem run162_clear_1 : run162.r.part run162.make 13 13 = true := by decide +kernel
theorem run162_clear_2 : run162.r.part run162.make 26 13 = true := by decide +kernel
theorem run162_clear_3 : run162.r.part run162.make 39 13 = true := by decide +kernel
theorem run162_clear_4 : run162.r.part run162.make 52 13 = true := by decide +kernel
theorem run162_clear_5 : run162.r.part run162.make 65 13 = true := by decide +kernel
theorem run162_clear_6 : run162.r.part run162.make 78 13 = true := by decide +kernel
theorem run162_clear_7 : run162.r.part run162.make 91 13 = true := by decide +kernel
theorem run162_clear_8 : run162.r.part run162.make 104 13 = true := by decide +kernel
theorem run162_clear_9 : run162.r.part run162.make 117 11 = true := by decide +kernel
theorem run162_clear_01 : run162.r.part run162.make 0 26 = true :=
  Span.join run162_clear_0 run162_clear_1 rfl rfl
theorem run162_clear_02 : run162.r.part run162.make 0 39 = true :=
  Span.join run162_clear_01 run162_clear_2 rfl rfl
theorem run162_clear_03 : run162.r.part run162.make 0 52 = true :=
  Span.join run162_clear_02 run162_clear_3 rfl rfl
theorem run162_clear_04 : run162.r.part run162.make 0 65 = true :=
  Span.join run162_clear_03 run162_clear_4 rfl rfl
theorem run162_clear_05 : run162.r.part run162.make 0 78 = true :=
  Span.join run162_clear_04 run162_clear_5 rfl rfl
theorem run162_clear_06 : run162.r.part run162.make 0 91 = true :=
  Span.join run162_clear_05 run162_clear_6 rfl rfl
theorem run162_clear_07 : run162.r.part run162.make 0 104 = true :=
  Span.join run162_clear_06 run162_clear_7 rfl rfl
theorem run162_clear_08 : run162.r.part run162.make 0 117 = true :=
  Span.join run162_clear_07 run162_clear_8 rfl rfl
theorem run162_clear : run162.r.part run162.make 0 run162.r.count = true :=
  Span.join run162_clear_08 run162_clear_9 rfl rfl
theorem run163_clear_0 : run163.r.part run163.make 0 13 = true := by decide +kernel
theorem run163_clear_1 : run163.r.part run163.make 13 13 = true := by decide +kernel
theorem run163_clear_2 : run163.r.part run163.make 26 13 = true := by decide +kernel
theorem run163_clear_3 : run163.r.part run163.make 39 13 = true := by decide +kernel
theorem run163_clear_4 : run163.r.part run163.make 52 13 = true := by decide +kernel
theorem run163_clear_5 : run163.r.part run163.make 65 13 = true := by decide +kernel
theorem run163_clear_6 : run163.r.part run163.make 78 13 = true := by decide +kernel
theorem run163_clear_7 : run163.r.part run163.make 91 13 = true := by decide +kernel
theorem run163_clear_8 : run163.r.part run163.make 104 13 = true := by decide +kernel
theorem run163_clear_9 : run163.r.part run163.make 117 11 = true := by decide +kernel
theorem run163_clear_01 : run163.r.part run163.make 0 26 = true :=
  Span.join run163_clear_0 run163_clear_1 rfl rfl
theorem run163_clear_02 : run163.r.part run163.make 0 39 = true :=
  Span.join run163_clear_01 run163_clear_2 rfl rfl
theorem run163_clear_03 : run163.r.part run163.make 0 52 = true :=
  Span.join run163_clear_02 run163_clear_3 rfl rfl
theorem run163_clear_04 : run163.r.part run163.make 0 65 = true :=
  Span.join run163_clear_03 run163_clear_4 rfl rfl
theorem run163_clear_05 : run163.r.part run163.make 0 78 = true :=
  Span.join run163_clear_04 run163_clear_5 rfl rfl
theorem run163_clear_06 : run163.r.part run163.make 0 91 = true :=
  Span.join run163_clear_05 run163_clear_6 rfl rfl
theorem run163_clear_07 : run163.r.part run163.make 0 104 = true :=
  Span.join run163_clear_06 run163_clear_7 rfl rfl
theorem run163_clear_08 : run163.r.part run163.make 0 117 = true :=
  Span.join run163_clear_07 run163_clear_8 rfl rfl
theorem run163_clear : run163.r.part run163.make 0 run163.r.count = true :=
  Span.join run163_clear_08 run163_clear_9 rfl rfl
theorem run164_clear_0 : run164.r.part run164.make 0 13 = true := by decide +kernel
theorem run164_clear_1 : run164.r.part run164.make 13 13 = true := by decide +kernel
theorem run164_clear_2 : run164.r.part run164.make 26 13 = true := by decide +kernel
theorem run164_clear_3 : run164.r.part run164.make 39 13 = true := by decide +kernel
theorem run164_clear_4 : run164.r.part run164.make 52 13 = true := by decide +kernel
theorem run164_clear_5 : run164.r.part run164.make 65 13 = true := by decide +kernel
theorem run164_clear_6 : run164.r.part run164.make 78 13 = true := by decide +kernel
theorem run164_clear_7 : run164.r.part run164.make 91 13 = true := by decide +kernel
theorem run164_clear_8 : run164.r.part run164.make 104 13 = true := by decide +kernel
theorem run164_clear_9 : run164.r.part run164.make 117 11 = true := by decide +kernel
theorem run164_clear_01 : run164.r.part run164.make 0 26 = true :=
  Span.join run164_clear_0 run164_clear_1 rfl rfl
theorem run164_clear_02 : run164.r.part run164.make 0 39 = true :=
  Span.join run164_clear_01 run164_clear_2 rfl rfl
theorem run164_clear_03 : run164.r.part run164.make 0 52 = true :=
  Span.join run164_clear_02 run164_clear_3 rfl rfl
theorem run164_clear_04 : run164.r.part run164.make 0 65 = true :=
  Span.join run164_clear_03 run164_clear_4 rfl rfl
theorem run164_clear_05 : run164.r.part run164.make 0 78 = true :=
  Span.join run164_clear_04 run164_clear_5 rfl rfl
theorem run164_clear_06 : run164.r.part run164.make 0 91 = true :=
  Span.join run164_clear_05 run164_clear_6 rfl rfl
theorem run164_clear_07 : run164.r.part run164.make 0 104 = true :=
  Span.join run164_clear_06 run164_clear_7 rfl rfl
theorem run164_clear_08 : run164.r.part run164.make 0 117 = true :=
  Span.join run164_clear_07 run164_clear_8 rfl rfl
theorem run164_clear : run164.r.part run164.make 0 run164.r.count = true :=
  Span.join run164_clear_08 run164_clear_9 rfl rfl
theorem run165_clear_0 : run165.r.part run165.make 0 12 = true := by decide +kernel
theorem run165_clear_1 : run165.r.part run165.make 12 12 = true := by decide +kernel
theorem run165_clear_2 : run165.r.part run165.make 24 12 = true := by decide +kernel
theorem run165_clear_3 : run165.r.part run165.make 36 9 = true := by decide +kernel
theorem run165_clear_01 : run165.r.part run165.make 0 24 = true :=
  Span.join run165_clear_0 run165_clear_1 rfl rfl
theorem run165_clear_02 : run165.r.part run165.make 0 36 = true :=
  Span.join run165_clear_01 run165_clear_2 rfl rfl
theorem run165_clear : run165.r.part run165.make 0 run165.r.count = true :=
  Span.join run165_clear_02 run165_clear_3 rfl rfl
theorem run166_clear : run166.r.part run166.make 0 run166.r.count = true := by decide +kernel
theorem run167_clear : run167.r.part run167.make 0 run167.r.count = true := by decide +kernel
theorem run168_clear : run168.r.part run168.make 0 run168.r.count = true := by decide +kernel
theorem run169_clear : run169.r.part run169.make 0 run169.r.count = true := by decide +kernel
theorem run170_clear : run170.r.part run170.make 0 run170.r.count = true := by decide +kernel
theorem run171_clear : run171.r.part run171.make 0 run171.r.count = true := by decide +kernel
theorem run172_clear_0 : run172.r.part run172.make 0 14 = true := by decide +kernel
theorem run172_clear_1 : run172.r.part run172.make 14 14 = true := by decide +kernel
theorem run172_clear_2 : run172.r.part run172.make 28 14 = true := by decide +kernel
theorem run172_clear_3 : run172.r.part run172.make 42 14 = true := by decide +kernel
theorem run172_clear_4 : run172.r.part run172.make 56 14 = true := by decide +kernel
theorem run172_clear_5 : run172.r.part run172.make 70 12 = true := by decide +kernel
theorem run172_clear_01 : run172.r.part run172.make 0 28 = true :=
  Span.join run172_clear_0 run172_clear_1 rfl rfl
theorem run172_clear_02 : run172.r.part run172.make 0 42 = true :=
  Span.join run172_clear_01 run172_clear_2 rfl rfl
theorem run172_clear_03 : run172.r.part run172.make 0 56 = true :=
  Span.join run172_clear_02 run172_clear_3 rfl rfl
theorem run172_clear_04 : run172.r.part run172.make 0 70 = true :=
  Span.join run172_clear_03 run172_clear_4 rfl rfl
theorem run172_clear : run172.r.part run172.make 0 run172.r.count = true :=
  Span.join run172_clear_04 run172_clear_5 rfl rfl

end AsIf.Log1pDiv
