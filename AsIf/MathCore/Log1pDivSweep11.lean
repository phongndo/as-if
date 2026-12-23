import AsIf.MathCore.Log1pDivRuns

/-! The sweeps of the function, part 11. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run125_clear_0 : run125.r.part run125.make 0 13 = true := by decide +kernel
theorem run125_clear_1 : run125.r.part run125.make 13 13 = true := by decide +kernel
theorem run125_clear_2 : run125.r.part run125.make 26 13 = true := by decide +kernel
theorem run125_clear_3 : run125.r.part run125.make 39 13 = true := by decide +kernel
theorem run125_clear_4 : run125.r.part run125.make 52 13 = true := by decide +kernel
theorem run125_clear_5 : run125.r.part run125.make 65 13 = true := by decide +kernel
theorem run125_clear_6 : run125.r.part run125.make 78 13 = true := by decide +kernel
theorem run125_clear_7 : run125.r.part run125.make 91 13 = true := by decide +kernel
theorem run125_clear_8 : run125.r.part run125.make 104 13 = true := by decide +kernel
theorem run125_clear_9 : run125.r.part run125.make 117 11 = true := by decide +kernel
theorem run125_clear_01 : run125.r.part run125.make 0 26 = true :=
  Span.join run125_clear_0 run125_clear_1 rfl rfl
theorem run125_clear_02 : run125.r.part run125.make 0 39 = true :=
  Span.join run125_clear_01 run125_clear_2 rfl rfl
theorem run125_clear_03 : run125.r.part run125.make 0 52 = true :=
  Span.join run125_clear_02 run125_clear_3 rfl rfl
theorem run125_clear_04 : run125.r.part run125.make 0 65 = true :=
  Span.join run125_clear_03 run125_clear_4 rfl rfl
theorem run125_clear_05 : run125.r.part run125.make 0 78 = true :=
  Span.join run125_clear_04 run125_clear_5 rfl rfl
theorem run125_clear_06 : run125.r.part run125.make 0 91 = true :=
  Span.join run125_clear_05 run125_clear_6 rfl rfl
theorem run125_clear_07 : run125.r.part run125.make 0 104 = true :=
  Span.join run125_clear_06 run125_clear_7 rfl rfl
theorem run125_clear_08 : run125.r.part run125.make 0 117 = true :=
  Span.join run125_clear_07 run125_clear_8 rfl rfl
theorem run125_clear : run125.r.part run125.make 0 run125.r.count = true :=
  Span.join run125_clear_08 run125_clear_9 rfl rfl
theorem run126_clear_0 : run126.r.part run126.make 0 13 = true := by decide +kernel
theorem run126_clear_1 : run126.r.part run126.make 13 13 = true := by decide +kernel
theorem run126_clear_2 : run126.r.part run126.make 26 13 = true := by decide +kernel
theorem run126_clear_3 : run126.r.part run126.make 39 13 = true := by decide +kernel
theorem run126_clear_4 : run126.r.part run126.make 52 13 = true := by decide +kernel
theorem run126_clear_5 : run126.r.part run126.make 65 13 = true := by decide +kernel
theorem run126_clear_6 : run126.r.part run126.make 78 13 = true := by decide +kernel
theorem run126_clear_7 : run126.r.part run126.make 91 13 = true := by decide +kernel
theorem run126_clear_8 : run126.r.part run126.make 104 13 = true := by decide +kernel
theorem run126_clear_9 : run126.r.part run126.make 117 11 = true := by decide +kernel
theorem run126_clear_01 : run126.r.part run126.make 0 26 = true :=
  Span.join run126_clear_0 run126_clear_1 rfl rfl
theorem run126_clear_02 : run126.r.part run126.make 0 39 = true :=
  Span.join run126_clear_01 run126_clear_2 rfl rfl
theorem run126_clear_03 : run126.r.part run126.make 0 52 = true :=
  Span.join run126_clear_02 run126_clear_3 rfl rfl
theorem run126_clear_04 : run126.r.part run126.make 0 65 = true :=
  Span.join run126_clear_03 run126_clear_4 rfl rfl
theorem run126_clear_05 : run126.r.part run126.make 0 78 = true :=
  Span.join run126_clear_04 run126_clear_5 rfl rfl
theorem run126_clear_06 : run126.r.part run126.make 0 91 = true :=
  Span.join run126_clear_05 run126_clear_6 rfl rfl
theorem run126_clear_07 : run126.r.part run126.make 0 104 = true :=
  Span.join run126_clear_06 run126_clear_7 rfl rfl
theorem run126_clear_08 : run126.r.part run126.make 0 117 = true :=
  Span.join run126_clear_07 run126_clear_8 rfl rfl
theorem run126_clear : run126.r.part run126.make 0 run126.r.count = true :=
  Span.join run126_clear_08 run126_clear_9 rfl rfl
theorem run127_clear_0 : run127.r.part run127.make 0 13 = true := by decide +kernel
theorem run127_clear_1 : run127.r.part run127.make 13 13 = true := by decide +kernel
theorem run127_clear_2 : run127.r.part run127.make 26 13 = true := by decide +kernel
theorem run127_clear_3 : run127.r.part run127.make 39 13 = true := by decide +kernel
theorem run127_clear_4 : run127.r.part run127.make 52 13 = true := by decide +kernel
theorem run127_clear_5 : run127.r.part run127.make 65 13 = true := by decide +kernel
theorem run127_clear_6 : run127.r.part run127.make 78 13 = true := by decide +kernel
theorem run127_clear_7 : run127.r.part run127.make 91 13 = true := by decide +kernel
theorem run127_clear_8 : run127.r.part run127.make 104 13 = true := by decide +kernel
theorem run127_clear_9 : run127.r.part run127.make 117 11 = true := by decide +kernel
theorem run127_clear_01 : run127.r.part run127.make 0 26 = true :=
  Span.join run127_clear_0 run127_clear_1 rfl rfl
theorem run127_clear_02 : run127.r.part run127.make 0 39 = true :=
  Span.join run127_clear_01 run127_clear_2 rfl rfl
theorem run127_clear_03 : run127.r.part run127.make 0 52 = true :=
  Span.join run127_clear_02 run127_clear_3 rfl rfl
theorem run127_clear_04 : run127.r.part run127.make 0 65 = true :=
  Span.join run127_clear_03 run127_clear_4 rfl rfl
theorem run127_clear_05 : run127.r.part run127.make 0 78 = true :=
  Span.join run127_clear_04 run127_clear_5 rfl rfl
theorem run127_clear_06 : run127.r.part run127.make 0 91 = true :=
  Span.join run127_clear_05 run127_clear_6 rfl rfl
theorem run127_clear_07 : run127.r.part run127.make 0 104 = true :=
  Span.join run127_clear_06 run127_clear_7 rfl rfl
theorem run127_clear_08 : run127.r.part run127.make 0 117 = true :=
  Span.join run127_clear_07 run127_clear_8 rfl rfl
theorem run127_clear : run127.r.part run127.make 0 run127.r.count = true :=
  Span.join run127_clear_08 run127_clear_9 rfl rfl
theorem run128_clear_0 : run128.r.part run128.make 0 13 = true := by decide +kernel
theorem run128_clear_1 : run128.r.part run128.make 13 13 = true := by decide +kernel
theorem run128_clear_2 : run128.r.part run128.make 26 13 = true := by decide +kernel
theorem run128_clear_3 : run128.r.part run128.make 39 13 = true := by decide +kernel
theorem run128_clear_4 : run128.r.part run128.make 52 13 = true := by decide +kernel
theorem run128_clear_5 : run128.r.part run128.make 65 13 = true := by decide +kernel
theorem run128_clear_6 : run128.r.part run128.make 78 13 = true := by decide +kernel
theorem run128_clear_7 : run128.r.part run128.make 91 13 = true := by decide +kernel
theorem run128_clear_8 : run128.r.part run128.make 104 13 = true := by decide +kernel
theorem run128_clear_9 : run128.r.part run128.make 117 11 = true := by decide +kernel
theorem run128_clear_01 : run128.r.part run128.make 0 26 = true :=
  Span.join run128_clear_0 run128_clear_1 rfl rfl
theorem run128_clear_02 : run128.r.part run128.make 0 39 = true :=
  Span.join run128_clear_01 run128_clear_2 rfl rfl
theorem run128_clear_03 : run128.r.part run128.make 0 52 = true :=
  Span.join run128_clear_02 run128_clear_3 rfl rfl
theorem run128_clear_04 : run128.r.part run128.make 0 65 = true :=
  Span.join run128_clear_03 run128_clear_4 rfl rfl
theorem run128_clear_05 : run128.r.part run128.make 0 78 = true :=
  Span.join run128_clear_04 run128_clear_5 rfl rfl
theorem run128_clear_06 : run128.r.part run128.make 0 91 = true :=
  Span.join run128_clear_05 run128_clear_6 rfl rfl
theorem run128_clear_07 : run128.r.part run128.make 0 104 = true :=
  Span.join run128_clear_06 run128_clear_7 rfl rfl
theorem run128_clear_08 : run128.r.part run128.make 0 117 = true :=
  Span.join run128_clear_07 run128_clear_8 rfl rfl
theorem run128_clear : run128.r.part run128.make 0 run128.r.count = true :=
  Span.join run128_clear_08 run128_clear_9 rfl rfl

end AsIf.Log1pDiv
