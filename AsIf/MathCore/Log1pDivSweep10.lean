import AsIf.MathCore.Log1pDivRuns

/-! The sweeps of the function, part 10. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run121_clear_0 : run121.r.part run121.make 0 13 = true := by decide +kernel
theorem run121_clear_1 : run121.r.part run121.make 13 13 = true := by decide +kernel
theorem run121_clear_2 : run121.r.part run121.make 26 13 = true := by decide +kernel
theorem run121_clear_3 : run121.r.part run121.make 39 13 = true := by decide +kernel
theorem run121_clear_4 : run121.r.part run121.make 52 13 = true := by decide +kernel
theorem run121_clear_5 : run121.r.part run121.make 65 13 = true := by decide +kernel
theorem run121_clear_6 : run121.r.part run121.make 78 13 = true := by decide +kernel
theorem run121_clear_7 : run121.r.part run121.make 91 13 = true := by decide +kernel
theorem run121_clear_8 : run121.r.part run121.make 104 13 = true := by decide +kernel
theorem run121_clear_9 : run121.r.part run121.make 117 11 = true := by decide +kernel
theorem run121_clear_01 : run121.r.part run121.make 0 26 = true :=
  Span.join run121_clear_0 run121_clear_1 rfl rfl
theorem run121_clear_02 : run121.r.part run121.make 0 39 = true :=
  Span.join run121_clear_01 run121_clear_2 rfl rfl
theorem run121_clear_03 : run121.r.part run121.make 0 52 = true :=
  Span.join run121_clear_02 run121_clear_3 rfl rfl
theorem run121_clear_04 : run121.r.part run121.make 0 65 = true :=
  Span.join run121_clear_03 run121_clear_4 rfl rfl
theorem run121_clear_05 : run121.r.part run121.make 0 78 = true :=
  Span.join run121_clear_04 run121_clear_5 rfl rfl
theorem run121_clear_06 : run121.r.part run121.make 0 91 = true :=
  Span.join run121_clear_05 run121_clear_6 rfl rfl
theorem run121_clear_07 : run121.r.part run121.make 0 104 = true :=
  Span.join run121_clear_06 run121_clear_7 rfl rfl
theorem run121_clear_08 : run121.r.part run121.make 0 117 = true :=
  Span.join run121_clear_07 run121_clear_8 rfl rfl
theorem run121_clear : run121.r.part run121.make 0 run121.r.count = true :=
  Span.join run121_clear_08 run121_clear_9 rfl rfl
theorem run122_clear_0 : run122.r.part run122.make 0 13 = true := by decide +kernel
theorem run122_clear_1 : run122.r.part run122.make 13 13 = true := by decide +kernel
theorem run122_clear_2 : run122.r.part run122.make 26 13 = true := by decide +kernel
theorem run122_clear_3 : run122.r.part run122.make 39 13 = true := by decide +kernel
theorem run122_clear_4 : run122.r.part run122.make 52 13 = true := by decide +kernel
theorem run122_clear_5 : run122.r.part run122.make 65 13 = true := by decide +kernel
theorem run122_clear_6 : run122.r.part run122.make 78 13 = true := by decide +kernel
theorem run122_clear_7 : run122.r.part run122.make 91 13 = true := by decide +kernel
theorem run122_clear_8 : run122.r.part run122.make 104 13 = true := by decide +kernel
theorem run122_clear_9 : run122.r.part run122.make 117 11 = true := by decide +kernel
theorem run122_clear_01 : run122.r.part run122.make 0 26 = true :=
  Span.join run122_clear_0 run122_clear_1 rfl rfl
theorem run122_clear_02 : run122.r.part run122.make 0 39 = true :=
  Span.join run122_clear_01 run122_clear_2 rfl rfl
theorem run122_clear_03 : run122.r.part run122.make 0 52 = true :=
  Span.join run122_clear_02 run122_clear_3 rfl rfl
theorem run122_clear_04 : run122.r.part run122.make 0 65 = true :=
  Span.join run122_clear_03 run122_clear_4 rfl rfl
theorem run122_clear_05 : run122.r.part run122.make 0 78 = true :=
  Span.join run122_clear_04 run122_clear_5 rfl rfl
theorem run122_clear_06 : run122.r.part run122.make 0 91 = true :=
  Span.join run122_clear_05 run122_clear_6 rfl rfl
theorem run122_clear_07 : run122.r.part run122.make 0 104 = true :=
  Span.join run122_clear_06 run122_clear_7 rfl rfl
theorem run122_clear_08 : run122.r.part run122.make 0 117 = true :=
  Span.join run122_clear_07 run122_clear_8 rfl rfl
theorem run122_clear : run122.r.part run122.make 0 run122.r.count = true :=
  Span.join run122_clear_08 run122_clear_9 rfl rfl
theorem run123_clear_0 : run123.r.part run123.make 0 13 = true := by decide +kernel
theorem run123_clear_1 : run123.r.part run123.make 13 13 = true := by decide +kernel
theorem run123_clear_2 : run123.r.part run123.make 26 13 = true := by decide +kernel
theorem run123_clear_3 : run123.r.part run123.make 39 13 = true := by decide +kernel
theorem run123_clear_4 : run123.r.part run123.make 52 13 = true := by decide +kernel
theorem run123_clear_5 : run123.r.part run123.make 65 13 = true := by decide +kernel
theorem run123_clear_6 : run123.r.part run123.make 78 13 = true := by decide +kernel
theorem run123_clear_7 : run123.r.part run123.make 91 13 = true := by decide +kernel
theorem run123_clear_8 : run123.r.part run123.make 104 13 = true := by decide +kernel
theorem run123_clear_9 : run123.r.part run123.make 117 11 = true := by decide +kernel
theorem run123_clear_01 : run123.r.part run123.make 0 26 = true :=
  Span.join run123_clear_0 run123_clear_1 rfl rfl
theorem run123_clear_02 : run123.r.part run123.make 0 39 = true :=
  Span.join run123_clear_01 run123_clear_2 rfl rfl
theorem run123_clear_03 : run123.r.part run123.make 0 52 = true :=
  Span.join run123_clear_02 run123_clear_3 rfl rfl
theorem run123_clear_04 : run123.r.part run123.make 0 65 = true :=
  Span.join run123_clear_03 run123_clear_4 rfl rfl
theorem run123_clear_05 : run123.r.part run123.make 0 78 = true :=
  Span.join run123_clear_04 run123_clear_5 rfl rfl
theorem run123_clear_06 : run123.r.part run123.make 0 91 = true :=
  Span.join run123_clear_05 run123_clear_6 rfl rfl
theorem run123_clear_07 : run123.r.part run123.make 0 104 = true :=
  Span.join run123_clear_06 run123_clear_7 rfl rfl
theorem run123_clear_08 : run123.r.part run123.make 0 117 = true :=
  Span.join run123_clear_07 run123_clear_8 rfl rfl
theorem run123_clear : run123.r.part run123.make 0 run123.r.count = true :=
  Span.join run123_clear_08 run123_clear_9 rfl rfl
theorem run124_clear_0 : run124.r.part run124.make 0 13 = true := by decide +kernel
theorem run124_clear_1 : run124.r.part run124.make 13 13 = true := by decide +kernel
theorem run124_clear_2 : run124.r.part run124.make 26 13 = true := by decide +kernel
theorem run124_clear_3 : run124.r.part run124.make 39 13 = true := by decide +kernel
theorem run124_clear_4 : run124.r.part run124.make 52 13 = true := by decide +kernel
theorem run124_clear_5 : run124.r.part run124.make 65 13 = true := by decide +kernel
theorem run124_clear_6 : run124.r.part run124.make 78 13 = true := by decide +kernel
theorem run124_clear_7 : run124.r.part run124.make 91 13 = true := by decide +kernel
theorem run124_clear_8 : run124.r.part run124.make 104 13 = true := by decide +kernel
theorem run124_clear_9 : run124.r.part run124.make 117 11 = true := by decide +kernel
theorem run124_clear_01 : run124.r.part run124.make 0 26 = true :=
  Span.join run124_clear_0 run124_clear_1 rfl rfl
theorem run124_clear_02 : run124.r.part run124.make 0 39 = true :=
  Span.join run124_clear_01 run124_clear_2 rfl rfl
theorem run124_clear_03 : run124.r.part run124.make 0 52 = true :=
  Span.join run124_clear_02 run124_clear_3 rfl rfl
theorem run124_clear_04 : run124.r.part run124.make 0 65 = true :=
  Span.join run124_clear_03 run124_clear_4 rfl rfl
theorem run124_clear_05 : run124.r.part run124.make 0 78 = true :=
  Span.join run124_clear_04 run124_clear_5 rfl rfl
theorem run124_clear_06 : run124.r.part run124.make 0 91 = true :=
  Span.join run124_clear_05 run124_clear_6 rfl rfl
theorem run124_clear_07 : run124.r.part run124.make 0 104 = true :=
  Span.join run124_clear_06 run124_clear_7 rfl rfl
theorem run124_clear_08 : run124.r.part run124.make 0 117 = true :=
  Span.join run124_clear_07 run124_clear_8 rfl rfl
theorem run124_clear : run124.r.part run124.make 0 run124.r.count = true :=
  Span.join run124_clear_08 run124_clear_9 rfl rfl

end AsIf.Log1pDiv
