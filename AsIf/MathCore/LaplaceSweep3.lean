import AsIf.MathCore.LaplaceRuns

/-! Sweeps of `laplace_cdff`, part 3. -/

namespace AsIf.Laplace
open Hyp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem patch20_clear : patch20.swept = true := by decide +kernel
theorem patch21_clear : patch21.swept = true := by decide +kernel
theorem patch22_clear : patch22.swept = true := by decide +kernel
theorem span0_clear : span0.part 0 span0.count = true := by decide +kernel
theorem span1_0 : span1.part 0 74 = true := by decide +kernel
theorem span1_1 : span1.part 74 74 = true := by decide +kernel
theorem span1_2 : span1.part 148 74 = true := by decide +kernel
theorem span1_3 : span1.part 222 74 = true := by decide +kernel
theorem span1_4 : span1.part 296 74 = true := by decide +kernel
theorem span1_01 : span1.part 0 148 = true := Span.join span1_0 span1_1 rfl rfl
theorem span1_02 : span1.part 0 222 = true := Span.join span1_01 span1_2 rfl rfl
theorem span1_03 : span1.part 0 296 = true := Span.join span1_02 span1_3 rfl rfl
theorem span1_clear : span1.part 0 span1.count = true := Span.join span1_03 span1_4 rfl rfl
theorem span2_0 : span2.part 0 37 = true := by decide +kernel
theorem span2_1 : span2.part 37 37 = true := by decide +kernel
theorem span2_2 : span2.part 74 37 = true := by decide +kernel
theorem span2_3 : span2.part 111 37 = true := by decide +kernel
theorem span2_4 : span2.part 148 38 = true := by decide +kernel
theorem span2_01 : span2.part 0 74 = true := Span.join span2_0 span2_1 rfl rfl
theorem span2_02 : span2.part 0 111 = true := Span.join span2_01 span2_2 rfl rfl
theorem span2_03 : span2.part 0 148 = true := Span.join span2_02 span2_3 rfl rfl
theorem span2_clear : span2.part 0 span2.count = true := Span.join span2_03 span2_4 rfl rfl
theorem span3_0 : span3.part 0 23 = true := by decide +kernel
theorem span3_1 : span3.part 23 23 = true := by decide +kernel
theorem span3_2 : span3.part 46 23 = true := by decide +kernel
theorem span3_3 : span3.part 69 24 = true := by decide +kernel
theorem span3_01 : span3.part 0 46 = true := Span.join span3_0 span3_1 rfl rfl
theorem span3_02 : span3.part 0 69 = true := Span.join span3_01 span3_2 rfl rfl
theorem span3_clear : span3.part 0 span3.count = true := Span.join span3_02 span3_3 rfl rfl
theorem span4_0 : span4.part 0 15 = true := by decide +kernel
theorem span4_1 : span4.part 15 16 = true := by decide +kernel
theorem span4_2 : span4.part 31 16 = true := by decide +kernel
theorem span4_01 : span4.part 0 31 = true := Span.join span4_0 span4_1 rfl rfl
theorem span4_clear : span4.part 0 span4.count = true := Span.join span4_01 span4_2 rfl rfl

end AsIf.Laplace
