import AsIf.MathCore.SeluRuns

/-! Sweeps of `seluf`, part 4. A theorem covers one binade at most. -/

namespace AsIf.Selu
open Hyp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem patch91_clear : patch91.swept = true := by decide +kernel
theorem span0_clear : span0.part 0 span0.count = true := by decide +kernel
theorem span1_clear : span1.part 0 span1.count = true := by decide +kernel
theorem span2_clear : span2.part 0 span2.count = true := by decide +kernel
theorem span3_clear : span3.part 0 span3.count = true := by decide +kernel
theorem span4_clear : span4.part 0 span4.count = true := by decide +kernel
theorem span5_clear : span5.part 0 span5.count = true := by decide +kernel
theorem span6_clear : span6.part 0 span6.count = true := by decide +kernel
theorem span7_clear : span7.part 0 span7.count = true := by decide +kernel
theorem span8_clear : span8.part 0 span8.count = true := by decide +kernel
theorem span9_clear : span9.part 0 span9.count = true := by decide +kernel
theorem span10_0 : span10.part 0 15 = true := by decide +kernel
theorem span10_1 : span10.part 15 16 = true := by decide +kernel
theorem span10_2 : span10.part 31 16 = true := by decide +kernel
theorem span10_01 : span10.part 0 31 = true := Span.join span10_0 span10_1 rfl rfl
theorem span10_clear : span10.part 0 span10.count = true := Span.join span10_01 span10_2 rfl rfl

end AsIf.Selu
