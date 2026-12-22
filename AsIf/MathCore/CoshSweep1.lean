import AsIf.MathCore.CoshRuns

/-! Sweeps of `coshf`, part 1. A theorem covers one binade at most, so that its numbers stay below 2 GiB. -/

namespace AsIf.Cosh
open Hyp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem patch0_clear : patch0.swept = true := by decide +kernel
theorem patch1_clear : patch1.swept = true := by decide +kernel
theorem patch2_clear : patch2.swept = true := by decide +kernel
theorem patch3_clear : patch3.swept = true := by decide +kernel
theorem patch4_clear : patch4.swept = true := by decide +kernel
theorem patch5_clear : patch5.swept = true := by decide +kernel
theorem patch6_clear : patch6.swept = true := by decide +kernel
theorem patch7_clear : patch7.swept = true := by decide +kernel
theorem patch8_clear : patch8.swept = true := by decide +kernel
theorem patch9_clear : patch9.swept = true := by decide +kernel
theorem span0_0 : span0.part 0 6 = true := by decide +kernel
theorem span0_1 : span0.part 6 7 = true := by decide +kernel
theorem span0_clear : span0.part 0 span0.count = true := Span.join span0_0 span0_1 rfl rfl
theorem span1_clear : span1.part 0 span1.count = true := by decide +kernel
theorem span2_clear : span2.part 0 span2.count = true := by decide +kernel
theorem span3_0 : span3.part 0 11 = true := by decide +kernel
theorem span3_1 : span3.part 11 11 = true := by decide +kernel
theorem span3_2 : span3.part 22 11 = true := by decide +kernel
theorem span3_01 : span3.part 0 22 = true := Span.join span3_0 span3_1 rfl rfl
theorem span3_clear : span3.part 0 span3.count = true := Span.join span3_01 span3_2 rfl rfl
theorem span4_clear : span4.part 0 span4.count = true := by decide +kernel
theorem span5_0 : span5.part 0 16 = true := by decide +kernel
theorem span5_1 : span5.part 16 17 = true := by decide +kernel
theorem span5_clear : span5.part 0 span5.count = true := Span.join span5_0 span5_1 rfl rfl
theorem span6_0 : span6.part 0 16 = true := by decide +kernel
theorem span6_1 : span6.part 16 17 = true := by decide +kernel
theorem span6_clear : span6.part 0 span6.count = true := Span.join span6_0 span6_1 rfl rfl
theorem span7_0 : span7.part 0 13 = true := by decide +kernel
theorem span7_1 : span7.part 13 13 = true := by decide +kernel
theorem span7_clear : span7.part 0 span7.count = true := Span.join span7_0 span7_1 rfl rfl
theorem span8_clear : span8.part 0 span8.count = true := by decide +kernel
theorem span9_clear : span9.part 0 span9.count = true := by decide +kernel
theorem span10_clear : span10.part 0 span10.count = true := by decide +kernel
theorem span11_clear : span11.part 0 span11.count = true := by decide +kernel
theorem span12_clear : span12.part 0 span12.count = true := by decide +kernel
theorem span13_clear : span13.part 0 span13.count = true := by decide +kernel
theorem span14_clear : span14.part 0 span14.count = true := by decide +kernel
theorem span15_clear : span15.part 0 span15.count = true := by decide +kernel
theorem span16_clear : span16.part 0 span16.count = true := by decide +kernel
theorem span17_clear : span17.part 0 span17.count = true := by decide +kernel
theorem span18_clear : span18.part 0 span18.count = true := by decide +kernel
theorem span19_clear : span19.part 0 span19.count = true := by decide +kernel
theorem span20_clear : span20.part 0 span20.count = true := by decide +kernel
theorem span21_clear : span21.part 0 span21.count = true := by decide +kernel
theorem span22_clear : span22.part 0 span22.count = true := by decide +kernel
theorem span23_clear : span23.part 0 span23.count = true := by decide +kernel
theorem span24_clear : span24.part 0 span24.count = true := by decide +kernel
theorem span25_clear : span25.part 0 span25.count = true := by decide +kernel
theorem span26_clear : span26.part 0 span26.count = true := by decide +kernel
theorem span27_clear : span27.part 0 span27.count = true := by decide +kernel
theorem span28_clear : span28.part 0 span28.count = true := by decide +kernel
theorem span29_clear : span29.part 0 span29.count = true := by decide +kernel
theorem span30_clear : span30.part 0 span30.count = true := by decide +kernel

end AsIf.Cosh
