import AsIf.MathCore.SinhRuns

/-! Sweeps of `sinhf`, part 1. A theorem covers one binade at most, so that its numbers stay below 2 GiB. -/

namespace AsIf.Sinh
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
theorem patch10_clear : patch10.swept = true := by decide +kernel
theorem patch11_clear : patch11.swept = true := by decide +kernel
theorem patch12_clear : patch12.swept = true := by decide +kernel
theorem patch13_clear : patch13.swept = true := by decide +kernel
theorem patch14_clear : patch14.swept = true := by decide +kernel
theorem patch15_clear : patch15.swept = true := by decide +kernel
theorem patch16_clear : patch16.swept = true := by decide +kernel
theorem patch17_clear : patch17.swept = true := by decide +kernel
theorem patch18_clear : patch18.swept = true := by decide +kernel
theorem span0_clear : span0.part 0 span0.count = true := by decide +kernel
theorem span1_clear : span1.part 0 span1.count = true := by decide +kernel
theorem span2_clear : span2.part 0 span2.count = true := by decide +kernel
theorem span3_clear : span3.part 0 span3.count = true := by decide +kernel
theorem span4_0 : span4.part 0 10 = true := by decide +kernel
theorem span4_1 : span4.part 10 11 = true := by decide +kernel
theorem span4_clear : span4.part 0 span4.count = true := Span.join span4_0 span4_1 rfl rfl
theorem span5_0 : span5.part 0 13 = true := by decide +kernel
theorem span5_1 : span5.part 13 14 = true := by decide +kernel
theorem span5_clear : span5.part 0 span5.count = true := Span.join span5_0 span5_1 rfl rfl
theorem span6_clear : span6.part 0 span6.count = true := by decide +kernel
theorem span7_0 : span7.part 0 16 = true := by decide +kernel
theorem span7_1 : span7.part 16 17 = true := by decide +kernel
theorem span7_clear : span7.part 0 span7.count = true := Span.join span7_0 span7_1 rfl rfl
theorem span8_0 : span8.part 0 16 = true := by decide +kernel
theorem span8_1 : span8.part 16 17 = true := by decide +kernel
theorem span8_clear : span8.part 0 span8.count = true := Span.join span8_0 span8_1 rfl rfl
theorem span9_0 : span9.part 0 12 = true := by decide +kernel
theorem span9_1 : span9.part 12 13 = true := by decide +kernel
theorem span9_clear : span9.part 0 span9.count = true := Span.join span9_0 span9_1 rfl rfl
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
theorem span31_clear : span31.part 0 span31.count = true := by decide +kernel
theorem span32_clear : span32.part 0 span32.count = true := by decide +kernel

end AsIf.Sinh
