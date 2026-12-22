import AsIf.MathCore.Expm1Runs

/-! Sweeps of `expm1f`, part 3. A theorem covers one binade at most, so that its numbers stay below 2 GiB. -/

namespace AsIf.Expm1
open Hyp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem patch82_clear : patch82.swept = true := by decide +kernel
theorem patch83_clear : patch83.swept = true := by decide +kernel
theorem patch84_clear : patch84.swept = true := by decide +kernel
theorem patch85_clear : patch85.swept = true := by decide +kernel
theorem patch86_clear : patch86.swept = true := by decide +kernel
theorem patch87_clear : patch87.swept = true := by decide +kernel
theorem patch88_clear : patch88.swept = true := by decide +kernel
theorem patch89_clear : patch89.swept = true := by decide +kernel
theorem span0_clear : span0.part 0 span0.count = true := by decide +kernel
theorem span1_clear : span1.part 0 span1.count = true := by decide +kernel
theorem span2_clear : span2.part 0 span2.count = true := by decide +kernel
theorem span3_clear : span3.part 0 span3.count = true := by decide +kernel
theorem span4_clear : span4.part 0 span4.count = true := by decide +kernel
theorem span5_clear : span5.part 0 span5.count = true := by decide +kernel
theorem span6_clear : span6.part 0 span6.count = true := by decide +kernel
theorem span7_clear : span7.part 0 span7.count = true := by decide +kernel
theorem span8_clear : span8.part 0 span8.count = true := by decide +kernel
theorem span9_0 : span9.part 0 12 = true := by decide +kernel
theorem span9_1 : span9.part 12 13 = true := by decide +kernel
theorem span9_clear : span9.part 0 span9.count = true := Span.join span9_0 span9_1 rfl rfl
theorem span10_0 : span10.part 0 9 = true := by decide +kernel
theorem span10_1 : span10.part 9 10 = true := by decide +kernel
theorem span10_clear : span10.part 0 span10.count = true := Span.join span10_0 span10_1 rfl rfl
theorem span11_0 : span11.part 0 15 = true := by decide +kernel
theorem span11_1 : span11.part 15 16 = true := by decide +kernel
theorem span11_2 : span11.part 31 16 = true := by decide +kernel
theorem span11_01 : span11.part 0 31 = true := Span.join span11_0 span11_1 rfl rfl
theorem span11_clear : span11.part 0 span11.count = true := Span.join span11_01 span11_2 rfl rfl
theorem span12_clear : span12.part 0 span12.count = true := by decide +kernel
theorem span13_0 : span13.part 0 15 = true := by decide +kernel
theorem span13_1 : span13.part 15 15 = true := by decide +kernel
theorem span13_clear : span13.part 0 span13.count = true := Span.join span13_0 span13_1 rfl rfl
theorem span14_0 : span14.part 0 16 = true := by decide +kernel
theorem span14_1 : span14.part 16 16 = true := by decide +kernel
theorem span14_clear : span14.part 0 span14.count = true := Span.join span14_0 span14_1 rfl rfl
theorem span15_0 : span15.part 0 12 = true := by decide +kernel
theorem span15_1 : span15.part 12 12 = true := by decide +kernel
theorem span15_clear : span15.part 0 span15.count = true := Span.join span15_0 span15_1 rfl rfl
theorem span16_0 : span16.part 0 23 = true := by decide +kernel
theorem span16_1 : span16.part 23 23 = true := by decide +kernel
theorem span16_2 : span16.part 46 23 = true := by decide +kernel
theorem span16_3 : span16.part 69 24 = true := by decide +kernel
theorem span16_01 : span16.part 0 46 = true := Span.join span16_0 span16_1 rfl rfl
theorem span16_02 : span16.part 0 69 = true := Span.join span16_01 span16_2 rfl rfl
theorem span16_clear : span16.part 0 span16.count = true := Span.join span16_02 span16_3 rfl rfl
theorem span17_clear : span17.part 0 span17.count = true := by decide +kernel
theorem span18_clear : span18.part 0 span18.count = true := by decide +kernel
theorem span19_clear : span19.part 0 span19.count = true := by decide +kernel
theorem span20_clear : span20.part 0 span20.count = true := by decide +kernel
theorem span21_clear : span21.part 0 span21.count = true := by decide +kernel
theorem span22_clear : span22.part 0 span22.count = true := by decide +kernel
theorem span23_clear : span23.part 0 span23.count = true := by decide +kernel
theorem span24_0 : span24.part 0 37 = true := by decide +kernel
theorem span24_1 : span24.part 37 37 = true := by decide +kernel
theorem span24_2 : span24.part 74 37 = true := by decide +kernel
theorem span24_3 : span24.part 111 37 = true := by decide +kernel
theorem span24_4 : span24.part 148 38 = true := by decide +kernel
theorem span24_01 : span24.part 0 74 = true := Span.join span24_0 span24_1 rfl rfl
theorem span24_02 : span24.part 0 111 = true := Span.join span24_01 span24_2 rfl rfl
theorem span24_03 : span24.part 0 148 = true := Span.join span24_02 span24_3 rfl rfl
theorem span24_clear : span24.part 0 span24.count = true := Span.join span24_03 span24_4 rfl rfl
theorem span25_clear : span25.part 0 span25.count = true := by decide +kernel
theorem span26_clear : span26.part 0 span26.count = true := by decide +kernel
theorem span27_clear : span27.part 0 span27.count = true := by decide +kernel
theorem span28_clear : span28.part 0 span28.count = true := by decide +kernel
theorem span29_clear : span29.part 0 span29.count = true := by decide +kernel
theorem span30_clear : span30.part 0 span30.count = true := by decide +kernel
theorem span31_clear : span31.part 0 span31.count = true := by decide +kernel
theorem span32_clear : span32.part 0 span32.count = true := by decide +kernel
theorem span33_clear : span33.part 0 span33.count = true := by decide +kernel
theorem span34_clear : span34.part 0 span34.count = true := by decide +kernel
theorem span35_clear : span35.part 0 span35.count = true := by decide +kernel
theorem span36_clear : span36.part 0 span36.count = true := by decide +kernel
theorem span37_clear : span37.part 0 span37.count = true := by decide +kernel

end AsIf.Expm1
