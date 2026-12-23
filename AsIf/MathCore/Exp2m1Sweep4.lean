import AsIf.MathCore.Exp2m1Runs

/-! Sweeps of `exp2m1f`, part 4. A theorem covers one binade at most, so that its numbers stay small. -/

namespace AsIf.Exp2m1
open Power

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem patch114_clear : patch114.swept = true := by decide +kernel
theorem patch115_clear : patch115.swept = true := by decide +kernel
theorem patch116_clear : patch116.swept = true := by decide +kernel
theorem patch117_clear : patch117.swept = true := by decide +kernel
theorem patch118_clear : patch118.swept = true := by decide +kernel
theorem patch119_clear : patch119.swept = true := by decide +kernel
theorem patch120_clear : patch120.swept = true := by decide +kernel
theorem patch121_clear : patch121.swept = true := by decide +kernel
theorem patch122_clear : patch122.swept = true := by decide +kernel
theorem patch123_clear : patch123.swept = true := by decide +kernel
theorem patch124_clear : patch124.swept = true := by decide +kernel
theorem patch125_clear : patch125.swept = true := by decide +kernel
theorem patch126_clear : patch126.swept = true := by decide +kernel
theorem patch127_clear : patch127.swept = true := by decide +kernel
theorem patch128_clear : patch128.swept = true := by decide +kernel
theorem patch129_clear : patch129.swept = true := by decide +kernel
theorem patch130_clear : patch130.swept = true := by decide +kernel
theorem patch131_clear : patch131.swept = true := by decide +kernel
theorem patch132_clear : patch132.swept = true := by decide +kernel
theorem patch133_clear : patch133.swept = true := by decide +kernel
theorem patch134_clear : patch134.swept = true := by decide +kernel
theorem patch135_clear : patch135.swept = true := by decide +kernel
theorem span0_clear : span0.part 0 span0.count = true := by decide +kernel
theorem span1_clear : span1.part 0 span1.count = true := by decide +kernel
theorem span2_clear : span2.part 0 span2.count = true := by decide +kernel
theorem span3_clear : span3.part 0 span3.count = true := by decide +kernel
theorem span4_clear : span4.part 0 span4.count = true := by decide +kernel
theorem span5_clear : span5.part 0 span5.count = true := by decide +kernel
theorem span6_clear : span6.part 0 span6.count = true := by decide +kernel
theorem span7_clear : span7.part 0 span7.count = true := by decide +kernel
theorem span8_0 : span8.part 0 9 = true := by decide +kernel
theorem span8_1 : span8.part 9 10 = true := by decide +kernel
theorem span8_clear : span8.part 0 span8.count = true := Span.join span8_0 span8_1 rfl rfl
theorem span9_0 : span9.part 0 7 = true := by decide +kernel
theorem span9_1 : span9.part 7 7 = true := by decide +kernel
theorem span9_clear : span9.part 0 span9.count = true := Span.join span9_0 span9_1 rfl rfl
theorem span10_clear : span10.part 0 span10.count = true := by decide +kernel
theorem span11_0 : span11.part 0 10 = true := by decide +kernel
theorem span11_1 : span11.part 10 11 = true := by decide +kernel
theorem span11_2 : span11.part 21 11 = true := by decide +kernel
theorem span11_01 : span11.part 0 21 = true := Span.join span11_0 span11_1 rfl rfl
theorem span11_clear : span11.part 0 span11.count = true := Span.join span11_01 span11_2 rfl rfl
theorem span12_clear : span12.part 0 span12.count = true := by decide +kernel
theorem span13_0 : span13.part 0 14 = true := by decide +kernel
theorem span13_1 : span13.part 14 14 = true := by decide +kernel
theorem span13_clear : span13.part 0 span13.count = true := Span.join span13_0 span13_1 rfl rfl
theorem span14_0 : span14.part 0 13 = true := by decide +kernel
theorem span14_1 : span14.part 13 14 = true := by decide +kernel
theorem span14_clear : span14.part 0 span14.count = true := Span.join span14_0 span14_1 rfl rfl
theorem span15_0 : span15.part 0 16 = true := by decide +kernel
theorem span15_1 : span15.part 16 16 = true := by decide +kernel
theorem span15_2 : span15.part 32 16 = true := by decide +kernel
theorem span15_3 : span15.part 48 16 = true := by decide +kernel
theorem span15_01 : span15.part 0 32 = true := Span.join span15_0 span15_1 rfl rfl
theorem span15_02 : span15.part 0 48 = true := Span.join span15_01 span15_2 rfl rfl
theorem span15_clear : span15.part 0 span15.count = true := Span.join span15_02 span15_3 rfl rfl
theorem span16_clear : span16.part 0 span16.count = true := by decide +kernel
theorem span17_0 : span17.part 0 16 = true := by decide +kernel
theorem span17_1 : span17.part 16 16 = true := by decide +kernel
theorem span17_clear : span17.part 0 span17.count = true := Span.join span17_0 span17_1 rfl rfl
theorem span18_0 : span18.part 0 16 = true := by decide +kernel
theorem span18_1 : span18.part 16 16 = true := by decide +kernel
theorem span18_clear : span18.part 0 span18.count = true := Span.join span18_0 span18_1 rfl rfl
theorem span19_0 : span19.part 0 16 = true := by decide +kernel
theorem span19_1 : span19.part 16 17 = true := by decide +kernel
theorem span19_clear : span19.part 0 span19.count = true := Span.join span19_0 span19_1 rfl rfl
theorem span20_0 : span20.part 0 16 = true := by decide +kernel
theorem span20_1 : span20.part 16 16 = true := by decide +kernel
theorem span20_clear : span20.part 0 span20.count = true := Span.join span20_0 span20_1 rfl rfl

end AsIf.Exp2m1
