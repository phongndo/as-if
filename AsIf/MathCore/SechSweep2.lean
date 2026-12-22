import AsIf.MathCore.SechRuns

/-! Sweeps of `sechf`, part 2. The parts keep the numbers of a theorem small. -/

namespace AsIf.Sech

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span12_clear_0 : span12.part 0 8 = true := by decide +kernel
theorem span12_clear_1 : span12.part 8 8 = true := by decide +kernel
theorem span12_clear_2 : span12.part 16 8 = true := by decide +kernel
theorem span12_clear_01 : span12.part 0 16 = true :=
  Span.join span12_clear_0 span12_clear_1 rfl rfl
theorem span12_clear : span12.part 0 span12.count = true :=
  Span.join span12_clear_01 span12_clear_2 rfl rfl
theorem span13_clear : span13.part 0 span13.count = true := by decide +kernel
theorem span14_clear_0 : span14.part 0 11 = true := by decide +kernel
theorem span14_clear_1 : span14.part 11 11 = true := by decide +kernel
theorem span14_clear_2 : span14.part 22 11 = true := by decide +kernel
theorem span14_clear_01 : span14.part 0 22 = true :=
  Span.join span14_clear_0 span14_clear_1 rfl rfl
theorem span14_clear : span14.part 0 span14.count = true :=
  Span.join span14_clear_01 span14_clear_2 rfl rfl
theorem span15_clear : span15.part 0 span15.count = true := by decide +kernel
theorem span16_clear_0 : span16.part 0 16 = true := by decide +kernel
theorem span16_clear_1 : span16.part 16 17 = true := by decide +kernel
theorem span16_clear : span16.part 0 span16.count = true :=
  Span.join span16_clear_0 span16_clear_1 rfl rfl
theorem span17_clear_0 : span17.part 0 16 = true := by decide +kernel
theorem span17_clear_1 : span17.part 16 17 = true := by decide +kernel
theorem span17_clear : span17.part 0 span17.count = true :=
  Span.join span17_clear_0 span17_clear_1 rfl rfl
theorem span18_clear_0 : span18.part 0 13 = true := by decide +kernel
theorem span18_clear_1 : span18.part 13 13 = true := by decide +kernel
theorem span18_clear : span18.part 0 span18.count = true :=
  Span.join span18_clear_0 span18_clear_1 rfl rfl
theorem span19_clear : span19.part 0 span19.count = true := by decide +kernel
theorem span20_clear : span20.part 0 span20.count = true := by decide +kernel
theorem span21_clear : span21.part 0 span21.count = true := by decide +kernel
theorem span22_clear : span22.part 0 span22.count = true := by decide +kernel
theorem span23_clear : span23.part 0 span23.count = true := by decide +kernel
theorem span24_clear : span24.part 0 span24.count = true := by decide +kernel
theorem span25_clear : span25.part 0 span25.count = true := by decide +kernel
theorem span26_clear : span26.part 0 span26.count = true := by decide +kernel
theorem span27_clear_0 : span27.part 0 16 = true := by decide +kernel
theorem span27_clear_1 : span27.part 16 16 = true := by decide +kernel
theorem span27_clear : span27.part 0 span27.count = true :=
  Span.join span27_clear_0 span27_clear_1 rfl rfl
theorem span28_clear_0 : span28.part 0 16 = true := by decide +kernel
theorem span28_clear_1 : span28.part 16 16 = true := by decide +kernel
theorem span28_clear : span28.part 0 span28.count = true :=
  Span.join span28_clear_0 span28_clear_1 rfl rfl
theorem span29_clear_0 : span29.part 0 16 = true := by decide +kernel
theorem span29_clear_1 : span29.part 16 16 = true := by decide +kernel
theorem span29_clear : span29.part 0 span29.count = true :=
  Span.join span29_clear_0 span29_clear_1 rfl rfl
theorem span30_clear_0 : span30.part 0 16 = true := by decide +kernel
theorem span30_clear_1 : span30.part 16 16 = true := by decide +kernel
theorem span30_clear : span30.part 0 span30.count = true :=
  Span.join span30_clear_0 span30_clear_1 rfl rfl
theorem span31_clear_0 : span31.part 0 16 = true := by decide +kernel
theorem span31_clear_1 : span31.part 16 16 = true := by decide +kernel
theorem span31_clear : span31.part 0 span31.count = true :=
  Span.join span31_clear_0 span31_clear_1 rfl rfl
theorem span32_clear_0 : span32.part 0 16 = true := by decide +kernel
theorem span32_clear_1 : span32.part 16 16 = true := by decide +kernel
theorem span32_clear : span32.part 0 span32.count = true :=
  Span.join span32_clear_0 span32_clear_1 rfl rfl
theorem span33_clear_0 : span33.part 0 16 = true := by decide +kernel
theorem span33_clear_1 : span33.part 16 16 = true := by decide +kernel
theorem span33_clear : span33.part 0 span33.count = true :=
  Span.join span33_clear_0 span33_clear_1 rfl rfl
theorem span34_clear_0 : span34.part 0 16 = true := by decide +kernel
theorem span34_clear_1 : span34.part 16 16 = true := by decide +kernel
theorem span34_clear : span34.part 0 span34.count = true :=
  Span.join span34_clear_0 span34_clear_1 rfl rfl
theorem span35_clear_0 : span35.part 0 16 = true := by decide +kernel
theorem span35_clear_1 : span35.part 16 16 = true := by decide +kernel
theorem span35_clear : span35.part 0 span35.count = true :=
  Span.join span35_clear_0 span35_clear_1 rfl rfl
theorem span36_clear_0 : span36.part 0 16 = true := by decide +kernel
theorem span36_clear_1 : span36.part 16 16 = true := by decide +kernel
theorem span36_clear : span36.part 0 span36.count = true :=
  Span.join span36_clear_0 span36_clear_1 rfl rfl
theorem span37_clear_0 : span37.part 0 16 = true := by decide +kernel
theorem span37_clear_1 : span37.part 16 16 = true := by decide +kernel
theorem span37_clear : span37.part 0 span37.count = true :=
  Span.join span37_clear_0 span37_clear_1 rfl rfl
theorem span38_clear : span38.part 0 span38.count = true := by decide +kernel
theorem span39_clear_0 : span39.part 0 52 = true := by decide +kernel
theorem span39_clear_1 : span39.part 52 53 = true := by decide +kernel
theorem span39_clear_2 : span39.part 105 53 = true := by decide +kernel
theorem span39_clear_3 : span39.part 158 53 = true := by decide +kernel
theorem span39_clear_4 : span39.part 211 53 = true := by decide +kernel
theorem span39_clear_5 : span39.part 264 53 = true := by decide +kernel
theorem span39_clear_6 : span39.part 317 53 = true := by decide +kernel
theorem span39_clear_7 : span39.part 370 52 = true := by decide +kernel
theorem span39_clear_8 : span39.part 422 53 = true := by decide +kernel
theorem span39_clear_9 : span39.part 475 53 = true := by decide +kernel
theorem span39_clear_10 : span39.part 528 53 = true := by decide +kernel
theorem span39_clear_11 : span39.part 581 53 = true := by decide +kernel
theorem span39_clear_12 : span39.part 634 53 = true := by decide +kernel
theorem span39_clear_13 : span39.part 687 53 = true := by decide +kernel
theorem span39_clear_01 : span39.part 0 105 = true :=
  Span.join span39_clear_0 span39_clear_1 rfl rfl
theorem span39_clear_02 : span39.part 0 158 = true :=
  Span.join span39_clear_01 span39_clear_2 rfl rfl
theorem span39_clear_03 : span39.part 0 211 = true :=
  Span.join span39_clear_02 span39_clear_3 rfl rfl
theorem span39_clear_04 : span39.part 0 264 = true :=
  Span.join span39_clear_03 span39_clear_4 rfl rfl
theorem span39_clear_05 : span39.part 0 317 = true :=
  Span.join span39_clear_04 span39_clear_5 rfl rfl
theorem span39_clear_06 : span39.part 0 370 = true :=
  Span.join span39_clear_05 span39_clear_6 rfl rfl
theorem span39_clear_07 : span39.part 0 422 = true :=
  Span.join span39_clear_06 span39_clear_7 rfl rfl
theorem span39_clear_08 : span39.part 0 475 = true :=
  Span.join span39_clear_07 span39_clear_8 rfl rfl
theorem span39_clear_09 : span39.part 0 528 = true :=
  Span.join span39_clear_08 span39_clear_9 rfl rfl
theorem span39_clear_010 : span39.part 0 581 = true :=
  Span.join span39_clear_09 span39_clear_10 rfl rfl
theorem span39_clear_011 : span39.part 0 634 = true :=
  Span.join span39_clear_010 span39_clear_11 rfl rfl
theorem span39_clear_012 : span39.part 0 687 = true :=
  Span.join span39_clear_011 span39_clear_12 rfl rfl
theorem span39_clear : span39.part 0 span39.count = true :=
  Span.join span39_clear_012 span39_clear_13 rfl rfl

end AsIf.Sech
