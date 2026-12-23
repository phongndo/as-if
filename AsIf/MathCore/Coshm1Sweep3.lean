import AsIf.MathCore.Coshm1Runs

/-! Sweeps of `coshm1f`, part 3. The parts keep the numbers of a theorem small. -/

namespace AsIf.Coshm1
open Hyp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span4_clear : span4.part 0 span4.count = true := by decide +kernel
theorem span5_clear : span5.part 0 span5.count = true := by decide +kernel
theorem span6_clear : span6.part 0 span6.count = true := by decide +kernel
theorem span7_clear_0 : span7.part 0 11 = true := by decide +kernel
theorem span7_clear_1 : span7.part 11 11 = true := by decide +kernel
theorem span7_clear : span7.part 0 span7.count = true :=
  Span.join span7_clear_0 span7_clear_1 rfl rfl
theorem span8_clear : span8.part 0 span8.count = true := by decide +kernel
theorem span9_clear : span9.part 0 span9.count = true := by decide +kernel
theorem span10_clear_0 : span10.part 0 14 = true := by decide +kernel
theorem span10_clear_1 : span10.part 14 15 = true := by decide +kernel
theorem span10_clear : span10.part 0 span10.count = true :=
  Span.join span10_clear_0 span10_clear_1 rfl rfl
theorem span11_clear_0 : span11.part 0 15 = true := by decide +kernel
theorem span11_clear_1 : span11.part 15 15 = true := by decide +kernel
theorem span11_clear : span11.part 0 span11.count = true :=
  Span.join span11_clear_0 span11_clear_1 rfl rfl
theorem span12_clear : span12.part 0 span12.count = true := by decide +kernel
theorem span13_clear : span13.part 0 span13.count = true := by decide +kernel
theorem span14_clear : span14.part 0 span14.count = true := by decide +kernel
theorem span15_clear : span15.part 0 span15.count = true := by decide +kernel
theorem span16_clear : span16.part 0 span16.count = true := by decide +kernel
theorem span17_clear : span17.part 0 span17.count = true := by decide +kernel
theorem span18_clear : span18.part 0 span18.count = true := by decide +kernel
theorem span19_clear : span19.part 0 span19.count = true := by decide +kernel
theorem span20_clear : span20.part 0 span20.count = true := by decide +kernel
theorem span21_clear_0 : span21.part 0 16 = true := by decide +kernel
theorem span21_clear_1 : span21.part 16 17 = true := by decide +kernel
theorem span21_clear : span21.part 0 span21.count = true :=
  Span.join span21_clear_0 span21_clear_1 rfl rfl
theorem span22_clear_0 : span22.part 0 16 = true := by decide +kernel
theorem span22_clear_1 : span22.part 16 17 = true := by decide +kernel
theorem span22_clear : span22.part 0 span22.count = true :=
  Span.join span22_clear_0 span22_clear_1 rfl rfl
theorem span23_clear_0 : span23.part 0 16 = true := by decide +kernel
theorem span23_clear_1 : span23.part 16 17 = true := by decide +kernel
theorem span23_clear : span23.part 0 span23.count = true :=
  Span.join span23_clear_0 span23_clear_1 rfl rfl
theorem span24_clear_0 : span24.part 0 16 = true := by decide +kernel
theorem span24_clear_1 : span24.part 16 17 = true := by decide +kernel
theorem span24_clear : span24.part 0 span24.count = true :=
  Span.join span24_clear_0 span24_clear_1 rfl rfl
theorem span25_clear_0 : span25.part 0 16 = true := by decide +kernel
theorem span25_clear_1 : span25.part 16 17 = true := by decide +kernel
theorem span25_clear : span25.part 0 span25.count = true :=
  Span.join span25_clear_0 span25_clear_1 rfl rfl
theorem span26_clear_0 : span26.part 0 16 = true := by decide +kernel
theorem span26_clear_1 : span26.part 16 17 = true := by decide +kernel
theorem span26_clear : span26.part 0 span26.count = true :=
  Span.join span26_clear_0 span26_clear_1 rfl rfl
theorem span27_clear_0 : span27.part 0 16 = true := by decide +kernel
theorem span27_clear_1 : span27.part 16 17 = true := by decide +kernel
theorem span27_clear : span27.part 0 span27.count = true :=
  Span.join span27_clear_0 span27_clear_1 rfl rfl
theorem span28_clear_0 : span28.part 0 16 = true := by decide +kernel
theorem span28_clear_1 : span28.part 16 17 = true := by decide +kernel
theorem span28_clear : span28.part 0 span28.count = true :=
  Span.join span28_clear_0 span28_clear_1 rfl rfl
theorem span29_clear_0 : span29.part 0 16 = true := by decide +kernel
theorem span29_clear_1 : span29.part 16 17 = true := by decide +kernel
theorem span29_clear : span29.part 0 span29.count = true :=
  Span.join span29_clear_0 span29_clear_1 rfl rfl
theorem span30_clear_0 : span30.part 0 16 = true := by decide +kernel
theorem span30_clear_1 : span30.part 16 17 = true := by decide +kernel
theorem span30_clear : span30.part 0 span30.count = true :=
  Span.join span30_clear_0 span30_clear_1 rfl rfl
theorem span31_clear_0 : span31.part 0 16 = true := by decide +kernel
theorem span31_clear_1 : span31.part 16 16 = true := by decide +kernel
theorem span31_clear : span31.part 0 span31.count = true :=
  Span.join span31_clear_0 span31_clear_1 rfl rfl
theorem span32_clear : span32.part 0 span32.count = true := by decide +kernel
theorem span33_clear : span33.part 0 span33.count = true := by decide +kernel
theorem span34_clear : span34.part 0 span34.count = true := by decide +kernel
theorem span35_clear : span35.part 0 span35.count = true := by decide +kernel
theorem span36_clear : span36.part 0 span36.count = true := by decide +kernel
theorem span37_clear : span37.part 0 span37.count = true := by decide +kernel
theorem span38_clear : span38.part 0 span38.count = true := by decide +kernel
theorem span39_clear : span39.part 0 span39.count = true := by decide +kernel
theorem span40_clear : span40.part 0 span40.count = true := by decide +kernel
theorem span41_clear : span41.part 0 span41.count = true := by decide +kernel
theorem span42_clear : span42.part 0 span42.count = true := by decide +kernel
theorem span43_clear : span43.part 0 span43.count = true := by decide +kernel
theorem span44_clear : span44.part 0 span44.count = true := by decide +kernel
theorem span45_clear : span45.part 0 span45.count = true := by decide +kernel
theorem span46_clear : span46.part 0 span46.count = true := by decide +kernel
theorem span47_clear : span47.part 0 span47.count = true := by decide +kernel
theorem span48_clear : span48.part 0 span48.count = true := by decide +kernel
theorem span49_clear : span49.part 0 span49.count = true := by decide +kernel
theorem span50_clear : span50.part 0 span50.count = true := by decide +kernel
theorem span51_clear : span51.part 0 span51.count = true := by decide +kernel
theorem span52_clear : span52.part 0 span52.count = true := by decide +kernel
theorem span53_clear : span53.part 0 span53.count = true := by decide +kernel

end AsIf.Coshm1
