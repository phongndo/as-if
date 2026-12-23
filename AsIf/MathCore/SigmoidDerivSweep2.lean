import AsIf.MathCore.SigmoidDerivRuns

/-! Sweeps of `(slope 0)`, part 2. The parts keep the numbers of a theorem small. -/

namespace AsIf.SigmoidDeriv
open AsIf.Quot

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span0_clear : span0.part (slope 0) 0 span0.count = true := by decide +kernel
theorem span1_clear : span1.part (slope 0) 0 span1.count = true := by decide +kernel
theorem span2_clear_0 : span2.part (slope 0) 0 12 = true := by decide +kernel
theorem span2_clear_1 : span2.part (slope 0) 12 12 = true := by decide +kernel
theorem span2_clear_2 : span2.part (slope 0) 24 12 = true := by decide +kernel
theorem span2_clear_01 : span2.part (slope 0) 0 24 = true :=
  Lanes.join span2_clear_0 span2_clear_1 rfl rfl
theorem span2_clear : span2.part (slope 0) 0 span2.count = true :=
  Lanes.join span2_clear_01 span2_clear_2 rfl rfl
theorem span3_clear : span3.part (slope 0) 0 span3.count = true := by decide +kernel
theorem span4_clear_0 : span4.part (slope 0) 0 15 = true := by decide +kernel
theorem span4_clear_1 : span4.part (slope 0) 15 15 = true := by decide +kernel
theorem span4_clear : span4.part (slope 0) 0 span4.count = true :=
  Lanes.join span4_clear_0 span4_clear_1 rfl rfl
theorem span5_clear_0 : span5.part (slope 0) 0 18 = true := by decide +kernel
theorem span5_clear_1 : span5.part (slope 0) 18 18 = true := by decide +kernel
theorem span5_clear : span5.part (slope 0) 0 span5.count = true :=
  Lanes.join span5_clear_0 span5_clear_1 rfl rfl
theorem span6_clear_0 : span6.part (slope 0) 0 14 = true := by decide +kernel
theorem span6_clear_1 : span6.part (slope 0) 14 15 = true := by decide +kernel
theorem span6_clear : span6.part (slope 0) 0 span6.count = true :=
  Lanes.join span6_clear_0 span6_clear_1 rfl rfl
theorem span7_clear : span7.part (slope 0) 0 span7.count = true := by decide +kernel
theorem span8_clear : span8.part (slope 0) 0 span8.count = true := by decide +kernel
theorem span9_clear : span9.part (slope 0) 0 span9.count = true := by decide +kernel
theorem span10_clear : span10.part (slope 0) 0 span10.count = true := by decide +kernel
theorem span11_clear : span11.part (slope 0) 0 span11.count = true := by decide +kernel
theorem span12_clear : span12.part (slope 0) 0 span12.count = true := by decide +kernel
theorem span13_clear : span13.part (slope 0) 0 span13.count = true := by decide +kernel
theorem span14_clear : span14.part (slope 0) 0 span14.count = true := by decide +kernel
theorem span15_clear_0 : span15.part (slope 0) 0 16 = true := by decide +kernel
theorem span15_clear_1 : span15.part (slope 0) 16 17 = true := by decide +kernel
theorem span15_clear : span15.part (slope 0) 0 span15.count = true :=
  Lanes.join span15_clear_0 span15_clear_1 rfl rfl
theorem span16_clear_0 : span16.part (slope 0) 0 16 = true := by decide +kernel
theorem span16_clear_1 : span16.part (slope 0) 16 17 = true := by decide +kernel
theorem span16_clear : span16.part (slope 0) 0 span16.count = true :=
  Lanes.join span16_clear_0 span16_clear_1 rfl rfl
theorem span17_clear_0 : span17.part (slope 0) 0 16 = true := by decide +kernel
theorem span17_clear_1 : span17.part (slope 0) 16 17 = true := by decide +kernel
theorem span17_clear : span17.part (slope 0) 0 span17.count = true :=
  Lanes.join span17_clear_0 span17_clear_1 rfl rfl
theorem span18_clear_0 : span18.part (slope 0) 0 16 = true := by decide +kernel
theorem span18_clear_1 : span18.part (slope 0) 16 17 = true := by decide +kernel
theorem span18_clear : span18.part (slope 0) 0 span18.count = true :=
  Lanes.join span18_clear_0 span18_clear_1 rfl rfl
theorem span19_clear_0 : span19.part (slope 0) 0 16 = true := by decide +kernel
theorem span19_clear_1 : span19.part (slope 0) 16 17 = true := by decide +kernel
theorem span19_clear : span19.part (slope 0) 0 span19.count = true :=
  Lanes.join span19_clear_0 span19_clear_1 rfl rfl
theorem span20_clear_0 : span20.part (slope 0) 0 16 = true := by decide +kernel
theorem span20_clear_1 : span20.part (slope 0) 16 17 = true := by decide +kernel
theorem span20_clear : span20.part (slope 0) 0 span20.count = true :=
  Lanes.join span20_clear_0 span20_clear_1 rfl rfl
theorem span21_clear_0 : span21.part (slope 0) 0 16 = true := by decide +kernel
theorem span21_clear_1 : span21.part (slope 0) 16 17 = true := by decide +kernel
theorem span21_clear : span21.part (slope 0) 0 span21.count = true :=
  Lanes.join span21_clear_0 span21_clear_1 rfl rfl
theorem span22_clear_0 : span22.part (slope 0) 0 16 = true := by decide +kernel
theorem span22_clear_1 : span22.part (slope 0) 16 17 = true := by decide +kernel
theorem span22_clear : span22.part (slope 0) 0 span22.count = true :=
  Lanes.join span22_clear_0 span22_clear_1 rfl rfl
theorem span23_clear_0 : span23.part (slope 0) 0 16 = true := by decide +kernel
theorem span23_clear_1 : span23.part (slope 0) 16 17 = true := by decide +kernel
theorem span23_clear : span23.part (slope 0) 0 span23.count = true :=
  Lanes.join span23_clear_0 span23_clear_1 rfl rfl
theorem span24_clear_0 : span24.part (slope 0) 0 16 = true := by decide +kernel
theorem span24_clear_1 : span24.part (slope 0) 16 17 = true := by decide +kernel
theorem span24_clear : span24.part (slope 0) 0 span24.count = true :=
  Lanes.join span24_clear_0 span24_clear_1 rfl rfl
theorem span25_clear_0 : span25.part (slope 0) 0 16 = true := by decide +kernel
theorem span25_clear_1 : span25.part (slope 0) 16 16 = true := by decide +kernel
theorem span25_clear : span25.part (slope 0) 0 span25.count = true :=
  Lanes.join span25_clear_0 span25_clear_1 rfl rfl
theorem span26_clear : span26.part (slope 0) 0 span26.count = true := by decide +kernel
theorem span27_clear : span27.part (slope 0) 0 span27.count = true := by decide +kernel
theorem span28_clear : span28.part (slope 0) 0 span28.count = true := by decide +kernel
theorem span29_clear : span29.part (slope 0) 0 span29.count = true := by decide +kernel
theorem span30_clear : span30.part (slope 0) 0 span30.count = true := by decide +kernel
theorem span31_clear : span31.part (slope 0) 0 span31.count = true := by decide +kernel
theorem span32_clear : span32.part (slope 0) 0 span32.count = true := by decide +kernel
theorem span33_clear : span33.part (slope 0) 0 span33.count = true := by decide +kernel
theorem span34_clear : span34.part (slope 0) 0 span34.count = true := by decide +kernel
theorem span35_clear : span35.part (slope 0) 0 span35.count = true := by decide +kernel
theorem span36_clear : span36.part (slope 0) 0 span36.count = true := by decide +kernel
theorem span37_clear : span37.part (slope 0) 0 span37.count = true := by decide +kernel
theorem span38_clear : span38.part (slope 0) 0 span38.count = true := by decide +kernel
theorem span39_clear : span39.part (slope 0) 0 span39.count = true := by decide +kernel

end AsIf.SigmoidDeriv
