import AsIf.MathCore.LogndtrRuns
import AsIf.MathCore.LogndtrJob

/-! The inputs that the sweeps of `logndtrf` skip, part 1: each is computed on its own. -/

namespace AsIf.Logndtr
open Sigmoid1 MathCore
open AsIf.Logerfc (Job fallAt lossAt farAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span0_points : span0.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span0.skip.length = true := by decide +kernel
theorem span1_points_0 : span1.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span1_points_1 : span1.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span1_points_2 : span1.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 10 = true := by decide +kernel
theorem span1_points_3 : span1.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 30 10 = true := by decide +kernel
theorem span1_points_upto_1 : span1.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span1_points_0 span1_points_1 rfl rfl
theorem span1_points_upto_2 : span1.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 30 = true :=
  pointRange_join span1_points_upto_1 span1_points_2 rfl rfl
theorem span1_points : span1.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span1.skip.length = true :=
  pointRange_join span1_points_upto_2 span1_points_3 rfl rfl
theorem span2_points_0 : span2.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span2_points_1 : span2.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span2_points_2 : span2.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 10 = true := by decide +kernel
theorem span2_points_3 : span2.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 30 10 = true := by decide +kernel
theorem span2_points_4 : span2.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 40 1 = true := by decide +kernel
theorem span2_points_upto_1 : span2.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span2_points_0 span2_points_1 rfl rfl
theorem span2_points_upto_2 : span2.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 30 = true :=
  pointRange_join span2_points_upto_1 span2_points_2 rfl rfl
theorem span2_points_upto_3 : span2.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 40 = true :=
  pointRange_join span2_points_upto_2 span2_points_3 rfl rfl
theorem span2_points : span2.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span2.skip.length = true :=
  pointRange_join span2_points_upto_3 span2_points_4 rfl rfl
theorem span3_points : span3.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span3.skip.length = true := by decide +kernel
theorem span4_points_0 : span4.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span4_points_1 : span4.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span4_points_2 : span4.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 10 = true := by decide +kernel
theorem span4_points_3 : span4.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 30 10 = true := by decide +kernel
theorem span4_points_upto_1 : span4.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span4_points_0 span4_points_1 rfl rfl
theorem span4_points_upto_2 : span4.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 30 = true :=
  pointRange_join span4_points_upto_1 span4_points_2 rfl rfl
theorem span4_points : span4.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span4.skip.length = true :=
  pointRange_join span4_points_upto_2 span4_points_3 rfl rfl
theorem span5_points_0 : span5.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span5_points_1 : span5.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span5_points : span5.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span5.skip.length = true :=
  pointRange_join span5_points_0 span5_points_1 rfl rfl
theorem span6_points_0 : span6.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span6_points_1 : span6.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span6_points_2 : span6.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 10 = true := by decide +kernel
theorem span6_points_3 : span6.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 30 1 = true := by decide +kernel
theorem span6_points_upto_1 : span6.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span6_points_0 span6_points_1 rfl rfl
theorem span6_points_upto_2 : span6.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 30 = true :=
  pointRange_join span6_points_upto_1 span6_points_2 rfl rfl
theorem span6_points : span6.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span6.skip.length = true :=
  pointRange_join span6_points_upto_2 span6_points_3 rfl rfl
theorem span7_points_0 : span7.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span7_points_1 : span7.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span7_points_2 : span7.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 10 = true := by decide +kernel
theorem span7_points_3 : span7.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 30 5 = true := by decide +kernel
theorem span7_points_upto_1 : span7.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span7_points_0 span7_points_1 rfl rfl
theorem span7_points_upto_2 : span7.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 30 = true :=
  pointRange_join span7_points_upto_1 span7_points_2 rfl rfl
theorem span7_points : span7.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span7.skip.length = true :=
  pointRange_join span7_points_upto_2 span7_points_3 rfl rfl
theorem span8_points_0 : span8.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span8_points_1 : span8.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span8_points_2 : span8.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 10 = true := by decide +kernel
theorem span8_points_3 : span8.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 30 3 = true := by decide +kernel
theorem span8_points_upto_1 : span8.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span8_points_0 span8_points_1 rfl rfl
theorem span8_points_upto_2 : span8.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 30 = true :=
  pointRange_join span8_points_upto_1 span8_points_2 rfl rfl
theorem span8_points : span8.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span8.skip.length = true :=
  pointRange_join span8_points_upto_2 span8_points_3 rfl rfl
theorem span9_points_0 : span9.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span9_points_1 : span9.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span9_points_2 : span9.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 10 = true := by decide +kernel
theorem span9_points_3 : span9.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 30 2 = true := by decide +kernel
theorem span9_points_upto_1 : span9.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span9_points_0 span9_points_1 rfl rfl
theorem span9_points_upto_2 : span9.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 30 = true :=
  pointRange_join span9_points_upto_1 span9_points_2 rfl rfl
theorem span9_points : span9.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span9.skip.length = true :=
  pointRange_join span9_points_upto_2 span9_points_3 rfl rfl
theorem span10_points_0 : span10.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span10_points_1 : span10.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span10_points_2 : span10.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 10 = true := by decide +kernel
theorem span10_points_3 : span10.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 30 1 = true := by decide +kernel
theorem span10_points_upto_1 : span10.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span10_points_0 span10_points_1 rfl rfl
theorem span10_points_upto_2 : span10.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 30 = true :=
  pointRange_join span10_points_upto_1 span10_points_2 rfl rfl
theorem span10_points : span10.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span10.skip.length = true :=
  pointRange_join span10_points_upto_2 span10_points_3 rfl rfl
theorem span11_points_0 : span11.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span11_points_1 : span11.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span11_points_2 : span11.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 5 = true := by decide +kernel
theorem span11_points_upto_1 : span11.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span11_points_0 span11_points_1 rfl rfl
theorem span11_points : span11.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span11.skip.length = true :=
  pointRange_join span11_points_upto_1 span11_points_2 rfl rfl
theorem span12_points_0 : span12.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span12_points_1 : span12.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span12_points_2 : span12.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 8 = true := by decide +kernel
theorem span12_points_upto_1 : span12.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span12_points_0 span12_points_1 rfl rfl
theorem span12_points : span12.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span12.skip.length = true :=
  pointRange_join span12_points_upto_1 span12_points_2 rfl rfl
theorem span13_points_0 : span13.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span13_points_1 : span13.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span13_points_2 : span13.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 6 = true := by decide +kernel
theorem span13_points_upto_1 : span13.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span13_points_0 span13_points_1 rfl rfl
theorem span13_points : span13.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span13.skip.length = true :=
  pointRange_join span13_points_upto_1 span13_points_2 rfl rfl
theorem span14_points_0 : span14.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span14_points_1 : span14.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span14_points_2 : span14.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 10 = true := by decide +kernel
theorem span14_points_3 : span14.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 30 5 = true := by decide +kernel
theorem span14_points_upto_1 : span14.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span14_points_0 span14_points_1 rfl rfl
theorem span14_points_upto_2 : span14.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 30 = true :=
  pointRange_join span14_points_upto_1 span14_points_2 rfl rfl
theorem span14_points : span14.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span14.skip.length = true :=
  pointRange_join span14_points_upto_2 span14_points_3 rfl rfl
theorem span15_points_0 : span15.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span15_points_1 : span15.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span15_points_2 : span15.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 10 = true := by decide +kernel
theorem span15_points_3 : span15.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 30 8 = true := by decide +kernel
theorem span15_points_upto_1 : span15.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span15_points_0 span15_points_1 rfl rfl
theorem span15_points_upto_2 : span15.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 30 = true :=
  pointRange_join span15_points_upto_1 span15_points_2 rfl rfl
theorem span15_points : span15.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span15.skip.length = true :=
  pointRange_join span15_points_upto_2 span15_points_3 rfl rfl
theorem span16_points_0 : span16.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span16_points_1 : span16.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span16_points_2 : span16.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 2 = true := by decide +kernel
theorem span16_points_upto_1 : span16.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span16_points_0 span16_points_1 rfl rfl
theorem span16_points : span16.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span16.skip.length = true :=
  pointRange_join span16_points_upto_1 span16_points_2 rfl rfl
theorem span17_points_0 : span17.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span17_points_1 : span17.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span17_points_2 : span17.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 10 = true := by decide +kernel
theorem span17_points_3 : span17.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 30 7 = true := by decide +kernel
theorem span17_points_upto_1 : span17.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span17_points_0 span17_points_1 rfl rfl
theorem span17_points_upto_2 : span17.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 30 = true :=
  pointRange_join span17_points_upto_1 span17_points_2 rfl rfl
theorem span17_points : span17.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span17.skip.length = true :=
  pointRange_join span17_points_upto_2 span17_points_3 rfl rfl
theorem span18_points_0 : span18.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span18_points_1 : span18.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span18_points_2 : span18.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 4 = true := by decide +kernel
theorem span18_points_upto_1 : span18.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span18_points_0 span18_points_1 rfl rfl
theorem span18_points : span18.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span18.skip.length = true :=
  pointRange_join span18_points_upto_1 span18_points_2 rfl rfl
theorem span19_points_0 : span19.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span19_points_1 : span19.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span19_points_2 : span19.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 10 = true := by decide +kernel
theorem span19_points_3 : span19.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 30 5 = true := by decide +kernel
theorem span19_points_upto_1 : span19.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span19_points_0 span19_points_1 rfl rfl
theorem span19_points_upto_2 : span19.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 30 = true :=
  pointRange_join span19_points_upto_1 span19_points_2 rfl rfl
theorem span19_points : span19.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span19.skip.length = true :=
  pointRange_join span19_points_upto_2 span19_points_3 rfl rfl
theorem span20_points_0 : span20.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span20_points_1 : span20.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span20_points_2 : span20.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 10 = true := by decide +kernel
theorem span20_points_3 : span20.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 30 3 = true := by decide +kernel
theorem span20_points_upto_1 : span20.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span20_points_0 span20_points_1 rfl rfl
theorem span20_points_upto_2 : span20.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 30 = true :=
  pointRange_join span20_points_upto_1 span20_points_2 rfl rfl
theorem span20_points : span20.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span20.skip.length = true :=
  pointRange_join span20_points_upto_2 span20_points_3 rfl rfl
theorem span21_points_0 : span21.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span21_points_1 : span21.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span21_points_2 : span21.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 10 = true := by decide +kernel
theorem span21_points_3 : span21.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 30 1 = true := by decide +kernel
theorem span21_points_upto_1 : span21.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span21_points_0 span21_points_1 rfl rfl
theorem span21_points_upto_2 : span21.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 30 = true :=
  pointRange_join span21_points_upto_1 span21_points_2 rfl rfl
theorem span21_points : span21.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span21.skip.length = true :=
  pointRange_join span21_points_upto_2 span21_points_3 rfl rfl
theorem span22_points_0 : span22.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span22_points_1 : span22.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 4 = true := by decide +kernel
theorem span22_points : span22.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span22.skip.length = true :=
  pointRange_join span22_points_0 span22_points_1 rfl rfl
theorem span23_points_0 : span23.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span23_points_1 : span23.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 2 = true := by decide +kernel
theorem span23_points : span23.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span23.skip.length = true :=
  pointRange_join span23_points_0 span23_points_1 rfl rfl
theorem span24_points_0 : span24.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span24_points_1 : span24.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 3 = true := by decide +kernel
theorem span24_points : span24.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span24.skip.length = true :=
  pointRange_join span24_points_0 span24_points_1 rfl rfl
theorem span25_points_0 : span25.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span25_points_1 : span25.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 5 = true := by decide +kernel
theorem span25_points : span25.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span25.skip.length = true :=
  pointRange_join span25_points_0 span25_points_1 rfl rfl
theorem span26_points_0 : span26.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span26_points_1 : span26.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 9 = true := by decide +kernel
theorem span26_points : span26.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span26.skip.length = true :=
  pointRange_join span26_points_0 span26_points_1 rfl rfl
theorem span27_points_0 : span27.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span27_points_1 : span27.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 9 = true := by decide +kernel
theorem span27_points : span27.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span27.skip.length = true :=
  pointRange_join span27_points_0 span27_points_1 rfl rfl
theorem span28_points_0 : span28.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span28_points_1 : span28.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 1 = true := by decide +kernel
theorem span28_points : span28.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span28.skip.length = true :=
  pointRange_join span28_points_0 span28_points_1 rfl rfl
theorem span29_points_0 : span29.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 10 = true := by decide +kernel
theorem span29_points_1 : span29.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 10 10 = true := by decide +kernel
theorem span29_points_2 : span29.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 20 1 = true := by decide +kernel
theorem span29_points_upto_1 : span29.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 20 = true :=
  pointRange_join span29_points_0 span29_points_1 rfl rfl
theorem span29_points : span29.points (lossAt rootInv 1 18) [] (codeF 2 false 0) 0 span29.skip.length = true :=
  pointRange_join span29_points_upto_1 span29_points_2 rfl rfl

end AsIf.Logndtr
