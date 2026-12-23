import AsIf.MathCore.ExprelRuns
import AsIf.MathCore.ExprelMain

/-! The inputs that the sweeps of `exprelf` skip, part 1: each is computed on its own. -/

namespace AsIf.Exprel
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span0_points : span0.points (exprelAt 1 12) hardWords (branchF false) 0 span0.skip.length = true := by decide +kernel
theorem span1_points : span1.points (exprelAt 1 12) hardWords (branchF false) 0 span1.skip.length = true := by decide +kernel
theorem span2_points : span2.points (exprelAt 1 12) hardWords (branchF false) 0 span2.skip.length = true := by decide +kernel
theorem span3_points : span3.points (exprelAt 1 12) hardWords (branchF false) 0 span3.skip.length = true := by decide +kernel
theorem span4_points : span4.points (exprelAt 1 12) hardWords (branchF false) 0 span4.skip.length = true := by decide +kernel
theorem span5_points : span5.points (exprelAt 1 12) hardWords (branchF false) 0 span5.skip.length = true := by decide +kernel
theorem span6_points : span6.points (exprelAt 1 12) hardWords (branchF false) 0 span6.skip.length = true := by decide +kernel
theorem span7_points : span7.points (exprelAt 1 12) hardWords (branchF false) 0 span7.skip.length = true := by decide +kernel
theorem span8_points : span8.points (exprelAt 1 12) hardWords (branchF false) 0 span8.skip.length = true := by decide +kernel
theorem span9_points : span9.points (exprelAt 1 12) hardWords (branchF false) 0 span9.skip.length = true := by decide +kernel
theorem span10_points : span10.points (exprelAt 1 12) hardWords (branchF false) 0 span10.skip.length = true := by decide +kernel
theorem span11_points : span11.points (exprelAt 1 12) hardWords (branchF false) 0 span11.skip.length = true := by decide +kernel
theorem span12_points : span12.points (exprelAt 1 12) hardWords (branchF false) 0 span12.skip.length = true := by decide +kernel
theorem span13_points : span13.points (exprelAt 1 12) hardWords (branchF false) 0 span13.skip.length = true := by decide +kernel
theorem span14_points : span14.points (exprelAt 1 12) hardWords (branchF false) 0 span14.skip.length = true := by decide +kernel
theorem span15_points : span15.points (exprelAt 1 12) hardWords (branchF false) 0 span15.skip.length = true := by decide +kernel
theorem span16_points : span16.points (exprelAt 1 12) hardWords (branchF false) 0 span16.skip.length = true := by decide +kernel
theorem span17_points : span17.points (exprelAt 1 12) hardWords (branchF false) 0 span17.skip.length = true := by decide +kernel
theorem span18_points : span18.points (exprelAt 1 12) hardWords (branchF false) 0 span18.skip.length = true := by decide +kernel
theorem span19_points : span19.points (exprelAt 1 12) hardWords (branchF false) 0 span19.skip.length = true := by decide +kernel
theorem span20_points : span20.points (exprelAt 1 12) hardWords (branchF false) 0 span20.skip.length = true := by decide +kernel
theorem span21_points : span21.points (exprelAt 1 12) hardWords (branchF false) 0 span21.skip.length = true := by decide +kernel
theorem span22_points : span22.points (exprelAt 1 12) hardWords (branchF false) 0 span22.skip.length = true := by decide +kernel
theorem span23_points : span23.points (exprelAt 1 12) hardWords (branchF false) 0 span23.skip.length = true := by decide +kernel
theorem span24_points : span24.points (exprelAt 1 12) hardWords (branchF false) 0 span24.skip.length = true := by decide +kernel
theorem span25_points : span25.points (exprelAt 1 12) hardWords (branchF false) 0 span25.skip.length = true := by decide +kernel
theorem span26_points : span26.points (exprelAt 1 12) hardWords (branchF false) 0 span26.skip.length = true := by decide +kernel
theorem span27_points : span27.points (exprelAt 1 12) hardWords (branchF false) 0 span27.skip.length = true := by decide +kernel
theorem span28_points : span28.points (exprelAt 1 12) hardWords (branchF false) 0 span28.skip.length = true := by decide +kernel
theorem span29_points : span29.points (exprelAt 1 12) hardWords (branchF false) 0 span29.skip.length = true := by decide +kernel
theorem span30_points : span30.points (exprelAt 1 12) hardWords (branchF false) 0 span30.skip.length = true := by decide +kernel
theorem span31_points : span31.points (exprelAt 1 12) hardWords (branchF false) 0 span31.skip.length = true := by decide +kernel
theorem span32_points_0 : span32.points (exprelAt 1 12) hardWords (branchF false) 0 23 = true := by decide +kernel
theorem span32_points_1 : span32.points (exprelAt 1 12) hardWords (branchF false) 23 23 = true := by decide +kernel
theorem span32_points : span32.points (exprelAt 1 12) hardWords (branchF false) 0 span32.skip.length = true :=
  pointRange_join span32_points_0 span32_points_1 rfl rfl
theorem span33_points : span33.points (exprelAt 1 12) hardWords (branchF false) 0 span33.skip.length = true := by decide +kernel

end AsIf.Exprel
