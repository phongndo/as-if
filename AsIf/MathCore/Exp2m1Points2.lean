import AsIf.MathCore.Exp2m1Runs
import AsIf.MathCore.Exp2m1Link

/-! The inputs that the sweeps of `exp2m1f` skip, part 2: each is computed on its own. -/

namespace AsIf.Exp2m1
open Power

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span0_points : pointRange checkFar skipWords fast span0.g span0.lo span0.hi span0.skip 0 span0.skip.length = true := by decide +kernel
theorem span1_points_0 : pointRange checkFar skipWords fast span1.g span1.lo span1.hi span1.skip 0 25 = true := by decide +kernel
theorem span1_points_1 : pointRange checkFar skipWords fast span1.g span1.lo span1.hi span1.skip 25 25 = true := by decide +kernel
theorem span1_points : pointRange checkFar skipWords fast span1.g span1.lo span1.hi span1.skip 0 span1.skip.length = true :=
  pointRange_join span1_points_0 span1_points_1 rfl rfl
theorem span2_points_0 : pointRange checkFar skipWords fast span2.g span2.lo span2.hi span2.skip 0 30 = true := by decide +kernel
theorem span2_points_1 : pointRange checkFar skipWords fast span2.g span2.lo span2.hi span2.skip 30 30 = true := by decide +kernel
theorem span2_points : pointRange checkFar skipWords fast span2.g span2.lo span2.hi span2.skip 0 span2.skip.length = true :=
  pointRange_join span2_points_0 span2_points_1 rfl rfl
theorem span3_points : pointRange checkFar skipWords fast span3.g span3.lo span3.hi span3.skip 0 span3.skip.length = true := by decide +kernel
theorem span4_points : pointRange checkFar skipWords fast span4.g span4.lo span4.hi span4.skip 0 span4.skip.length = true := by decide +kernel
theorem span5_points : pointRange checkFar skipWords fast span5.g span5.lo span5.hi span5.skip 0 span5.skip.length = true := by decide +kernel
theorem span6_points : pointRange checkFar skipWords fast span6.g span6.lo span6.hi span6.skip 0 span6.skip.length = true := by decide +kernel
theorem span7_points : pointRange checkFar skipWords fast span7.g span7.lo span7.hi span7.skip 0 span7.skip.length = true := by decide +kernel
theorem span8_points : pointRange checkFar skipWords fast span8.g span8.lo span8.hi span8.skip 0 span8.skip.length = true := by decide +kernel
theorem span9_points : pointRange checkFar skipWords fast span9.g span9.lo span9.hi span9.skip 0 span9.skip.length = true := by decide +kernel
theorem span10_points : pointRange checkFar skipWords fast span10.g span10.lo span10.hi span10.skip 0 span10.skip.length = true := by decide +kernel
theorem span11_points : pointRange checkFar skipWords fast span11.g span11.lo span11.hi span11.skip 0 span11.skip.length = true := by decide +kernel
theorem span12_points : pointRange checkFar skipWords fast span12.g span12.lo span12.hi span12.skip 0 span12.skip.length = true := by decide +kernel
theorem span13_points : pointRange checkFar skipWords fast span13.g span13.lo span13.hi span13.skip 0 span13.skip.length = true := by decide +kernel
theorem span14_points : pointRange checkFar skipWords fast span14.g span14.lo span14.hi span14.skip 0 span14.skip.length = true := by decide +kernel
theorem span15_points : pointRange checkFar skipWords fast span15.g span15.lo span15.hi span15.skip 0 span15.skip.length = true := by decide +kernel
theorem span16_points : pointRange checkFar skipWords fast span16.g span16.lo span16.hi span16.skip 0 span16.skip.length = true := by decide +kernel
theorem span17_points : pointRange checkFar skipWords fast span17.g span17.lo span17.hi span17.skip 0 span17.skip.length = true := by decide +kernel
theorem span18_points : pointRange checkFar skipWords fast span18.g span18.lo span18.hi span18.skip 0 span18.skip.length = true := by decide +kernel
theorem span19_points : pointRange checkFar skipWords fast span19.g span19.lo span19.hi span19.skip 0 span19.skip.length = true := by decide +kernel
theorem span20_points : pointRange checkFar skipWords fast span20.g span20.lo span20.hi span20.skip 0 span20.skip.length = true := by decide +kernel
theorem span21_points : pointRange checkFar skipWords fast span21.g span21.lo span21.hi span21.skip 0 span21.skip.length = true := by decide +kernel
theorem span22_points : pointRange checkFar skipWords fast span22.g span22.lo span22.hi span22.skip 0 span22.skip.length = true := by decide +kernel
theorem span23_points : pointRange checkFar skipWords fast span23.g span23.lo span23.hi span23.skip 0 span23.skip.length = true := by decide +kernel
theorem span24_points : pointRange checkFar skipWords fast span24.g span24.lo span24.hi span24.skip 0 span24.skip.length = true := by decide +kernel
theorem span25_points : pointRange checkFar skipWords fast span25.g span25.lo span25.hi span25.skip 0 span25.skip.length = true := by decide +kernel
theorem span26_points : pointRange checkFar skipWords fast span26.g span26.lo span26.hi span26.skip 0 span26.skip.length = true := by decide +kernel
theorem span27_points : pointRange checkFar skipWords fast span27.g span27.lo span27.hi span27.skip 0 span27.skip.length = true := by decide +kernel
theorem span28_points : pointRange checkFar skipWords fast span28.g span28.lo span28.hi span28.skip 0 span28.skip.length = true := by decide +kernel
theorem span29_points : pointRange checkFar skipWords fast span29.g span29.lo span29.hi span29.skip 0 span29.skip.length = true := by decide +kernel
theorem span30_points : pointRange checkFar skipWords fast span30.g span30.lo span30.hi span30.skip 0 span30.skip.length = true := by decide +kernel
theorem span31_points : pointRange checkFar skipWords fast span31.g span31.lo span31.hi span31.skip 0 span31.skip.length = true := by decide +kernel
theorem span32_points : pointRange checkFar skipWords fast span32.g span32.lo span32.hi span32.skip 0 span32.skip.length = true := by decide +kernel

end AsIf.Exp2m1
