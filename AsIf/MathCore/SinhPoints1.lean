import AsIf.MathCore.SinhRuns
import AsIf.MathCore.SinhMain

/-! The inputs that the sweeps of `sinhf` skip, part 1: each is computed on its own. -/

namespace AsIf.Sinh
open Hyp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem patch0_points : patch0.points 2 hardWords fast 0 patch0.skip.length = true := by decide +kernel
theorem patch1_points : patch1.points 2 hardWords fast 0 patch1.skip.length = true := by decide +kernel
theorem patch2_points : patch2.points 2 hardWords fast 0 patch2.skip.length = true := by decide +kernel
theorem patch3_points : patch3.points 2 hardWords fast 0 patch3.skip.length = true := by decide +kernel
theorem patch4_points : patch4.points 2 hardWords fast 0 patch4.skip.length = true := by decide +kernel
theorem patch5_points : patch5.points 2 hardWords fast 0 patch5.skip.length = true := by decide +kernel
theorem patch6_points : patch6.points 2 hardWords fast 0 patch6.skip.length = true := by decide +kernel
theorem patch7_points : patch7.points 2 hardWords fast 0 patch7.skip.length = true := by decide +kernel
theorem patch8_points : patch8.points 2 hardWords fast 0 patch8.skip.length = true := by decide +kernel
theorem patch9_points : patch9.points 2 hardWords fast 0 patch9.skip.length = true := by decide +kernel
theorem patch10_points : patch10.points 2 hardWords fast 0 patch10.skip.length = true := by decide +kernel
theorem patch11_points : patch11.points 2 hardWords fast 0 patch11.skip.length = true := by decide +kernel
theorem patch12_points : patch12.points 2 hardWords fast 0 patch12.skip.length = true := by decide +kernel
theorem patch13_points : patch13.points 2 hardWords fast 0 patch13.skip.length = true := by decide +kernel
theorem patch14_points : patch14.points 2 hardWords fast 0 patch14.skip.length = true := by decide +kernel
theorem patch15_points : patch15.points 2 hardWords fast 0 patch15.skip.length = true := by decide +kernel
theorem patch16_points : patch16.points 2 hardWords fast 0 patch16.skip.length = true := by decide +kernel
theorem patch17_points : patch17.points 2 hardWords fast 0 patch17.skip.length = true := by decide +kernel
theorem patch18_points : patch18.points 2 hardWords fast 0 patch18.skip.length = true := by decide +kernel
theorem span0_points : span0.points 2 hardWords fast 0 span0.skip.length = true := by decide +kernel
theorem span1_points : span1.points 2 hardWords fast 0 span1.skip.length = true := by decide +kernel
theorem span2_points_0 : span2.points 2 hardWords fast 0 30 = true := by decide +kernel
theorem span2_points_1 : span2.points 2 hardWords fast 30 30 = true := by decide +kernel
theorem span2_points : span2.points 2 hardWords fast 0 span2.skip.length = true :=
  pointRange_join span2_points_0 span2_points_1 rfl rfl
theorem span3_points : span3.points 2 hardWords fast 0 span3.skip.length = true := by decide +kernel
theorem span4_points : span4.points 2 hardWords fast 0 span4.skip.length = true := by decide +kernel
theorem span5_points : span5.points 2 hardWords fast 0 span5.skip.length = true := by decide +kernel
theorem span6_points : span6.points 2 hardWords fast 0 span6.skip.length = true := by decide +kernel
theorem span7_points : span7.points 2 hardWords fast 0 span7.skip.length = true := by decide +kernel
theorem span8_points : span8.points 2 hardWords fast 0 span8.skip.length = true := by decide +kernel
theorem span9_points : span9.points 2 hardWords fast 0 span9.skip.length = true := by decide +kernel
theorem span10_points : span10.points 2 hardWords fast 0 span10.skip.length = true := by decide +kernel
theorem span11_points : span11.points 2 hardWords fast 0 span11.skip.length = true := by decide +kernel
theorem span12_points : span12.points 2 hardWords fast 0 span12.skip.length = true := by decide +kernel
theorem span13_points : span13.points 2 hardWords fast 0 span13.skip.length = true := by decide +kernel
theorem span14_points : span14.points 2 hardWords fast 0 span14.skip.length = true := by decide +kernel
theorem span15_points : span15.points 2 hardWords fast 0 span15.skip.length = true := by decide +kernel
theorem span16_points : span16.points 2 hardWords fast 0 span16.skip.length = true := by decide +kernel
theorem span17_points : span17.points 2 hardWords fast 0 span17.skip.length = true := by decide +kernel
theorem span18_points : span18.points 2 hardWords fast 0 span18.skip.length = true := by decide +kernel
theorem span19_points : span19.points 2 hardWords fast 0 span19.skip.length = true := by decide +kernel
theorem span20_points : span20.points 2 hardWords fast 0 span20.skip.length = true := by decide +kernel
theorem span21_points : span21.points 2 hardWords fast 0 span21.skip.length = true := by decide +kernel
theorem span22_points : span22.points 2 hardWords fast 0 span22.skip.length = true := by decide +kernel
theorem span23_points : span23.points 2 hardWords fast 0 span23.skip.length = true := by decide +kernel
theorem span24_points : span24.points 2 hardWords fast 0 span24.skip.length = true := by decide +kernel
theorem span25_points : span25.points 2 hardWords fast 0 span25.skip.length = true := by decide +kernel
theorem span26_points : span26.points 2 hardWords fast 0 span26.skip.length = true := by decide +kernel
theorem span27_points : span27.points 2 hardWords fast 0 span27.skip.length = true := by decide +kernel
theorem span28_points : span28.points 2 hardWords fast 0 span28.skip.length = true := by decide +kernel
theorem span29_points : span29.points 2 hardWords fast 0 span29.skip.length = true := by decide +kernel
theorem span30_points : span30.points 2 hardWords fast 0 span30.skip.length = true := by decide +kernel
theorem span31_points : span31.points 2 hardWords fast 0 span31.skip.length = true := by decide +kernel
theorem span32_points : span32.points 2 hardWords fast 0 span32.skip.length = true := by decide +kernel

end AsIf.Sinh
