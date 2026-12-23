import AsIf.MathCore.SinhOverRuns
import AsIf.MathCore.SinhOverMain

/-! The inputs that the sweeps of `sinhOver` skip, part 1: each is computed on its own. -/

namespace AsIf.SinhOver
open AsIf.Quot

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem patch0_points : patch0.points sinhOver hardWords fast 0 patch0.skip.length = true := by decide +kernel
theorem patch0_ok : patch0.ok sinhOver = true := by decide +kernel
theorem patch1_points : patch1.points sinhOver hardWords fast 0 patch1.skip.length = true := by decide +kernel
theorem patch1_ok : patch1.ok sinhOver = true := by decide +kernel
theorem patch2_points : patch2.points sinhOver hardWords fast 0 patch2.skip.length = true := by decide +kernel
theorem patch2_ok : patch2.ok sinhOver = true := by decide +kernel
theorem patch3_points : patch3.points sinhOver hardWords fast 0 patch3.skip.length = true := by decide +kernel
theorem patch3_ok : patch3.ok sinhOver = true := by decide +kernel
theorem patch4_points : patch4.points sinhOver hardWords fast 0 patch4.skip.length = true := by decide +kernel
theorem patch4_ok : patch4.ok sinhOver = true := by decide +kernel
theorem patch5_points : patch5.points sinhOver hardWords fast 0 patch5.skip.length = true := by decide +kernel
theorem patch5_ok : patch5.ok sinhOver = true := by decide +kernel
theorem patch6_points : patch6.points sinhOver hardWords fast 0 patch6.skip.length = true := by decide +kernel
theorem patch6_ok : patch6.ok sinhOver = true := by decide +kernel
theorem patch7_points : patch7.points sinhOver hardWords fast 0 patch7.skip.length = true := by decide +kernel
theorem patch7_ok : patch7.ok sinhOver = true := by decide +kernel
theorem patch8_points : patch8.points sinhOver hardWords fast 0 patch8.skip.length = true := by decide +kernel
theorem patch8_ok : patch8.ok sinhOver = true := by decide +kernel
theorem patch9_points : patch9.points sinhOver hardWords fast 0 patch9.skip.length = true := by decide +kernel
theorem patch9_ok : patch9.ok sinhOver = true := by decide +kernel
theorem patch10_points : patch10.points sinhOver hardWords fast 0 patch10.skip.length = true := by decide +kernel
theorem patch10_ok : patch10.ok sinhOver = true := by decide +kernel
theorem span0_points : span0.points sinhOver hardWords fast 0 span0.skip.length = true := by decide +kernel
theorem span0_ok : span0.ok sinhOver = true := by decide +kernel
theorem span1_points_0 : span1.points sinhOver hardWords fast 0 25 = true := by decide +kernel
theorem span1_points_1 : span1.points sinhOver hardWords fast 25 26 = true := by decide +kernel
theorem span1_points : span1.points sinhOver hardWords fast 0 span1.skip.length = true :=
  pointRange_join span1_points_0 span1_points_1 rfl rfl
theorem span1_ok : span1.ok sinhOver = true := by decide +kernel
theorem span2_points : span2.points sinhOver hardWords fast 0 span2.skip.length = true := by decide +kernel
theorem span2_ok : span2.ok sinhOver = true := by decide +kernel
theorem span3_points : span3.points sinhOver hardWords fast 0 span3.skip.length = true := by decide +kernel
theorem span3_ok : span3.ok sinhOver = true := by decide +kernel
theorem span4_points : span4.points sinhOver hardWords fast 0 span4.skip.length = true := by decide +kernel
theorem span4_ok : span4.ok sinhOver = true := by decide +kernel
theorem span5_points : span5.points sinhOver hardWords fast 0 span5.skip.length = true := by decide +kernel
theorem span5_ok : span5.ok sinhOver = true := by decide +kernel
theorem span6_points : span6.points sinhOver hardWords fast 0 span6.skip.length = true := by decide +kernel
theorem span6_ok : span6.ok sinhOver = true := by decide +kernel
theorem span7_points : span7.points sinhOver hardWords fast 0 span7.skip.length = true := by decide +kernel
theorem span7_ok : span7.ok sinhOver = true := by decide +kernel
theorem span8_points : span8.points sinhOver hardWords fast 0 span8.skip.length = true := by decide +kernel
theorem span8_ok : span8.ok sinhOver = true := by decide +kernel
theorem span9_points : span9.points sinhOver hardWords fast 0 span9.skip.length = true := by decide +kernel
theorem span9_ok : span9.ok sinhOver = true := by decide +kernel
theorem span10_points : span10.points sinhOver hardWords fast 0 span10.skip.length = true := by decide +kernel
theorem span10_ok : span10.ok sinhOver = true := by decide +kernel
theorem span11_points : span11.points sinhOver hardWords fast 0 span11.skip.length = true := by decide +kernel
theorem span11_ok : span11.ok sinhOver = true := by decide +kernel
theorem span12_points : span12.points sinhOver hardWords fast 0 span12.skip.length = true := by decide +kernel
theorem span12_ok : span12.ok sinhOver = true := by decide +kernel
theorem span13_points : span13.points sinhOver hardWords fast 0 span13.skip.length = true := by decide +kernel
theorem span13_ok : span13.ok sinhOver = true := by decide +kernel
theorem span14_points : span14.points sinhOver hardWords fast 0 span14.skip.length = true := by decide +kernel
theorem span14_ok : span14.ok sinhOver = true := by decide +kernel
theorem span15_points : span15.points sinhOver hardWords fast 0 span15.skip.length = true := by decide +kernel
theorem span15_ok : span15.ok sinhOver = true := by decide +kernel
theorem span16_points : span16.points sinhOver hardWords fast 0 span16.skip.length = true := by decide +kernel
theorem span16_ok : span16.ok sinhOver = true := by decide +kernel
theorem span17_points : span17.points sinhOver hardWords fast 0 span17.skip.length = true := by decide +kernel
theorem span17_ok : span17.ok sinhOver = true := by decide +kernel
theorem span18_points : span18.points sinhOver hardWords fast 0 span18.skip.length = true := by decide +kernel
theorem span18_ok : span18.ok sinhOver = true := by decide +kernel
theorem span19_points : span19.points sinhOver hardWords fast 0 span19.skip.length = true := by decide +kernel
theorem span19_ok : span19.ok sinhOver = true := by decide +kernel
theorem span20_points : span20.points sinhOver hardWords fast 0 span20.skip.length = true := by decide +kernel
theorem span20_ok : span20.ok sinhOver = true := by decide +kernel
theorem span21_points : span21.points sinhOver hardWords fast 0 span21.skip.length = true := by decide +kernel
theorem span21_ok : span21.ok sinhOver = true := by decide +kernel

end AsIf.SinhOver
