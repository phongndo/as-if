import AsIf.MathCore.TanhOverRuns
import AsIf.MathCore.TanhOverMain

/-! The inputs that the sweeps of `tanhOver` skip, part 1: each is computed on its own. -/

namespace AsIf.TanhOver
open AsIf.Quot

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem patch0_points : patch0.points tanhOver hardWords fast 0 patch0.skip.length = true := by decide +kernel
theorem patch0_ok : patch0.ok tanhOver = true := by decide +kernel
theorem patch1_points : patch1.points tanhOver hardWords fast 0 patch1.skip.length = true := by decide +kernel
theorem patch1_ok : patch1.ok tanhOver = true := by decide +kernel
theorem patch2_points : patch2.points tanhOver hardWords fast 0 patch2.skip.length = true := by decide +kernel
theorem patch2_ok : patch2.ok tanhOver = true := by decide +kernel
theorem patch3_points : patch3.points tanhOver hardWords fast 0 patch3.skip.length = true := by decide +kernel
theorem patch3_ok : patch3.ok tanhOver = true := by decide +kernel
theorem patch4_points : patch4.points tanhOver hardWords fast 0 patch4.skip.length = true := by decide +kernel
theorem patch4_ok : patch4.ok tanhOver = true := by decide +kernel
theorem patch5_points : patch5.points tanhOver hardWords fast 0 patch5.skip.length = true := by decide +kernel
theorem patch5_ok : patch5.ok tanhOver = true := by decide +kernel
theorem patch6_points : patch6.points tanhOver hardWords fast 0 patch6.skip.length = true := by decide +kernel
theorem patch6_ok : patch6.ok tanhOver = true := by decide +kernel
theorem patch7_points : patch7.points tanhOver hardWords fast 0 patch7.skip.length = true := by decide +kernel
theorem patch7_ok : patch7.ok tanhOver = true := by decide +kernel
theorem patch8_points : patch8.points tanhOver hardWords fast 0 patch8.skip.length = true := by decide +kernel
theorem patch8_ok : patch8.ok tanhOver = true := by decide +kernel
theorem patch9_points : patch9.points tanhOver hardWords fast 0 patch9.skip.length = true := by decide +kernel
theorem patch9_ok : patch9.ok tanhOver = true := by decide +kernel
theorem patch10_points_0 : patch10.points tanhOver hardWords fast 0 26 = true := by decide +kernel
theorem patch10_points_1 : patch10.points tanhOver hardWords fast 26 25 = true := by decide +kernel
theorem patch10_points : patch10.points tanhOver hardWords fast 0 patch10.skip.length = true :=
  pointRange_join patch10_points_0 patch10_points_1 rfl rfl
theorem patch10_ok : patch10.ok tanhOver = true := by decide +kernel
theorem patch11_points_0 : patch11.points tanhOver hardWords fast 0 19 = true := by decide +kernel
theorem patch11_points_1 : patch11.points tanhOver hardWords fast 19 19 = true := by decide +kernel
theorem patch11_points : patch11.points tanhOver hardWords fast 0 patch11.skip.length = true :=
  pointRange_join patch11_points_0 patch11_points_1 rfl rfl
theorem patch11_ok : patch11.ok tanhOver = true := by decide +kernel
theorem span0_points_0 : span0.points tanhOver hardWords fast 0 34 = true := by decide +kernel
theorem span0_points_1 : span0.points tanhOver hardWords fast 34 35 = true := by decide +kernel
theorem span0_points_2 : span0.points tanhOver hardWords fast 69 35 = true := by decide +kernel
theorem span0_points_01 : span0.points tanhOver hardWords fast 0 69 = true :=
  pointRange_join span0_points_0 span0_points_1 rfl rfl
theorem span0_points : span0.points tanhOver hardWords fast 0 span0.skip.length = true :=
  pointRange_join span0_points_01 span0_points_2 rfl rfl
theorem span0_ok : span0.ok tanhOver = true := by decide +kernel
theorem span1_points_0 : span1.points tanhOver hardWords fast 0 44 = true := by decide +kernel
theorem span1_points_1 : span1.points tanhOver hardWords fast 44 44 = true := by decide +kernel
theorem span1_points : span1.points tanhOver hardWords fast 0 span1.skip.length = true :=
  pointRange_join span1_points_0 span1_points_1 rfl rfl
theorem span1_ok : span1.ok tanhOver = true := by decide +kernel
theorem span2_points : span2.points tanhOver hardWords fast 0 span2.skip.length = true := by decide +kernel
theorem span2_ok : span2.ok tanhOver = true := by decide +kernel
theorem span3_points : span3.points tanhOver hardWords fast 0 span3.skip.length = true := by decide +kernel
theorem span3_ok : span3.ok tanhOver = true := by decide +kernel
theorem span4_points : span4.points tanhOver hardWords fast 0 span4.skip.length = true := by decide +kernel
theorem span4_ok : span4.ok tanhOver = true := by decide +kernel
theorem span5_points : span5.points tanhOver hardWords fast 0 span5.skip.length = true := by decide +kernel
theorem span5_ok : span5.ok tanhOver = true := by decide +kernel

end AsIf.TanhOver
