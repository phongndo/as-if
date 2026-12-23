import AsIf.MathCore.TanhfRuns
import AsIf.MathCore.TanhfMain

/-! The inputs that the sweeps of `tanhKind` skip, part 1: each is computed on its own. -/

namespace AsIf.Tanhf
open AsIf.Quot

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem patch0_points : patch0.points tanhKind hardWords fast 0 patch0.skip.length = true := by decide +kernel
theorem patch0_ok : patch0.ok tanhKind = true := by decide +kernel
theorem patch1_points : patch1.points tanhKind hardWords fast 0 patch1.skip.length = true := by decide +kernel
theorem patch1_ok : patch1.ok tanhKind = true := by decide +kernel
theorem patch2_points : patch2.points tanhKind hardWords fast 0 patch2.skip.length = true := by decide +kernel
theorem patch2_ok : patch2.ok tanhKind = true := by decide +kernel
theorem patch3_points : patch3.points tanhKind hardWords fast 0 patch3.skip.length = true := by decide +kernel
theorem patch3_ok : patch3.ok tanhKind = true := by decide +kernel
theorem patch4_points : patch4.points tanhKind hardWords fast 0 patch4.skip.length = true := by decide +kernel
theorem patch4_ok : patch4.ok tanhKind = true := by decide +kernel
theorem patch5_points : patch5.points tanhKind hardWords fast 0 patch5.skip.length = true := by decide +kernel
theorem patch5_ok : patch5.ok tanhKind = true := by decide +kernel
theorem patch6_points : patch6.points tanhKind hardWords fast 0 patch6.skip.length = true := by decide +kernel
theorem patch6_ok : patch6.ok tanhKind = true := by decide +kernel
theorem patch7_points : patch7.points tanhKind hardWords fast 0 patch7.skip.length = true := by decide +kernel
theorem patch7_ok : patch7.ok tanhKind = true := by decide +kernel
theorem patch8_points : patch8.points tanhKind hardWords fast 0 patch8.skip.length = true := by decide +kernel
theorem patch8_ok : patch8.ok tanhKind = true := by decide +kernel
theorem patch9_points : patch9.points tanhKind hardWords fast 0 patch9.skip.length = true := by decide +kernel
theorem patch9_ok : patch9.ok tanhKind = true := by decide +kernel
theorem patch10_points : patch10.points tanhKind hardWords fast 0 patch10.skip.length = true := by decide +kernel
theorem patch10_ok : patch10.ok tanhKind = true := by decide +kernel
theorem patch11_points : patch11.points tanhKind hardWords fast 0 patch11.skip.length = true := by decide +kernel
theorem patch11_ok : patch11.ok tanhKind = true := by decide +kernel
theorem patch12_points : patch12.points tanhKind hardWords fast 0 patch12.skip.length = true := by decide +kernel
theorem patch12_ok : patch12.ok tanhKind = true := by decide +kernel
theorem patch13_points : patch13.points tanhKind hardWords fast 0 patch13.skip.length = true := by decide +kernel
theorem patch13_ok : patch13.ok tanhKind = true := by decide +kernel
theorem patch14_points : patch14.points tanhKind hardWords fast 0 patch14.skip.length = true := by decide +kernel
theorem patch14_ok : patch14.ok tanhKind = true := by decide +kernel
theorem patch15_points : patch15.points tanhKind hardWords fast 0 patch15.skip.length = true := by decide +kernel
theorem patch15_ok : patch15.ok tanhKind = true := by decide +kernel
theorem patch16_points : patch16.points tanhKind hardWords fast 0 patch16.skip.length = true := by decide +kernel
theorem patch16_ok : patch16.ok tanhKind = true := by decide +kernel
theorem patch17_points : patch17.points tanhKind hardWords fast 0 patch17.skip.length = true := by decide +kernel
theorem patch17_ok : patch17.ok tanhKind = true := by decide +kernel
theorem patch18_points : patch18.points tanhKind hardWords fast 0 patch18.skip.length = true := by decide +kernel
theorem patch18_ok : patch18.ok tanhKind = true := by decide +kernel
theorem patch19_points_0 : patch19.points tanhKind hardWords fast 0 33 = true := by decide +kernel
theorem patch19_points_1 : patch19.points tanhKind hardWords fast 33 33 = true := by decide +kernel
theorem patch19_points : patch19.points tanhKind hardWords fast 0 patch19.skip.length = true :=
  pointRange_join patch19_points_0 patch19_points_1 rfl rfl
theorem patch19_ok : patch19.ok tanhKind = true := by decide +kernel
theorem patch20_points_0 : patch20.points tanhKind hardWords fast 0 24 = true := by decide +kernel
theorem patch20_points_1 : patch20.points tanhKind hardWords fast 24 24 = true := by decide +kernel
theorem patch20_points_2 : patch20.points tanhKind hardWords fast 48 24 = true := by decide +kernel
theorem patch20_points_01 : patch20.points tanhKind hardWords fast 0 48 = true :=
  pointRange_join patch20_points_0 patch20_points_1 rfl rfl
theorem patch20_points : patch20.points tanhKind hardWords fast 0 patch20.skip.length = true :=
  pointRange_join patch20_points_01 patch20_points_2 rfl rfl
theorem patch20_ok : patch20.ok tanhKind = true := by decide +kernel
theorem span0_points : span0.points tanhKind hardWords fast 0 span0.skip.length = true := by decide +kernel
theorem span0_ok : span0.ok tanhKind = true := by decide +kernel

end AsIf.Tanhf
