import AsIf.MathCore.SigmoidDerivRuns
import AsIf.MathCore.SigmoidDerivMain

/-! The inputs that the sweeps of `(slope 0)` skip, part 1: each is computed on its own. -/

namespace AsIf.SigmoidDeriv
open AsIf.Quot

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem patch0_points : patch0.points (slope 0) hardWords fast 0 patch0.skip.length = true := by decide +kernel
theorem patch0_ok : patch0.ok (slope 0) = true := by decide +kernel
theorem patch1_points : patch1.points (slope 0) hardWords fast 0 patch1.skip.length = true := by decide +kernel
theorem patch1_ok : patch1.ok (slope 0) = true := by decide +kernel
theorem patch2_points : patch2.points (slope 0) hardWords fast 0 patch2.skip.length = true := by decide +kernel
theorem patch2_ok : patch2.ok (slope 0) = true := by decide +kernel
theorem patch3_points : patch3.points (slope 0) hardWords fast 0 patch3.skip.length = true := by decide +kernel
theorem patch3_ok : patch3.ok (slope 0) = true := by decide +kernel
theorem patch4_points : patch4.points (slope 0) hardWords fast 0 patch4.skip.length = true := by decide +kernel
theorem patch4_ok : patch4.ok (slope 0) = true := by decide +kernel
theorem patch5_points : patch5.points (slope 0) hardWords fast 0 patch5.skip.length = true := by decide +kernel
theorem patch5_ok : patch5.ok (slope 0) = true := by decide +kernel
theorem patch6_points : patch6.points (slope 0) hardWords fast 0 patch6.skip.length = true := by decide +kernel
theorem patch6_ok : patch6.ok (slope 0) = true := by decide +kernel
theorem patch7_points : patch7.points (slope 0) hardWords fast 0 patch7.skip.length = true := by decide +kernel
theorem patch7_ok : patch7.ok (slope 0) = true := by decide +kernel
theorem patch8_points : patch8.points (slope 0) hardWords fast 0 patch8.skip.length = true := by decide +kernel
theorem patch8_ok : patch8.ok (slope 0) = true := by decide +kernel
theorem patch9_points : patch9.points (slope 0) hardWords fast 0 patch9.skip.length = true := by decide +kernel
theorem patch9_ok : patch9.ok (slope 0) = true := by decide +kernel
theorem patch10_points : patch10.points (slope 0) hardWords fast 0 patch10.skip.length = true := by decide +kernel
theorem patch10_ok : patch10.ok (slope 0) = true := by decide +kernel
theorem span0_points_0 : span0.points (slope 0) hardWords fast 0 28 = true := by decide +kernel
theorem span0_points_1 : span0.points (slope 0) hardWords fast 28 29 = true := by decide +kernel
theorem span0_points : span0.points (slope 0) hardWords fast 0 span0.skip.length = true :=
  pointRange_join span0_points_0 span0_points_1 rfl rfl
theorem span0_ok : span0.ok (slope 0) = true := by decide +kernel
theorem span1_points : span1.points (slope 0) hardWords fast 0 span1.skip.length = true := by decide +kernel
theorem span1_ok : span1.ok (slope 0) = true := by decide +kernel

end AsIf.SigmoidDeriv
