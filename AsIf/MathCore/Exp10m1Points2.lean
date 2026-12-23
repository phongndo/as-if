import AsIf.MathCore.Exp10m1Runs
import AsIf.MathCore.Exp10m1Link

/-! The inputs that the sweeps of `exp10m1f` skip, part 2: each is computed on its own. -/

namespace AsIf.Exp10m1
open Power

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem patch132_points_0 : pointRange checkNear hardWords fast patch132.g patch132.lo patch132.hi patch132.skip 0 23 = true := by decide +kernel
theorem patch132_points_1 : pointRange checkNear hardWords fast patch132.g patch132.lo patch132.hi patch132.skip 23 23 = true := by decide +kernel
theorem patch132_points : pointRange checkNear hardWords fast patch132.g patch132.lo patch132.hi patch132.skip 0 patch132.skip.length = true :=
  pointRange_join patch132_points_0 patch132_points_1 rfl rfl
theorem patch133_points : pointRange checkNear hardWords fast patch133.g patch133.lo patch133.hi patch133.skip 0 patch133.skip.length = true := by decide +kernel
theorem patch134_points_0 : pointRange checkNear hardWords fast patch134.g patch134.lo patch134.hi patch134.skip 0 43 = true := by decide +kernel
theorem patch134_points_1 : pointRange checkNear hardWords fast patch134.g patch134.lo patch134.hi patch134.skip 43 43 = true := by decide +kernel
theorem patch134_points : pointRange checkNear hardWords fast patch134.g patch134.lo patch134.hi patch134.skip 0 patch134.skip.length = true :=
  pointRange_join patch134_points_0 patch134_points_1 rfl rfl
theorem patch135_points : pointRange checkNear hardWords fast patch135.g patch135.lo patch135.hi patch135.skip 0 patch135.skip.length = true := by decide +kernel
theorem span0_points_0 : pointRange checkFar hardWords fast span0.g span0.lo span0.hi span0.skip 0 39 = true := by decide +kernel
theorem span0_points_1 : pointRange checkFar hardWords fast span0.g span0.lo span0.hi span0.skip 39 40 = true := by decide +kernel
theorem span0_points : pointRange checkFar hardWords fast span0.g span0.lo span0.hi span0.skip 0 span0.skip.length = true :=
  pointRange_join span0_points_0 span0_points_1 rfl rfl
theorem span1_points_0 : pointRange checkFar hardWords fast span1.g span1.lo span1.hi span1.skip 0 34 = true := by decide +kernel
theorem span1_points_1 : pointRange checkFar hardWords fast span1.g span1.lo span1.hi span1.skip 34 34 = true := by decide +kernel
theorem span1_points : pointRange checkFar hardWords fast span1.g span1.lo span1.hi span1.skip 0 span1.skip.length = true :=
  pointRange_join span1_points_0 span1_points_1 rfl rfl
theorem span2_points_0 : pointRange checkFar hardWords fast span2.g span2.lo span2.hi span2.skip 0 43 = true := by decide +kernel
theorem span2_points_1 : pointRange checkFar hardWords fast span2.g span2.lo span2.hi span2.skip 43 44 = true := by decide +kernel
theorem span2_points : pointRange checkFar hardWords fast span2.g span2.lo span2.hi span2.skip 0 span2.skip.length = true :=
  pointRange_join span2_points_0 span2_points_1 rfl rfl

end AsIf.Exp10m1
