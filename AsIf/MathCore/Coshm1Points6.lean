import AsIf.MathCore.Coshm1Runs
import AsIf.MathCore.Coshm1Main

/-! The inputs that the sweeps of `coshm1f` skip, part 6: each is computed on its own. -/

namespace AsIf.Coshm1
open Hyp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run1_points_0 : pointRange ⟨1, 1, -2⟩ 2 hardWords fast run1.g run1.lo run1.hi run1.skip 0 38 = true := by decide +kernel
theorem run1_points_1 : pointRange ⟨1, 1, -2⟩ 2 hardWords fast run1.g run1.lo run1.hi run1.skip 38 38 = true := by decide +kernel
theorem run1_points_2 : pointRange ⟨1, 1, -2⟩ 2 hardWords fast run1.g run1.lo run1.hi run1.skip 76 39 = true := by decide +kernel
theorem run1_points_3 : pointRange ⟨1, 1, -2⟩ 2 hardWords fast run1.g run1.lo run1.hi run1.skip 115 38 = true := by decide +kernel
theorem run1_points_4 : pointRange ⟨1, 1, -2⟩ 2 hardWords fast run1.g run1.lo run1.hi run1.skip 153 38 = true := by decide +kernel
theorem run1_points_5 : pointRange ⟨1, 1, -2⟩ 2 hardWords fast run1.g run1.lo run1.hi run1.skip 191 39 = true := by decide +kernel
theorem run1_points_01 : pointRange ⟨1, 1, -2⟩ 2 hardWords fast run1.g run1.lo run1.hi run1.skip 0 76 = true :=
  pointRange_join run1_points_0 run1_points_1 rfl rfl
theorem run1_points_02 : pointRange ⟨1, 1, -2⟩ 2 hardWords fast run1.g run1.lo run1.hi run1.skip 0 115 = true :=
  pointRange_join run1_points_01 run1_points_2 rfl rfl
theorem run1_points_03 : pointRange ⟨1, 1, -2⟩ 2 hardWords fast run1.g run1.lo run1.hi run1.skip 0 153 = true :=
  pointRange_join run1_points_02 run1_points_3 rfl rfl
theorem run1_points_04 : pointRange ⟨1, 1, -2⟩ 2 hardWords fast run1.g run1.lo run1.hi run1.skip 0 191 = true :=
  pointRange_join run1_points_03 run1_points_4 rfl rfl
theorem run1_points : pointRange ⟨1, 1, -2⟩ 2 hardWords fast run1.g run1.lo run1.hi run1.skip 0 run1.skip.length = true :=
  pointRange_join run1_points_04 run1_points_5 rfl rfl

end AsIf.Coshm1
