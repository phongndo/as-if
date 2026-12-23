import AsIf.MathCore.Coshm1Runs
import AsIf.MathCore.Coshm1Main

/-! The inputs that the sweeps of `coshm1f` skip, part 5: each is computed on its own. -/

namespace AsIf.Coshm1
open Hyp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run0_points_0 : pointRange ⟨1, 1, -2⟩ 2 hardWords fast run0.g run0.lo run0.hi run0.skip 0 42 = true := by decide +kernel
theorem run0_points_1 : pointRange ⟨1, 1, -2⟩ 2 hardWords fast run0.g run0.lo run0.hi run0.skip 42 43 = true := by decide +kernel
theorem run0_points_2 : pointRange ⟨1, 1, -2⟩ 2 hardWords fast run0.g run0.lo run0.hi run0.skip 85 42 = true := by decide +kernel
theorem run0_points_3 : pointRange ⟨1, 1, -2⟩ 2 hardWords fast run0.g run0.lo run0.hi run0.skip 127 43 = true := by decide +kernel
theorem run0_points_4 : pointRange ⟨1, 1, -2⟩ 2 hardWords fast run0.g run0.lo run0.hi run0.skip 170 42 = true := by decide +kernel
theorem run0_points_5 : pointRange ⟨1, 1, -2⟩ 2 hardWords fast run0.g run0.lo run0.hi run0.skip 212 43 = true := by decide +kernel
theorem run0_points_01 : pointRange ⟨1, 1, -2⟩ 2 hardWords fast run0.g run0.lo run0.hi run0.skip 0 85 = true :=
  pointRange_join run0_points_0 run0_points_1 rfl rfl
theorem run0_points_02 : pointRange ⟨1, 1, -2⟩ 2 hardWords fast run0.g run0.lo run0.hi run0.skip 0 127 = true :=
  pointRange_join run0_points_01 run0_points_2 rfl rfl
theorem run0_points_03 : pointRange ⟨1, 1, -2⟩ 2 hardWords fast run0.g run0.lo run0.hi run0.skip 0 170 = true :=
  pointRange_join run0_points_02 run0_points_3 rfl rfl
theorem run0_points_04 : pointRange ⟨1, 1, -2⟩ 2 hardWords fast run0.g run0.lo run0.hi run0.skip 0 212 = true :=
  pointRange_join run0_points_03 run0_points_4 rfl rfl
theorem run0_points : pointRange ⟨1, 1, -2⟩ 2 hardWords fast run0.g run0.lo run0.hi run0.skip 0 run0.skip.length = true :=
  pointRange_join run0_points_04 run0_points_5 rfl rfl

end AsIf.Coshm1
