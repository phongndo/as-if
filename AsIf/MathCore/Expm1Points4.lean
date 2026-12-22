import AsIf.MathCore.Expm1Runs
import AsIf.MathCore.Expm1Main
import AsIf.MathCore.ExpGridRuns

/-! The inputs that the sweeps of `expm1f` skip, part 4: each is computed on its own. -/

namespace AsIf.Expm1
open Hyp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem p6_points_0 : pointRange ⟨1, 0, -1⟩ 1 hardWords fast Exp.p6.g Exp.p6.lo Exp.p6.hi Exp.p6.skip 0 43 = true := by decide +kernel
theorem p6_points_1 : pointRange ⟨1, 0, -1⟩ 1 hardWords fast Exp.p6.g Exp.p6.lo Exp.p6.hi Exp.p6.skip 43 44 = true := by decide +kernel
theorem p6_points_2 : pointRange ⟨1, 0, -1⟩ 1 hardWords fast Exp.p6.g Exp.p6.lo Exp.p6.hi Exp.p6.skip 87 43 = true := by decide +kernel
theorem p6_points_3 : pointRange ⟨1, 0, -1⟩ 1 hardWords fast Exp.p6.g Exp.p6.lo Exp.p6.hi Exp.p6.skip 130 44 = true := by decide +kernel
theorem p6_points_4 : pointRange ⟨1, 0, -1⟩ 1 hardWords fast Exp.p6.g Exp.p6.lo Exp.p6.hi Exp.p6.skip 174 44 = true := by decide +kernel
theorem p6_points_01 : pointRange ⟨1, 0, -1⟩ 1 hardWords fast Exp.p6.g Exp.p6.lo Exp.p6.hi Exp.p6.skip 0 87 = true :=
  pointRange_join p6_points_0 p6_points_1 rfl rfl
theorem p6_points_02 : pointRange ⟨1, 0, -1⟩ 1 hardWords fast Exp.p6.g Exp.p6.lo Exp.p6.hi Exp.p6.skip 0 130 = true :=
  pointRange_join p6_points_01 p6_points_2 rfl rfl
theorem p6_points_03 : pointRange ⟨1, 0, -1⟩ 1 hardWords fast Exp.p6.g Exp.p6.lo Exp.p6.hi Exp.p6.skip 0 174 = true :=
  pointRange_join p6_points_02 p6_points_3 rfl rfl
theorem p6_points : pointRange ⟨1, 0, -1⟩ 1 hardWords fast Exp.p6.g Exp.p6.lo Exp.p6.hi Exp.p6.skip 0 Exp.p6.skip.length = true :=
  pointRange_join p6_points_03 p6_points_4 rfl rfl

end AsIf.Expm1
