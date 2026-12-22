import AsIf.MathCore.Expm1Runs
import AsIf.MathCore.Expm1Main
import AsIf.MathCore.ExpGridRuns

/-! The inputs that the sweeps of `expm1f` skip, part 3: each is computed on its own. -/

namespace AsIf.Expm1
open Hyp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem p5_points_0 : pointRange ⟨1, 0, -1⟩ 1 hardWords fast Exp.p5.g Exp.p5.lo Exp.p5.hi Exp.p5.skip 0 38 = true := by decide +kernel
theorem p5_points_1 : pointRange ⟨1, 0, -1⟩ 1 hardWords fast Exp.p5.g Exp.p5.lo Exp.p5.hi Exp.p5.skip 38 39 = true := by decide +kernel
theorem p5_points_2 : pointRange ⟨1, 0, -1⟩ 1 hardWords fast Exp.p5.g Exp.p5.lo Exp.p5.hi Exp.p5.skip 77 39 = true := by decide +kernel
theorem p5_points_3 : pointRange ⟨1, 0, -1⟩ 1 hardWords fast Exp.p5.g Exp.p5.lo Exp.p5.hi Exp.p5.skip 116 39 = true := by decide +kernel
theorem p5_points_4 : pointRange ⟨1, 0, -1⟩ 1 hardWords fast Exp.p5.g Exp.p5.lo Exp.p5.hi Exp.p5.skip 155 39 = true := by decide +kernel
theorem p5_points_5 : pointRange ⟨1, 0, -1⟩ 1 hardWords fast Exp.p5.g Exp.p5.lo Exp.p5.hi Exp.p5.skip 194 39 = true := by decide +kernel
theorem p5_points_6 : pointRange ⟨1, 0, -1⟩ 1 hardWords fast Exp.p5.g Exp.p5.lo Exp.p5.hi Exp.p5.skip 233 39 = true := by decide +kernel
theorem p5_points_01 : pointRange ⟨1, 0, -1⟩ 1 hardWords fast Exp.p5.g Exp.p5.lo Exp.p5.hi Exp.p5.skip 0 77 = true :=
  pointRange_join p5_points_0 p5_points_1 rfl rfl
theorem p5_points_02 : pointRange ⟨1, 0, -1⟩ 1 hardWords fast Exp.p5.g Exp.p5.lo Exp.p5.hi Exp.p5.skip 0 116 = true :=
  pointRange_join p5_points_01 p5_points_2 rfl rfl
theorem p5_points_03 : pointRange ⟨1, 0, -1⟩ 1 hardWords fast Exp.p5.g Exp.p5.lo Exp.p5.hi Exp.p5.skip 0 155 = true :=
  pointRange_join p5_points_02 p5_points_3 rfl rfl
theorem p5_points_04 : pointRange ⟨1, 0, -1⟩ 1 hardWords fast Exp.p5.g Exp.p5.lo Exp.p5.hi Exp.p5.skip 0 194 = true :=
  pointRange_join p5_points_03 p5_points_4 rfl rfl
theorem p5_points_05 : pointRange ⟨1, 0, -1⟩ 1 hardWords fast Exp.p5.g Exp.p5.lo Exp.p5.hi Exp.p5.skip 0 233 = true :=
  pointRange_join p5_points_04 p5_points_5 rfl rfl
theorem p5_points : pointRange ⟨1, 0, -1⟩ 1 hardWords fast Exp.p5.g Exp.p5.lo Exp.p5.hi Exp.p5.skip 0 Exp.p5.skip.length = true :=
  pointRange_join p5_points_05 p5_points_6 rfl rfl

end AsIf.Expm1
